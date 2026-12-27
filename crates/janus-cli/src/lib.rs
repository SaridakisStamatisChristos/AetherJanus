#![forbid(unsafe_code)]
//! Implementation of the `janus` command-line tool.
//!
//! Subcommands run programs into `.janus` archives, fork, edit, resume, inspect
//! and compare branches, explain observations, solve repair problems with
//! certificates and verify them. Reports are JSON on stdout and diagnostics are
//! JSON on stderr; see the README for exit codes.
use janus_cert as cert;
use janus_history::{
    persistent::archive::{Archive, ArchiveError, ArchiveLimits},
    Edit, Limits, Schedule, Selector, Target,
};
use janus_ir::{Value, VerifiedProgram, MAX_JSON};
use janus_ref::{Item, Location, Machine, State, Status};
use janus_vm::{causality as c, certificates, inverse as inv, reuse, Vm};
use serde::Deserialize;
use serde_json::{json, Value as Json};
use std::{
    collections::BTreeMap,
    fs::{self, File, OpenOptions},
    io::{Read, Write},
    path::{Path, PathBuf},
    time::Instant,
};

type Result<T> = std::result::Result<T, (i32, String)>;
fn err(code: i32, e: impl std::fmt::Debug) -> (i32, String) {
    (code, format!("{e:?}"))
}
fn archive_error(e: ArchiveError) -> (i32, String) {
    err(
        match e {
            ArchiveError::Invalid => 4,
            ArchiveError::Limit | ArchiveError::Io => 3,
            ArchiveError::History(_) => 2,
        },
        e,
    )
}
fn read(path: &str, max: usize) -> Result<Vec<u8>> {
    let mut b = Vec::new();
    File::open(path)
        .map_err(|e| err(3, e))?
        .take(max as u64 + 1)
        .read_to_end(&mut b)
        .map_err(|e| err(3, e))?;
    if b.len() > max {
        return Err(err(3, "input limit"));
    }
    Ok(b)
}
fn parse<T: serde::de::DeserializeOwned>(path: &str) -> Result<T> {
    serde_json::from_slice(&read(path, MAX_JSON)?).map_err(|e| err(2, e))
}
fn program(path: &str) -> Result<VerifiedProgram> {
    let b = read(path, MAX_JSON)?;
    VerifiedProgram::parse(&b).map_err(|e| err(2, e))
}
fn hex(b: &[u8]) -> String {
    b.iter()
        .fold(String::with_capacity(b.len() * 2), |mut s, v| {
            use std::fmt::Write;
            write!(&mut s, "{v:02x}").expect("String write");
            s
        })
}
fn print(out: &mut dyn Write, v: Json) -> Result<()> {
    writeln!(out, "{}", serde_json::to_string(&v).map_err(|e| err(3, e))?)
        .map_err(|e| err(3, e))?;
    Ok(())
}
fn side(s: &str) -> Result<Selector> {
    match s {
        "unique" => Ok(Selector::Unique),
        "before_intervention" => Ok(Selector::BeforeIntervention),
        "after_intervention" => Ok(Selector::AfterIntervention),
        _ => Err(err(2, "boundary")),
    }
}
fn policy(s: &str) -> Result<reuse::Policy> {
    match s {
        "reference" | "checkpoint" => Ok(reuse::Policy::Off),
        "exact" => Ok(reuse::Policy::Exact),
        "vfr" => Ok(reuse::Policy::Footprint),
        "adaptive" => Ok(reuse::Policy::Adaptive),
        "adaptive-stable" => Ok(reuse::Policy::AdaptiveStable),
        _ => Err(err(2, "engine")),
    }
}
struct Args {
    pos: Vec<String>,
    opts: BTreeMap<String, Vec<String>>,
}
impl Args {
    fn new(raw: &[String]) -> Result<Self> {
        let mut a = Self {
            pos: Vec::new(),
            opts: BTreeMap::new(),
        };
        let mut i = 0;
        while i < raw.len() {
            let s = &raw[i];
            if let Some(k) = s.strip_prefix("--") {
                if ["json", "full", "fail-on-guest-fault"].contains(&k) {
                    if a.opts.insert(k.into(), vec![]).is_some() {
                        return Err(err(2, "duplicate flag"));
                    }
                } else {
                    let v = raw
                        .get(i + 1)
                        .filter(|v| !v.starts_with("--"))
                        .ok_or_else(|| err(2, "missing option value"))?;
                    let list = a.opts.entry(k.into()).or_default();
                    if !list.is_empty() && k != "set" {
                        return Err(err(2, "duplicate option"));
                    }
                    list.push(v.clone());
                    i += 1;
                }
            } else {
                a.pos.push(s.clone());
            }
            i += 1;
        }
        Ok(a)
    }
    fn get(&self, k: &str) -> Option<&str> {
        self.opts.get(k).and_then(|v| v.first()).map(String::as_str)
    }
    fn default(&self, k: &str, d: &str) -> String {
        self.get(k).unwrap_or(d).into()
    }
    fn need(&self, k: &str) -> Result<&str> {
        self.get(k).ok_or_else(|| err(2, format!("missing --{k}")))
    }
    fn num(&self, k: &str) -> Result<u64> {
        self.need(k)?.parse().map_err(|e| err(2, e))
    }
    fn flag(&self, k: &str) -> bool {
        self.opts.contains_key(k)
    }
    fn check(&self, n: usize, keys: &[&str]) -> Result<()> {
        if self.pos.len() != n || self.opts.keys().any(|k| !keys.contains(&k.as_str())) {
            return Err(err(2, "invalid arguments or unknown option"));
        }
        Ok(())
    }
}
#[derive(Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct Initial {
    registers: Option<Vec<Value>>,
    #[serde(default)]
    heap: BTreeMap<u32, Value>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ProblemFile {
    program: janus_ir::Program,
    #[serde(default)]
    initial: Initial,
    #[serde(default)]
    tape: Vec<Item>,
    fuel: u64,
    manifest: cert::Manifest,
}
fn load_problem(path: &str) -> Result<(Machine, State, cert::Manifest)> {
    let p: ProblemFile = parse(path)?;
    let m = Machine::new(
        VerifiedProgram::verify(p.program).map_err(|e| err(2, e))?,
        p.tape,
    )
    .map_err(|e| err(2, e))?;
    let root = m
        .initial(p.initial.registers, p.initial.heap, p.fuel)
        .map_err(|e| err(2, e))?;
    Ok((m, root, p.manifest))
}
fn make_problem(m: &Machine, initial: &State, f: &cert::Manifest) -> Result<inv::Problem> {
    let mut root = initial.clone();
    if f.prefix.len() > 100000 {
        return Err(err(3, "prefix limit"));
    }
    for a in &f.prefix {
        match a {
            cert::Prefix::Advance(n) => {
                if *n == 0 || *n > root.fuel {
                    return Err(err(2, "prefix advance"));
                }
                for _ in 0..*n {
                    root = m.step(&root).map_err(|e| err(2, e))?.0;
                }
            }
            cert::Prefix::Edit(e) => {
                if e.step != root.step || e.assignments.windows(2).any(|p| p[0].0 >= p[1].0) {
                    return Err(err(2, "prefix edit"));
                }
                root = m.intervene(&root, &e.assignments).map_err(|e| err(2, e))?;
            }
        }
    }
    let cmp = |c| match c {
        cert::Cmp::Eq => inv::Cmp::Eq,
        cert::Cmp::Ne => inv::Cmp::Ne,
        cert::Cmp::Lt => inv::Cmp::Lt,
        cert::Cmp::Le => inv::Cmp::Le,
        cert::Cmp::Gt => inv::Cmp::Gt,
        cert::Cmp::Ge => inv::Cmp::Ge,
    };
    let manifest = inv::Manifest {
        allowed_status: f.allowed.clone(),
        domains: f
            .domains
            .iter()
            .map(|d| inv::Domain {
                step: d.step,
                target: d.target,
                choices: d
                    .choices
                    .iter()
                    .map(|c| match c.clone() {
                        cert::Choice::NoChange => inv::Choice::NoChange,
                        cert::Choice::Set { value, cost } => inv::Choice::Set { value, cost },
                    })
                    .collect(),
            })
            .collect(),
        goal: f
            .goal
            .iter()
            .map(|e| match e.clone() {
                cert::Expr::Bool(v) => inv::Expr::Bool(v),
                cert::Expr::Cell {
                    location,
                    cmp: c,
                    value,
                } => inv::Expr::Cell {
                    location,
                    cmp: cmp(c),
                    value,
                },
                cert::Expr::Output { index, item } => inv::Expr::Output { index, item },
                cert::Expr::Status(s) => inv::Expr::Status(s),
                cert::Expr::Step(c, v) => inv::Expr::Step(cmp(c), v),
                cert::Expr::Fuel(c, v) => inv::Expr::Fuel(cmp(c), v),
                cert::Expr::Pc(c, v) => inv::Expr::Pc(cmp(c), v),
                cert::Expr::OutputLen(c, v) => inv::Expr::OutputLen(cmp(c), v),
                cert::Expr::Not => inv::Expr::Not,
                cert::Expr::And => inv::Expr::And,
                cert::Expr::Or => inv::Expr::Or,
            })
            .collect(),
    };
    inv::Problem::new(m, &root, manifest, inv::SchemaLimits::default()).map_err(|e| err(2, e))
}
struct Lock {
    path: PathBuf,
}
impl Drop for Lock {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}
fn sibling(path: &Path, suffix: &str) -> PathBuf {
    let mut name = path.as_os_str().to_os_string();
    name.push(suffix);
    PathBuf::from(name)
}
fn safe_path(path: &Path) -> Result<()> {
    if let Ok(m) = fs::symlink_metadata(path) {
        if m.file_type().is_symlink() || !m.is_file() {
            return Err(err(3, "not a regular file"));
        }
    }
    Ok(())
}
fn lock(path: &Path) -> Result<Lock> {
    safe_path(path)?;
    let p = sibling(path, ".lock");
    OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&p)
        .map_err(|e| err(3, e))?;
    Ok(Lock { path: p })
}
fn publish(path: &Path, b: &[u8]) -> Result<()> {
    safe_path(path)?;
    let tmp = sibling(path, &format!(".tmp-{}", std::process::id()));
    let mut f = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&tmp)
        .map_err(|e| err(3, e))?;
    let result = (|| {
        f.write_all(b).map_err(|e| err(3, e))?;
        f.sync_all().map_err(|e| err(3, e))?;
        drop(f);
        fs::rename(&tmp, path).map_err(|e| err(3, e))?;
        Ok(())
    })();
    if result.is_err() {
        let _ = fs::remove_file(&tmp);
    }
    result
}
fn load(path: &str) -> Result<Archive> {
    safe_path(Path::new(path))?;
    Archive::read(
        File::open(path).map_err(|e| err(3, e))?,
        ArchiveLimits::default(),
        Limits::default(),
    )
    .map_err(archive_error)
}
fn save(path: &str, a: &Archive) -> Result<()> {
    let b = a.encode(ArchiveLimits::default()).map_err(archive_error)?;
    publish(Path::new(path), &b)
}
fn state(a: &Archive, name: &str) -> Result<State> {
    a.history()
        .state(
            a.history()
                .head(a.branch(name).map_err(archive_error)?)
                .map_err(|e| err(2, e))?,
        )
        .map_err(|e| err(2, e))
}
fn locate(a: &Archive, name: &str, args: &Args) -> Result<janus_history::persistent::ObjectId> {
    let b = a.branch(name).map_err(archive_error)?;
    match args.get("step") {
        Some(s) => a
            .history()
            .seek_step(
                b,
                s.parse().map_err(|e| err(2, e))?,
                side(&args.default("boundary", "unique"))?,
            )
            .map_err(|e| err(2, e)),
        None => a.history().head(b).map_err(|e| err(2, e)),
    }
}
fn assignment(s: &str) -> Result<Edit> {
    let p: Vec<_> = s.split(':').collect();
    if p.len() != 3 {
        return Err(err(2, "expected rN:i64:VALUE or hN:u64:VALUE"));
    }
    let n = p[0]
        .get(1..)
        .ok_or_else(|| err(2, "target"))?
        .parse()
        .map_err(|e| err(2, e))?;
    let target = match p[0].as_bytes().first() {
        Some(b'r') => Target::Register(n),
        Some(b'h') => Target::Heap(n),
        _ => return Err(err(2, "target")),
    };
    let value = match p[1] {
        "i64" => Value::I64(p[2].parse().map_err(|e| err(2, e))?),
        "u64" => Value::U64(p[2].parse().map_err(|e| err(2, e))?),
        "bigint" => Value::Bigint(
            janus_ir::exact::Int::parse(p[2], janus_ir::EXACT_LIMITS).map_err(|e| err(2, e))?,
        ),
        "rational" => {
            let (n, d) = p[2]
                .split_once('/')
                .ok_or_else(|| err(2, "expected numerator/denominator"))?;
            Value::Rational(
                janus_ir::exact::Rational::parse(n, d, janus_ir::EXACT_LIMITS)
                    .map_err(|e| err(2, e))?,
            )
        }
        "bool" => Value::Bool(p[2].parse().map_err(|e| err(2, e))?),
        _ => return Err(err(2, "type")),
    };
    Ok(Edit { target, value })
}
fn observation(s: &str) -> Result<c::Observation> {
    if s == "status" {
        return Ok(c::Observation::Status);
    }
    if s == "cursor" {
        return Ok(c::Observation::Cell(Location::Cursor));
    }
    let (k, v) = s.split_once(':').ok_or_else(|| err(2, "observation"))?;
    Ok(match k {
        "reg" => c::Observation::Cell(Location::Register(v.parse().map_err(|e| err(2, e))?)),
        "heap" => c::Observation::Cell(Location::Heap(v.parse().map_err(|e| err(2, e))?)),
        "output" => c::Observation::Output(v.parse().map_err(|e| err(2, e))?),
        _ => return Err(err(2, "observation")),
    })
}
fn execute_history(a: &mut Archive, name: &str, engine: &str) -> Result<Json> {
    if state(a, name)?.status != Status::Running {
        return Err(err(2, "terminal history cannot resume"));
    }
    if matches!(engine, "reference" | "checkpoint") {
        let r = a.run(name, &Schedule::new()).map_err(archive_error)?;
        let s = state(a, name)?;
        return Ok(
            json!({"state":s,"head":hex(&r.head.0),"error":r.error.map(|e|format!("{e:?}")),"engine":engine}),
        );
    }
    let initial = state(a, name)?;
    let m = a.machine();
    let mut e = reuse::Engine::new(
        Vm::new(m.program().clone(), m.tape().to_vec()).map_err(|e| err(3, e))?,
        reuse::Config {
            policy: policy(engine)?,
            ..reuse::Config::default()
        },
    )
    .map_err(|e| err(3, e))?;
    let root = e.vm().import(&initial).map_err(|e| err(3, e))?;
    let h = e
        .run(
            &root,
            &reuse::Schedule::new(),
            reuse::HistoryLimits::default(),
        )
        .map_err(|e| err(3, e))?;
    let mut error = h.error.as_ref().map(|e| format!("{e:?}"));
    'outer: for b in h.boundaries() {
        if let reuse::Boundary::Guest(s) = b {
            for (root, event) in s.expand(e.vm()).map_err(|e| err(3, e))? {
                if let Err(e) = a.checked_step(name, &root.snapshot(), &event) {
                    error = Some(format!("{e:?}"));
                    break 'outer;
                }
            }
        }
    }
    let s = state(a, name)?;
    let stats = e.stats();
    Ok(
        json!({"state":s,"head":hex(&a.history().head(a.branch(name).map_err(archive_error)?).map_err(|e|err(2,e))?.0),"error":error,"engine":engine,"interpreted":stats.interpreted,"reused":stats.reused,"reference_checked_archive":true}),
    )
}
fn report_exit(report: &Json, args: &Args) -> Result<()> {
    if !report["error"].is_null() {
        return Err(err(3, "recoverable execution error"));
    }
    if args.flag("fail-on-guest-fault") && report["state"]["status"] != "Halted" {
        return Err(err(7, "guest did not halt"));
    }
    Ok(())
}
/// Printed by `janus help`, `--help` and `-h`.
pub const USAGE: &str = "\
janus - counterfactual computing kernel

USAGE: janus COMMAND [ARGUMENTS] [OPTIONS]

Programs and archives
  validate PROGRAM [--json]
      Check a program and print its digest.
  run PROGRAM --fuel N --out FILE [--initial FILE] [--tape FILE] [--engine E]
      Run a program and save its full history as a .janus archive.
  inspect ARCHIVE [--branch NAME] [--step N] [--boundary B]
      Show the state at a step (default: the head of main).
  fork ARCHIVE --name NEW [--branch NAME] [--step N] [--boundary B]
      Start a new branch from a recorded step.
  edit ARCHIVE --set TARGET:TYPE:VALUE... [--branch NAME]
      Change registers or heap cells at the head, e.g. --set r1:i64:11.
  resume ARCHIVE [--branch NAME] [--engine E]
      Continue a branch until it stops.
  compare ARCHIVE --left NAME --right NAME
      Show where and how two branches differ.
  explain ARCHIVE --observe WHAT [--branch NAME]
      Trace what an observed value depends on, e.g. --observe reg:2.
  archive verify ARCHIVE --full
      Replay every transition and certificate in an archive.
  archive attach ARCHIVE CERTIFICATE
      Verify a certificate and store it in the archive.

Repairs and certificates
  solve PROBLEM [--certificate FILE] [--engine E] [--workers 1-64]
        [--max-candidates N]
      Find the cheapest edits that reach the goal by search.
  verify PROBLEM CERTIFICATE
      Check a certificate against a problem.
  symbolic-prove PROBLEM --certificate FILE [--choices FILE]
      Prove without enumeration that no repair exists or, with --choices, that
      the given repair is the cheapest. Fixed-width programs only.

Diagnostics
  symbolic-cnf PROBLEM                       Formula the checker rebuilds
  symbolic-export PROBLEM                    SMT-LIB for an external solver
  symbolic-check PROBLEM --choices FILE [--certificate FILE]
  symbolic-state PROBLEM --choices FILE
  symbolic-execution PROBLEM
  bench --suite localized --seed N --output FILE

OPTIONS
  --engine E      reference, checkpoint, exact, vfr, adaptive, adaptive-stable
  --boundary B    unique, before_intervention, after_intervention
  --json          Accepted by most commands; reports are JSON already
  --fail-on-guest-fault  Exit 7 if the guest faults (run, resume)
  -h, --help      Show this help
  -V, --version   Show the version

EXIT CODES
  0 success               4 verification failure
  2 malformed request     5 incomplete search or verification
  3 host or resource      6 feasible, not proven
                          7 guest fault (with --fail-on-guest-fault)

`janus-verify CERTIFICATE [--expect-digest HEX]` checks certificates standalone.
";
/// Runs one `janus` command. Errors carry the process exit code.
pub fn execute(raw: &[String], out: &mut dyn Write) -> Result<()> {
    let is_help = |s: &str| matches!(s, "--help" | "-h");
    let Some(cmd) = raw.first() else {
        return Err(err(2, "missing command; run `janus --help`"));
    };
    if cmd == "help" || raw.iter().any(|s| is_help(s)) {
        return write!(out, "{USAGE}").map_err(|e| err(3, e));
    }
    if matches!(cmd.as_str(), "--version" | "-V") {
        return writeln!(out, "janus {}", env!("CARGO_PKG_VERSION")).map_err(|e| err(3, e));
    }
    let args = Args::new(&raw[1..])?;
    match cmd.as_str() {
        "symbolic-cnf" => {
            args.check(1, &[])?;
            let (m, initial, manifest) = load_problem(&args.pos[0])?;
            let p = make_problem(&m, &initial, &manifest)?;
            let b = certificates::inverse_binding(&p, &initial, manifest.prefix);
            let (variables, clauses) =
                cert::symbolic_proof::export_cnf(&b, cert::Limits::default())
                    .map_err(|e| err(3, e))?;
            let mut first = 2;
            let choices: Vec<Vec<i32>> = p
                .manifest()
                .domains
                .iter()
                .map(|d| {
                    let row = (first..first + d.choices.len() as i32).collect();
                    first += d.choices.len() as i32;
                    row
                })
                .collect();
            print(
                out,
                json!({"variables":variables,"clauses":clauses,"choices":choices}),
            )?;
        }
        "symbolic-prove" => {
            args.check(1, &["choices", "certificate"])?;
            let (m, initial, manifest) = load_problem(&args.pos[0])?;
            let p = make_problem(&m, &initial, &manifest)?;
            let binding = certificates::inverse_binding(&p, &initial, manifest.prefix);
            let witness = if let Some(path) = args.get("choices") {
                let choices: Vec<usize> = parse(path)?;
                let w = janus_vm::symbolic::check_candidate(&p, &choices, p.root().fuel)
                    .map_err(|e| err(2, e))?
                    .ok_or_else(|| err(2, "candidate is not feasible"))?;
                // The independently replayed witness is the only optimization bound.
                Some(cert::Witness {
                    choices: w.choices.iter().map(|&x| x as u32).collect(),
                    key: cert::Key {
                        cost: w.key.cost,
                        rank: w.key.rank,
                    },
                    edits: p
                        .schedule(&w.choices)
                        .map_err(|e| err(2, e))?
                        .into_iter()
                        .map(|(step, assignments)| cert::Edit { step, assignments })
                        .collect(),
                    outcome_digest: w.digest,
                })
            } else {
                None
            };
            let limits = cert::Limits::default();
            match cert::symbolic_proof::prove(&binding, witness, limits) {
                Ok(Some(bytes)) => {
                    let cert::Verdict::Verified(v) =
                        cert::verify(bytes.as_slice(), limits, Some(&binding))
                    else {
                        return Err(err(4, "symbolic proof rejected"));
                    };
                    let path = args.need("certificate")?;
                    let _lock = lock(Path::new(path))?;
                    if Path::new(path).exists() {
                        return Err(err(3, "output already exists"));
                    }
                    publish(Path::new(path), &bytes)?;
                    print(
                        out,
                        json!({"verdict":format!("{:?}",v.claim),"cardinality":v.cardinality.to_string(),"proof_bytes":bytes.len(),"guest_steps":v.guest_steps,"checked_symbolic":true}),
                    )?;
                }
                Ok(None) => print(
                    out,
                    json!({"verdict":"Unknown","reason":"symbolic formula satisfiable"}),
                )?,
                Err(e) => print(out, json!({"verdict":"Unknown","reason":format!("{e:?}")}))?,
            }
        }
        "symbolic-export" | "symbolic-check" | "symbolic-execution" | "symbolic-state" => {
            use janus_vm::symbolic;
            args.check(
                1,
                match cmd.as_str() {
                    "symbolic-export" | "symbolic-execution" => &[],
                    "symbolic-state" => &["choices"],
                    _ => &["choices", "certificate"],
                },
            )?;
            let (m, initial, manifest) = load_problem(&args.pos[0])?;
            let p = make_problem(&m, &initial, &manifest)?;
            if matches!(cmd.as_str(), "symbolic-export" | "symbolic-execution") {
                let script = if cmd == "symbolic-execution" {
                    symbolic::encode_execution(&p, symbolic::Limits::default())
                } else {
                    symbolic::encode(&p, symbolic::Limits::default(), None)
                }
                .map_err(|e| err(3, e))?;
                print(
                    out,
                    json!({"smtlib":script,"domains":p.manifest().domains.len(),"cardinality":p.cardinality().to_string(),"proof_policy":"untrusted_solver_witness_only","root_step":p.root().step,"root_fuel":p.root().fuel}),
                )?;
            } else {
                let choices: Vec<usize> = parse(args.need("choices")?)?;
                if cmd == "symbolic-state" {
                    let (state, eligible, accepted) =
                        symbolic::reference_snapshot(&p, &choices, p.root().fuel)
                            .map_err(|e| err(3, e))?;
                    print(
                        out,
                        json!({"state":state,"eligible":eligible,"accepted":accepted}),
                    )?;
                    return Ok(());
                }
                let witness = symbolic::check_candidate(&p, &choices, p.root().fuel)
                    .map_err(|e| err(2, e))?;
                if let Some(w) = witness {
                    if let Some(path) = args.get("certificate") {
                        let binding = certificates::inverse_binding(&p, &initial, manifest.prefix);
                        let report = inv::Report {
                            verdict: inv::Verdict::FeasibleNotProven,
                            witness: Some(w.clone()),
                            lower_bound: None,
                            ledger: vec![],
                            pending: vec![],
                            remaining_from_rank: None,
                            stats: inv::Stats::default(),
                        };
                        let bytes =
                            certificates::write_inverse(Vec::new(), &p, &binding, &report, true)
                                .map_err(|e| err(3, e))?;
                        if !matches!(cert::verify(bytes.as_slice(),cert::Limits::default(),Some(&binding)),cert::Verdict::Verified(v) if v.claim==cert::Claim::Witness)
                        {
                            return Err(err(4, "independent witness verification failed"));
                        }
                        let _lock = lock(Path::new(path))?;
                        if Path::new(path).exists() {
                            return Err(err(3, "output already exists"));
                        }
                        publish(Path::new(path), &bytes)?;
                    }
                    print(
                        out,
                        json!({"verdict":"FeasibleNotProven","choices":w.choices,"cost":w.key.cost.to_string(),"rank":w.key.rank.to_string(),"digest":hex(&w.digest),"reached":w.reached}),
                    )?;
                } else {
                    print(
                        out,
                        json!({"verdict":"Unknown","reason":"candidate did not independently replay to a goal"}),
                    )?;
                }
            }
        }
        "validate" => {
            args.check(1, &["json"])?;
            let p = program(&args.pos[0])?;
            if args.flag("json") {
                print(out, json!({"digest":p.digest_hex()}))?;
            } else {
                writeln!(out, "{}", p.digest_hex()).map_err(|e| err(3, e))?;
            }
        }
        "run" => {
            // Preserve the original development smoke command.
            if args.pos.len() == 2 && args.opts.is_empty() {
                let p = program(&args.pos[0])?;
                let m = Machine::new(p, vec![]).map_err(|e| err(3, e))?;
                let s = m
                    .initial(
                        None,
                        BTreeMap::new(),
                        args.pos[1].parse().map_err(|e| err(2, e))?,
                    )
                    .map_err(|e| err(3, e))?;
                let t = m.run(s).map_err(|e| err(3, e))?;
                print(out, json!(t.states.last()))?;
                return Ok(());
            }
            args.check(
                1,
                &[
                    "initial",
                    "tape",
                    "fuel",
                    "out",
                    "engine",
                    "json",
                    "fail-on-guest-fault",
                ],
            )?;
            let p = program(&args.pos[0])?;
            let initial: Initial = args
                .get("initial")
                .map(parse)
                .transpose()?
                .unwrap_or_default();
            let tape = args.get("tape").map(parse).transpose()?.unwrap_or_default();
            let m = Machine::new(p, tape).map_err(|e| err(2, e))?;
            let h = janus_history::persistent::PersistentHistory::new(
                m,
                initial.registers,
                initial.heap,
                args.num("fuel")?,
                Limits::default(),
            )
            .map_err(|e| err(3, e))?;
            let mut a = Archive::single(h).map_err(archive_error)?;
            let path = args.need("out")?;
            let _lock = lock(Path::new(path))?;
            if Path::new(path).exists() {
                return Err(err(3, "output already exists"));
            }
            let report = if state(&a, "main")?.status == Status::Running {
                execute_history(&mut a, "main", &args.default("engine", "reference"))?
            } else {
                json!({"state":state(&a,"main")?,"error":null})
            };
            save(path, &a)?;
            print(out, report.clone())?;
            report_exit(&report, &args)?;
        }
        "inspect" => {
            args.check(1, &["branch", "step", "boundary", "json"])?;
            let a = load(&args.pos[0])?;
            let id = locate(&a, &args.default("branch", "main"), &args)?;
            print(
                out,
                json!({"head":hex(&id.0),"state":a.history().state(id).map_err(|e|err(2,e))?}),
            )?;
        }
        "fork" | "edit" | "resume" => {
            args.check(
                1,
                match cmd.as_str() {
                    "fork" => &["branch", "step", "boundary", "name", "json"],
                    "edit" => &["branch", "set", "json"],
                    _ => &["branch", "engine", "json", "fail-on-guest-fault"],
                },
            )?;
            let path = &args.pos[0];
            let _lock = lock(Path::new(path))?;
            let mut a = load(path)?;
            let name = args.default("branch", "main");
            let report = match cmd.as_str() {
                "fork" => {
                    let id = locate(&a, &name, &args)?;
                    let n = args.need("name")?;
                    a.fork(&name, id, n).map_err(archive_error)?;
                    json!({"branch":n,"head":hex(&id.0)})
                }
                "edit" => {
                    let e = args
                        .opts
                        .get("set")
                        .ok_or_else(|| err(2, "missing --set"))?
                        .iter()
                        .map(|s| assignment(s))
                        .collect::<Result<Vec<_>>>()?;
                    let id = a.edit(&name, &e).map_err(archive_error)?;
                    json!({"head":hex(&id.0),"state":state(&a,&name)?})
                }
                _ => execute_history(&mut a, &name, &args.default("engine", "reference"))?,
            };
            save(path, &a)?;
            print(out, report.clone())?;
            if cmd == "resume" {
                report_exit(&report, &args)?;
            }
        }
        "compare" | "explain" => {
            args.check(
                1,
                if cmd == "compare" {
                    &["left", "right", "json"]
                } else {
                    &["branch", "observe", "json"]
                },
            )?;
            let a = load(&args.pos[0])?;
            let timeline = |name: &str| {
                c::Timeline::from_persistent(
                    a.machine(),
                    a.history(),
                    a.branch(name).map_err(archive_error)?,
                    c::Limits::default(),
                )
                .map_err(|e| err(3, e))
            };
            if cmd == "compare" {
                let l = args.need("left")?;
                let r = args.need("right")?;
                let x = c::compare(&timeline(l)?, &timeline(r)?).map_err(|e| err(3, e))?;
                let ancestor = a
                    .history()
                    .common_ancestor(
                        a.branch(l).map_err(archive_error)?,
                        a.branch(r).map_err(archive_error)?,
                    )
                    .map_err(|e| err(3, e))?;
                print(
                    out,
                    json!({"common_prefix":x.common_prefix,"first_divergence":x.first_divergence,"ancestor":ancestor.map(|x|hex(&x.0)),"statuses":x.statuses,"scalar_diff":x.scalar_diff,"cells":x.cells.iter().map(|d|json!({"location":d.location,"left":d.left,"right":d.right})).collect::<Vec<_>>(),"output":x.output}),
                )?;
            } else {
                let t = timeline(&args.default("branch", "main"))?;
                let mut g = c::Graph::build(&t, c::Limits::default()).map_err(|e| err(3, e))?;
                let s = g
                    .explain(observation(args.need("observe")?)?)
                    .map_err(|e| err(2, e))?;
                print(
                    out,
                    json!({"target":s.target.0,"nodes":s.nodes.iter().map(|id|json!({"id":id.0,"kind":format!("{:?}",g.nodes()[id.0].kind),"source":g.nodes()[id.0].source.map(|x|json!({"event":x.event,"step":x.step,"pc":x.pc}))})).collect::<Vec<_>>(),"edges":s.edges.iter().map(|(a,k,b)|json!([a.0,format!("{k:?}"),b.0])).collect::<Vec<_>>(),"conservative":true}),
                )?;
            }
        }
        "solve" | "verify" => {
            args.check(
                if cmd == "solve" { 1 } else { 2 },
                if cmd == "solve" {
                    &["engine", "workers", "certificate", "json", "max-candidates"]
                } else {
                    &["json"]
                },
            )?;
            let (m, initial, f) = load_problem(&args.pos[0])?;
            let p = make_problem(&m, &initial, &f)?;
            let binding = certificates::inverse_binding(&p, &initial, f.prefix);
            if cmd == "verify" {
                let file = File::open(&args.pos[1]).map_err(|e| err(3, e))?;
                match cert::verify(
                    std::io::BufReader::new(file),
                    cert::Limits::default(),
                    Some(&binding),
                ) {
                    cert::Verdict::Verified(v) => print(
                        out,
                        json!({"verified":true,"claim":format!("{:?}",v.claim),"problem_digest":hex(&v.problem_digest),"cardinality":v.cardinality.to_string(),"records":v.records}),
                    )?,
                    cert::Verdict::Unknown => return Err(err(5, "verification resource limit")),
                    cert::Verdict::Rejected(e) => return Err(err(4, e)),
                }
            } else {
                let workers: usize = args
                    .get("workers")
                    .unwrap_or("1")
                    .parse()
                    .map_err(|e| err(2, e))?;
                if !(1..=64).contains(&workers) {
                    return Err(err(2, "workers must be between 1 and 64"));
                }
                let eng = args.default("engine", "vfr");
                let mut limits = inv::SearchLimits::default();
                if args.get("max-candidates").is_some() {
                    limits.max_candidates = args.num("max-candidates")?;
                }
                let r = if workers > 1 {
                    let cfg = if eng == "reference" {
                        None
                    } else {
                        Some(reuse::Config {
                            policy: policy(&eng)?,
                            ..reuse::Config::default()
                        })
                    };
                    inv::solve_parallel(
                        &p,
                        cfg,
                        limits,
                        workers,
                        &std::sync::atomic::AtomicBool::new(false),
                    )
                } else if eng == "reference" {
                    inv::solve_reference(&p, limits)
                } else {
                    inv::solve(
                        &p,
                        reuse::Config {
                            policy: policy(&eng)?,
                            ..reuse::Config::default()
                        },
                        limits,
                    )
                }
                .map_err(|e| err(3, e))?;
                if let Some(path) = args.get("certificate") {
                    let _lock = lock(Path::new(path))?;
                    if Path::new(path).exists() {
                        return Err(err(3, "certificate already exists"));
                    }
                    let b = certificates::write_inverse(Vec::new(), &p, &binding, &r, false)
                        .map_err(|e| err(3, e))?;
                    publish(Path::new(path), &b)?;
                }
                print(
                    out,
                    json!({"verdict":format!("{:?}",r.verdict),"cardinality":p.cardinality().to_string(),"lower_bound":r.lower_bound.map(|x|x.to_string()),"witness":r.witness.as_ref().map(|w|json!({"choices":w.choices,"cost":w.key.cost.to_string(),"rank":w.key.rank.to_string(),"digest":hex(&w.digest),"reached":w.reached})),"considered":r.stats.considered,"reused":r.stats.reuse.reused}),
                )?;
                match r.verdict {
                    inv::Verdict::Optimal | inv::Verdict::Infeasible => {}
                    inv::Verdict::Unknown => return Err(err(5, "incomplete search")),
                    inv::Verdict::FeasibleNotProven => return Err(err(6, "feasible not proven")),
                }
            }
        }
        "archive" => {
            if args.pos.first().is_some_and(|x| x == "attach") {
                args.check(3, &["json"])?;
                let path = &args.pos[1];
                let _lock = lock(Path::new(path))?;
                let mut a = load(path)?;
                let data = read(&args.pos[2], ArchiveLimits::default().max_bytes)?;
                let id = a
                    .attach_certificate(data, ArchiveLimits::default())
                    .map_err(archive_error)?;
                save(path, &a)?;
                print(out, json!({"certificate":hex(&id),"verified":true}))?;
            } else {
                args.check(2, &["full", "json"])?;
                if args.pos[0] != "verify" || !args.flag("full") {
                    return Err(err(2, "archive verify FILE --full required"));
                }
                let a = load(&args.pos[1])?;
                print(
                    out,
                    json!({"verified":true,"mode":"full_semantic","objects":a.history().stats().objects,"branches":a.names().keys().collect::<Vec<_>>(),"certificates":a.certificates().keys().map(|id|hex(id)).collect::<Vec<_>>()}),
                )?;
            }
        }
        "bench" => {
            args.check(0, &["suite", "seed", "output", "json"])?;
            if args.need("suite")? != "localized" {
                return Err(err(2, "supported suite: localized"));
            }
            let seed = args.num("seed")?;
            let p = janus_ir::assembly::compile(
                ".reg a i64\n.reg b i64\n.heap i64 0 0\nconst a, 7\nhalt",
            )
            .map_err(|e| err(2, e))?;
            let mut rows = Vec::new();
            for policy in [
                reuse::Policy::Off,
                reuse::Policy::Exact,
                reuse::Policy::Footprint,
            ] {
                let mut e = reuse::Engine::new(
                    Vm::new(p.clone(), vec![]).map_err(|e| err(3, e))?,
                    reuse::Config {
                        policy,
                        ..reuse::Config::default()
                    },
                )
                .map_err(|e| err(3, e))?;
                let root = e
                    .vm()
                    .initial(None, BTreeMap::new(), 2)
                    .map_err(|e| err(3, e))?;
                let start = Instant::now();
                for i in 0..1000u64 {
                    let v = seed.wrapping_add(i) as i64;
                    let r = e
                        .vm()
                        .intervene(&root, &[(Location::Register(1), Value::I64(v))])
                        .map_err(|e| err(3, e))?;
                    let s = e.advance(&r, 2).map_err(|e| err(3, e))?;
                    if s.end().snapshot().registers != [Value::I64(7), Value::I64(v)] {
                        return Err(err(3, "benchmark oracle mismatch"));
                    }
                }
                let s = e.stats();
                rows.push(json!({"policy":format!("{policy:?}"),"interpreted":s.interpreted,"reused":s.reused,"elapsed_ns":start.elapsed().as_nanos().to_string()}));
            }
            let result = json!({"suite":"localized","seed":seed,"forks":1000,"rows":rows});
            let path = args.need("output")?;
            let _lock = lock(Path::new(path))?;
            if Path::new(path).exists() {
                return Err(err(3, "benchmark output exists"));
            }
            publish(
                Path::new(path),
                &serde_json::to_vec(&result).map_err(|e| err(3, e))?,
            )?;
            print(out, result)?;
        }
        _ => return Err(err(2, "unknown command; run `janus --help`")),
    }
    Ok(())
}

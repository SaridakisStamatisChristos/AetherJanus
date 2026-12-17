#![forbid(unsafe_code)]
//! Independent verification of search certificates.
//!
//! A certificate claims that a witness reaches the goal at a stated cost
//! (`Witness`), that the witness is the cheapest by cost and canonical rank
//! (`Optimal`), that no assignment in the search domain reaches the goal
//! (`Infeasible`), or reports an incomplete search (`Partial`). Its records
//! must partition the whole domain. [`verify`] replays every evaluated
//! candidate on the reference interpreter, checks that each cost-pruned subtree
//! really is dominated, checks any symbolic unsatisfiability proofs with its
//! own RUP checker, and recomputes all counts, keys and digests. It trusts
//! nothing the solver reported.
//!
//! This crate depends only on `janus-ir`, `janus-ref`, serde and SHA-256, not on
//! the optimized VM, histories, search or caches (ADR 0006). Without a
//! [`Binding`], a successful check proves the claim for the problem embedded in
//! the certificate. Pass the expected binding to [`verify`], or run
//! `janus-verify CERT --expect-digest HEX`, to require a specific problem.
pub mod symbolic_proof;
use janus_ir::{Ty, Value, VerifiedProgram};
use janus_ref::{decode_tape, Error as VmError, Item, Location, Machine, State, Status};
use serde::{de::DeserializeOwned, Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    io::{self, Read, Write},
};

pub const MAGIC: &[u8] = b"janus:certificate:v1\0";
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum Choice {
    NoChange,
    Set { value: Value, cost: u128 },
}
impl Choice {
    fn cost(&self) -> u128 {
        match self {
            Self::NoChange => 0,
            Self::Set { cost, .. } => *cost,
        }
    }
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Domain {
    pub step: u64,
    pub target: Location,
    pub choices: Vec<Choice>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum Cmp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}
impl Cmp {
    fn test<T: Ord>(self, a: T, b: T) -> bool {
        match self {
            Self::Eq => a == b,
            Self::Ne => a != b,
            Self::Lt => a < b,
            Self::Le => a <= b,
            Self::Gt => a > b,
            Self::Ge => a >= b,
        }
    }
    fn value(self, a: Value, b: Value) -> bool {
        // Schema validation guarantees same type and the fixed guest width.
        // Comparison work (2*65536^2) fits the declared exact comparison budget.
        a.compare(&b)
            .is_ok_and(|o| self.test(o, std::cmp::Ordering::Equal))
    }
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum Expr {
    Bool(bool),
    Cell {
        location: Location,
        cmp: Cmp,
        value: Value,
    },
    Output {
        index: u64,
        item: Option<Item>,
    },
    Status(Status),
    Step(Cmp, u64),
    Fuel(Cmp, u64),
    Pc(Cmp, u32),
    OutputLen(Cmp, u64),
    Not,
    And,
    Or,
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Edit {
    pub step: u64,
    pub assignments: Vec<(Location, Value)>,
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum Prefix {
    Advance(u64),
    Edit(Edit),
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Manifest {
    pub prefix: Vec<Prefix>,
    pub domains: Vec<Domain>,
    pub allowed: Vec<Status>,
    pub goal: Vec<Expr>,
}
/// Exact problem identity; callers may supply a trusted expected binding.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Binding {
    pub program: Vec<u8>,
    pub tape: Vec<u8>,
    pub initial: Vec<u8>,
    pub anchor: Vec<u8>,
    pub manifest: Manifest,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Key {
    pub cost: u128,
    pub rank: u128,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum Claim {
    Witness,
    Optimal,
    Infeasible,
    Partial,
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Witness {
    pub choices: Vec<u32>,
    pub key: Key,
    pub edits: Vec<Edit>,
    pub outcome_digest: [u8; 32],
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Header {
    pub claim: Claim,
    pub witness: Option<Witness>,
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum Outcome {
    Goal([u8; 32]),
    Rejected { digest: [u8; 32], status: Status },
    Unreachable(u64),
    Unknown,
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum Leaf {
    Evaluated(Outcome),
    CostPruned,
    /// A root-level RUP proof over independently reconstructed Boolean VM constraints.
    SymbolicUnsat {
        additions: Vec<Vec<i32>>,
    },
    Open,
}
/// A leaf of the canonical prefix partition. Leaves occur in increasing mixed-radix rank.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Record {
    pub prefix: Vec<u32>,
    pub bound: Key,
    pub leaf: Leaf,
}
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub max_bytes: u64,
    pub max_frame: usize,
    pub max_records: u64,
    pub max_domains: usize,
    pub max_choices: usize,
    pub max_expr: usize,
    pub max_prefix_actions: usize,
    pub max_guest_steps: u64,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            max_bytes: 64 * 1024 * 1024,
            max_frame: 32 * 1024 * 1024,
            max_records: 1_000_000,
            max_domains: 1024,
            max_choices: 65536,
            max_expr: 65536,
            max_prefix_actions: 100_000,
            max_guest_steps: 100_000_000,
        }
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum VerifyError {
    Invalid(&'static str),
    Limit,
    Io,
}
type Result<T> = std::result::Result<T, VerifyError>;
fn bad(s: &'static str) -> VerifyError {
    VerifyError::Invalid(s)
}
fn vm_error(e: VmError) -> VerifyError {
    if e == VmError::Limit {
        VerifyError::Limit
    } else {
        bad("reference transition")
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Verified {
    pub claim: Claim,
    pub problem_digest: [u8; 32],
    pub cardinality: u128,
    pub witness: Option<Key>,
    pub records: u64,
    pub evaluated: u64,
    pub pruned: u128,
    pub open: u128,
    pub guest_steps: u64,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Verdict {
    Verified(Verified),
    Unknown,
    Rejected(VerifyError),
}
struct Input<R> {
    reader: R,
    remaining: u64,
    max_frame: usize,
}
impl<R: Read> Input<R> {
    fn exact(&mut self, buf: &mut [u8]) -> Result<()> {
        let n = buf.len() as u64;
        if n > self.remaining {
            return Err(VerifyError::Limit);
        }
        self.reader.read_exact(buf).map_err(|e| {
            if e.kind() == io::ErrorKind::UnexpectedEof {
                bad("truncated stream")
            } else {
                VerifyError::Io
            }
        })?;
        self.remaining -= n;
        Ok(())
    }
    fn frame(&mut self) -> Result<Vec<u8>> {
        let mut len = [0; 4];
        self.exact(&mut len)?;
        let n = u32::from_be_bytes(len) as usize;
        if n > self.max_frame || n as u64 > self.remaining {
            return Err(VerifyError::Limit);
        }
        let mut buf = vec![0; n];
        self.exact(&mut buf)?;
        Ok(buf)
    }
    fn eof(&mut self) -> Result<()> {
        let mut b = [0; 1];
        loop {
            match self.reader.read(&mut b) {
                Ok(0) => return Ok(()),
                Ok(_) => return Err(bad("trailing bytes")),
                Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
                Err(_) => return Err(VerifyError::Io),
            }
        }
    }
}
fn json<T: DeserializeOwned + Serialize>(bytes: &[u8]) -> Result<T> {
    let x: T = serde_json::from_slice(bytes).map_err(|_| bad("JSON schema"))?;
    if serde_json::to_vec(&x).map_err(|_| bad("JSON encode"))? != bytes {
        return Err(bad("noncanonical JSON"));
    }
    Ok(x)
}
fn wire_json<T: Serialize>(v: &T) -> io::Result<Vec<u8>> {
    serde_json::to_vec(v).map_err(io::Error::other)
}
fn frame<W: Write>(w: &mut W, b: &[u8]) -> io::Result<()> {
    let n = u32::try_from(b.len()).map_err(|_| io::Error::other("frame size"))?;
    w.write_all(&n.to_be_bytes())?;
    w.write_all(b)
}
/// Streaming producer helper; does not certify its own output.
pub struct Writer<W: Write> {
    out: W,
}
impl<W: Write> Writer<W> {
    pub fn new(mut out: W, b: &Binding, h: &Header) -> io::Result<Self> {
        out.write_all(MAGIC)?;
        for raw in [&b.program, &b.tape, &b.initial, &b.anchor] {
            frame(&mut out, raw)?;
        }
        frame(&mut out, &wire_json(&b.manifest)?)?;
        frame(&mut out, &wire_json(h)?)?;
        Ok(Self { out })
    }
    pub fn record(&mut self, r: &Record) -> io::Result<()> {
        frame(&mut self.out, &wire_json(r)?)
    }
    pub fn finish(mut self) -> io::Result<W> {
        frame(&mut self.out, &[])?;
        Ok(self.out)
    }
}
fn binding_digest(b: &Binding, manifest_bytes: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"janus:certificate-problem:v1\0");
    for raw in [
        &b.program[..],
        &b.tape[..],
        &b.initial[..],
        &b.anchor[..],
        manifest_bytes,
    ] {
        h.update((raw.len() as u64).to_be_bytes());
        h.update(raw);
    }
    h.finalize().into()
}
fn ty(m: &Machine, l: Location) -> Option<Ty> {
    let p = m.program().program();
    match l {
        Location::Register(i) => p.registers.get(i as usize).copied(),
        Location::Heap(i) if i < p.heap.capacity => Some(p.heap.ty),
        Location::Heap(_) => None,
        Location::Cursor => Some(Ty::U64),
    }
}
fn validate_goal(m: &Machine, f: &Manifest, limits: Limits) -> Result<()> {
    if f.goal.len() > limits.max_expr {
        return Err(VerifyError::Limit);
    }
    if f.allowed.is_empty()
        || f.allowed.len() > 9
        || f.allowed.contains(&Status::Running)
        || f.allowed
            .iter()
            .enumerate()
            .any(|(i, s)| f.allowed[..i].contains(s))
    {
        return Err(bad("allowed status"));
    }
    let mut depth = 0usize;
    for e in &f.goal {
        match e.clone() {
            Expr::Not => {
                if depth == 0 {
                    return Err(bad("postfix stack"));
                }
            }
            Expr::And | Expr::Or => {
                if depth < 2 {
                    return Err(bad("postfix stack"));
                }
                depth -= 1;
            }
            Expr::Cell {
                location,
                value,
                cmp,
            } => {
                if ty(m, location) != Some(value.ty())
                    || !value.within_guest_limits()
                    || (value.ty() == Ty::Bool && !matches!(cmp, Cmp::Eq | Cmp::Ne))
                {
                    return Err(bad("goal cell"));
                }
                depth += 1;
            }
            Expr::Output { item: Some(i), .. } => {
                if m.program()
                    .program()
                    .channels
                    .get(i.channel as usize)
                    .map(|c| c.ty)
                    != Some(i.value.ty())
                    || !i.value.within_guest_limits()
                {
                    return Err(bad("goal output"));
                }
                depth += 1;
            }
            _ => depth += 1,
        }
    }
    if depth != 1 {
        return Err(bad("postfix stack"));
    }
    Ok(())
}
fn goal(m: &Machine, f: &Manifest, s: &State) -> bool {
    if !f.allowed.contains(&s.status) {
        return false;
    }
    let mut stack: Vec<bool> = Vec::new();
    for e in &f.goal {
        let v = match e.clone() {
            Expr::Bool(v) => v,
            Expr::Status(v) => s.status == v,
            Expr::Step(c, v) => c.test(s.step, v),
            Expr::Fuel(c, v) => c.test(s.fuel, v),
            Expr::Pc(c, v) => c.test(s.pc, v),
            Expr::OutputLen(c, v) => c.test(s.output.len() as u64, v),
            Expr::Output { index, item } => {
                usize::try_from(index)
                    .ok()
                    .and_then(|i| s.output.get(i))
                    .cloned()
                    == item
            }
            Expr::Cell {
                location,
                cmp,
                value,
            } => {
                let actual = match location {
                    Location::Register(i) => s.registers[i as usize].clone(),
                    Location::Heap(i) => s
                        .heap
                        .get(&i)
                        .cloned()
                        .unwrap_or_else(|| m.program().program().heap.default.clone()),
                    Location::Cursor => Value::U64(s.cursor),
                };
                cmp.value(actual, value)
            }
            Expr::Not => !stack.pop().expect("validated goal"),
            Expr::And => {
                let b = stack.pop().expect("validated goal");
                stack.pop().expect("validated goal") && b
            }
            Expr::Or => {
                let b = stack.pop().expect("validated goal");
                stack.pop().expect("validated goal") || b
            }
        };
        stack.push(v);
    }
    stack == [true]
}
struct Model {
    machine: Machine,
    root: State,
    manifest: Manifest,
    suffix: Vec<u128>,
}
fn step(m: &Machine, s: &State, remaining: &mut u64) -> Result<State> {
    if *remaining == 0 {
        return Err(VerifyError::Limit);
    }
    *remaining -= 1;
    Ok(m.step(s).map_err(vm_error)?.0)
}
fn edit(m: &Machine, s: &State, e: &Edit) -> Result<State> {
    if e.step != s.step
        || e.assignments.is_empty()
        || e.assignments.windows(2).any(|p| p[0].0 >= p[1].0)
    {
        return Err(bad("edit order/boundary"));
    }
    m.intervene(s, &e.assignments).map_err(vm_error)
}
impl Model {
    fn new(b: Binding, limits: Limits, remaining: &mut u64) -> Result<Self> {
        let p = VerifiedProgram::from_canonical(&b.program).map_err(|_| bad("program"))?;
        let tape = decode_tape(&b.tape).map_err(|_| bad("tape"))?;
        let m = Machine::new(p, tape).map_err(vm_error)?;
        let mut s = m
            .decode_state(&b.initial)
            .map_err(|_| bad("initial state"))?;
        if m.initial(Some(s.registers.clone()), s.heap.clone(), s.fuel)
            .map_err(vm_error)?
            != s
        {
            return Err(bad("non-genesis initial state"));
        }
        let expected = m.decode_state(&b.anchor).map_err(|_| bad("anchor state"))?;
        if b.manifest.prefix.len() > limits.max_prefix_actions {
            return Err(VerifyError::Limit);
        }
        for a in &b.manifest.prefix {
            match a {
                Prefix::Advance(n) => {
                    if *n == 0 || *n > s.fuel {
                        return Err(bad("prefix advance"));
                    }
                    for _ in 0..*n {
                        s = step(&m, &s, remaining)?;
                    }
                }
                Prefix::Edit(e) => s = edit(&m, &s, e)?,
            }
        }
        if s != expected {
            return Err(bad("prefix anchor mismatch"));
        }
        let f = b.manifest;
        if f.domains.len() > limits.max_domains.min(1024) {
            return Err(VerifyError::Limit);
        }
        validate_goal(&m, &f, limits)?;
        let mut total = 0usize;
        let mut targets = BTreeSet::new();
        let mut max_cost = 0u128;
        for d in &f.domains {
            if d.step < s.step
                || d.target == Location::Cursor
                || !targets.insert((d.step, d.target))
                || d.choices.first() != Some(&Choice::NoChange)
            {
                return Err(bad("domain"));
            }
            let ty = ty(&m, d.target).ok_or(bad("domain target"))?;
            total = total
                .checked_add(d.choices.len())
                .ok_or(bad("choice count overflow"))?;
            if total > limits.max_choices {
                return Err(VerifyError::Limit);
            }
            let mut seen = BTreeSet::new();
            let mut max = 0u128;
            for c in &d.choices[1..] {
                match c.clone() {
                    Choice::Set { value, cost }
                        if value.ty() == ty && value.within_guest_limits() =>
                    {
                        let mut encoded = Vec::new();
                        value.encode(&mut encoded);
                        if !seen.insert(encoded) {
                            return Err(bad("duplicate alternative"));
                        }
                        max = max.max(cost);
                    }
                    _ => return Err(bad("choice type/order")),
                }
            }
            max_cost = max_cost.checked_add(max).ok_or(bad("cost overflow"))?;
        }
        let mut suffix = vec![1u128; f.domains.len() + 1];
        for i in (0..f.domains.len()).rev() {
            suffix[i] = suffix[i + 1]
                .checked_mul(f.domains[i].choices.len() as u128)
                .ok_or(bad("cardinality overflow"))?;
        }
        Ok(Self {
            machine: m,
            root: s,
            manifest: f,
            suffix,
        })
    }
    fn bound(&self, p: &[u32]) -> Result<(Key, u128)> {
        if p.len() > self.manifest.domains.len() {
            return Err(bad("prefix depth"));
        }
        let mut k = Key { cost: 0, rank: 0 };
        for (i, &j) in p.iter().enumerate() {
            let c = self.manifest.domains[i]
                .choices
                .get(j as usize)
                .ok_or(bad("choice index"))?;
            k.cost = k.cost.checked_add(c.cost()).ok_or(bad("cost overflow"))?;
            k.rank = k
                .rank
                .checked_add(
                    u128::from(j)
                        .checked_mul(self.suffix[i + 1])
                        .ok_or(bad("rank overflow"))?,
                )
                .ok_or(bad("rank overflow"))?;
        }
        Ok((k, self.suffix[p.len()]))
    }
    fn schedule(&self, p: &[u32]) -> Result<Vec<Edit>> {
        if p.len() != self.manifest.domains.len() {
            return Err(bad("nonleaf assignment"));
        }
        self.bound(p)?;
        let mut map: BTreeMap<u64, Vec<(Location, Value)>> = BTreeMap::new();
        for (d, &i) in self.manifest.domains.iter().zip(p) {
            if let Choice::Set { value, .. } = &d.choices[i as usize] {
                map.entry(d.step)
                    .or_default()
                    .push((d.target, value.clone()));
            }
        }
        Ok(map
            .into_iter()
            .map(|(step, mut assignments)| {
                assignments.sort_by_key(|x| x.0);
                Edit { step, assignments }
            })
            .collect())
    }
    fn replay(&self, p: &[u32], remaining: &mut u64) -> Result<Outcome> {
        let schedule = self.schedule(p)?;
        let mut pending = schedule.iter().peekable();
        let mut s = self.root.clone();
        while s.status == Status::Running {
            if let Some(e) = pending.peek() {
                if e.step == s.step {
                    s = edit(&self.machine, &s, e)?;
                    pending.next();
                }
            }
            s = step(&self.machine, &s, remaining)?;
        }
        if let Some(e) = pending.peek() {
            return Ok(Outcome::Unreachable(e.step));
        }
        let digest = s.digest();
        Ok(if goal(&self.machine, &self.manifest, &s) {
            Outcome::Goal(digest)
        } else {
            Outcome::Rejected {
                digest,
                status: s.status,
            }
        })
    }
}
fn verify_inner<R: Read>(
    reader: R,
    limits: Limits,
    expected: Option<&Binding>,
) -> Result<Verified> {
    let mut input = Input {
        reader,
        remaining: limits.max_bytes,
        max_frame: limits.max_frame,
    };
    let mut magic = vec![0; MAGIC.len()];
    input.exact(&mut magic)?;
    if magic != MAGIC {
        return Err(bad("version"));
    }
    let program = input.frame()?;
    let tape = input.frame()?;
    let initial = input.frame()?;
    let anchor = input.frame()?;
    let manifest_bytes = input.frame()?;
    let manifest = json(&manifest_bytes)?;
    let header: Header = json(&input.frame()?)?;
    let binding = Binding {
        program,
        tape,
        initial,
        anchor,
        manifest,
    };
    if expected.is_some_and(|x| *x != binding) {
        return Err(bad("unexpected problem binding"));
    }
    let digest = binding_digest(&binding, &manifest_bytes);
    let mut remaining = limits.max_guest_steps;
    let model = Model::new(binding, limits, &mut remaining)?;
    let witness = match &header.witness {
        Some(w) => {
            if header.claim == Claim::Infeasible {
                return Err(bad("infeasible witness"));
            }
            let (k, _) = model.bound(&w.choices)?;
            if k != w.key || model.schedule(&w.choices)? != w.edits {
                return Err(bad("witness cost/rank/edits"));
            }
            if model.replay(&w.choices, &mut remaining)? != Outcome::Goal(w.outcome_digest) {
                return Err(bad("witness replay"));
            }
            Some(k)
        }
        None => {
            if matches!(header.claim, Claim::Witness | Claim::Optimal) {
                return Err(bad("missing witness"));
            }
            None
        }
    };
    let cardinality = model.suffix[0];
    let mut cursor = 0u128;
    let mut records = 0u64;
    let mut evaluated = 0u64;
    let mut pruned = 0u128;
    let mut open = 0u128;
    let mut symbolic_work = symbolic_proof::WORK;
    loop {
        let raw = input.frame()?;
        if raw.is_empty() {
            break;
        }
        if records >= limits.max_records {
            return Err(VerifyError::Limit);
        }
        if header.claim == Claim::Witness {
            return Err(bad("witness has partition"));
        }
        let r: Record = json(&raw)?;
        let (key, count) = model.bound(&r.prefix)?;
        if key != r.bound || key.rank != cursor {
            return Err(bad("partition gap/overlap/bound"));
        }
        cursor = cursor.checked_add(count).ok_or(bad("partition overflow"))?;
        if cursor > cardinality {
            return Err(bad("partition overflow"));
        }
        match r.leaf {
            Leaf::CostPruned => {
                if witness.is_none_or(|w| key <= w) {
                    return Err(bad("invalid cost prune"));
                }
                pruned = pruned.checked_add(count).ok_or(bad("pruned overflow"))?;
            }
            Leaf::SymbolicUnsat { additions } => {
                if !r.prefix.is_empty()
                    || records != 0
                    || !matches!(header.claim, Claim::Infeasible | Claim::Optimal)
                {
                    return Err(bad("symbolic proof requires complete root partition"));
                }
                symbolic_proof::check(&model, &r.prefix, witness, &additions, &mut symbolic_work)?;
                pruned = pruned.checked_add(count).ok_or(bad("pruned overflow"))?;
            }
            Leaf::Open => {
                if header.claim != Claim::Partial {
                    return Err(bad("open complete proof"));
                }
                open = open.checked_add(count).ok_or(bad("open overflow"))?;
            }
            Leaf::Evaluated(outcome) => {
                if r.prefix.len() != model.manifest.domains.len() {
                    return Err(bad("evaluated nonleaf"));
                }
                if outcome == Outcome::Unknown {
                    if header.claim != Claim::Partial && witness.is_none_or(|w| key <= w) {
                        return Err(bad("undominated unknown"));
                    }
                    open = open.checked_add(1).ok_or(bad("open overflow"))?;
                } else {
                    let actual = model.replay(&r.prefix, &mut remaining)?;
                    if actual != outcome {
                        return Err(bad("leaf outcome"));
                    }
                    if matches!(actual, Outcome::Goal(_))
                        && (header.claim == Claim::Infeasible
                            || header.claim == Claim::Optimal && witness.is_some_and(|w| key < w))
                    {
                        return Err(bad("better feasible leaf"));
                    }
                    evaluated += 1;
                }
            }
        }
        records += 1;
    }
    if header.claim != Claim::Witness && cursor != cardinality {
        return Err(bad("incomplete partition"));
    }
    input.eof()?;
    Ok(Verified {
        claim: header.claim,
        problem_digest: digest,
        cardinality,
        witness,
        records,
        evaluated,
        pruned,
        open,
        guest_steps: limits.max_guest_steps - remaining,
    })
}
/// Resource exhaustion is never a successful verification. Expected binding is compared exactly.
pub fn verify<R: Read>(reader: R, limits: Limits, expected: Option<&Binding>) -> Verdict {
    match verify_inner(reader, limits, expected) {
        Ok(v) => Verdict::Verified(v),
        Err(VerifyError::Limit) => Verdict::Unknown,
        Err(e) => Verdict::Rejected(e),
    }
}

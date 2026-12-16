//! Finite inverse execution. A search result is not yet a portable certificate.
use super::{
    reuse::{self, Engine},
    Vm,
};
use janus_ir::{Ty, Value, VerifiedProgram};
use janus_ref::{Error, Item, Location, Machine, State, Status};
use std::{
    cmp::Reverse,
    collections::{BTreeSet, BinaryHeap},
    time::Instant,
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Choice {
    NoChange,
    Set { value: Value, cost: u128 },
}
impl Choice {
    pub fn cost(&self) -> u128 {
        match self {
            Self::NoChange => 0,
            Self::Set { cost, .. } => *cost,
        }
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Domain {
    pub step: u64,
    pub target: Location,
    pub choices: Vec<Choice>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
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
/// Bounded, total postfix Boolean expression. Missing outputs are explicit Option values.
#[derive(Clone, Debug, Eq, PartialEq)]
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
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Manifest {
    pub domains: Vec<Domain>,
    pub goal: Vec<Expr>,
    pub allowed_status: Vec<Status>,
}
impl Default for Manifest {
    fn default() -> Self {
        Self {
            domains: vec![],
            goal: vec![Expr::Bool(true)],
            allowed_status: vec![Status::Halted],
        }
    }
}
#[derive(Clone, Copy, Debug)]
pub struct SchemaLimits {
    pub max_domains: usize,
    pub max_choices: usize,
    pub max_expr: usize,
    pub max_product: u128,
}
impl Default for SchemaLimits {
    fn default() -> Self {
        Self {
            max_domains: 64,
            max_choices: 65536,
            max_expr: 4096,
            max_product: u128::MAX,
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SchemaError {
    InvalidRoot,
    InvalidDomain,
    InvalidGoal,
    Limit,
    Overflow,
    InvalidCandidate,
}
pub struct Problem {
    program: VerifiedProgram,
    tape: Vec<Item>,
    root: State,
    manifest: Manifest,
    suffix: Vec<u128>,
}
fn cell_type(p: &VerifiedProgram, l: Location) -> Option<Ty> {
    let p = p.program();
    match l {
        Location::Register(i) => p.registers.get(i as usize).copied(),
        Location::Heap(i) if i < p.heap.capacity => Some(p.heap.ty),
        Location::Heap(_) => None,
        Location::Cursor => Some(Ty::U64),
    }
}
impl Problem {
    pub fn new(
        machine: &Machine,
        root: &State,
        manifest: Manifest,
        limits: SchemaLimits,
    ) -> Result<Self, SchemaError> {
        machine
            .validate(root)
            .map_err(|_| SchemaError::InvalidRoot)?;
        if manifest.domains.len() > limits.max_domains.min(1024)
            || manifest.goal.len() > limits.max_expr.min(65536)
        {
            return Err(SchemaError::Limit);
        }
        let mut targets = BTreeSet::new();
        let mut total = 0usize;
        let mut max_cost = 0u128;
        for d in &manifest.domains {
            if d.step < root.step
                || d.target == Location::Cursor
                || !targets.insert((d.step, d.target))
                || d.choices.first() != Some(&Choice::NoChange)
            {
                return Err(SchemaError::InvalidDomain);
            }
            let ty = cell_type(machine.program(), d.target).ok_or(SchemaError::InvalidDomain)?;
            total = total
                .checked_add(d.choices.len())
                .ok_or(SchemaError::Overflow)?;
            if total > limits.max_choices {
                return Err(SchemaError::Limit);
            }
            let mut max = 0;
            let mut values = Vec::new();
            for c in &d.choices[1..] {
                match c.clone() {
                    Choice::Set { value, cost }
                        if value.ty() == ty && value.within_guest_limits() =>
                    {
                        if values.contains(&value) {
                            return Err(SchemaError::InvalidDomain);
                        }
                        values.push(value);
                        max = max.max(cost);
                    }
                    _ => return Err(SchemaError::InvalidDomain),
                }
            }
            max_cost = max_cost.checked_add(max).ok_or(SchemaError::Overflow)?;
        }
        let mut suffix = vec![1u128; manifest.domains.len() + 1];
        for i in (0..manifest.domains.len()).rev() {
            suffix[i] = suffix[i + 1]
                .checked_mul(manifest.domains[i].choices.len() as u128)
                .ok_or(SchemaError::Overflow)?;
        }
        if suffix[0] > limits.max_product {
            return Err(SchemaError::Limit);
        }
        if manifest.allowed_status.is_empty()
            || manifest.allowed_status.len() > 9
            || manifest.allowed_status.contains(&Status::Running)
        {
            return Err(SchemaError::InvalidGoal);
        }
        for (i, s) in manifest.allowed_status.iter().enumerate() {
            if manifest.allowed_status[..i].contains(s) {
                return Err(SchemaError::InvalidGoal);
            }
        }
        let mut depth = 0usize;
        for e in &manifest.goal {
            match e.clone() {
                Expr::Not => {
                    if depth == 0 {
                        return Err(SchemaError::InvalidGoal);
                    }
                }
                Expr::And | Expr::Or => {
                    if depth < 2 {
                        return Err(SchemaError::InvalidGoal);
                    }
                    depth -= 1;
                }
                Expr::Cell {
                    location,
                    cmp,
                    value,
                } => {
                    if cell_type(machine.program(), location) != Some(value.ty())
                        || !value.within_guest_limits()
                        || (value.ty() == Ty::Bool && !matches!(cmp, Cmp::Eq | Cmp::Ne))
                    {
                        return Err(SchemaError::InvalidGoal);
                    }
                    depth += 1;
                }
                Expr::Output {
                    item: Some(item), ..
                } => {
                    if machine
                        .program()
                        .program()
                        .channels
                        .get(item.channel as usize)
                        .map(|c| c.ty)
                        != Some(item.value.ty())
                        || !item.value.within_guest_limits()
                    {
                        return Err(SchemaError::InvalidGoal);
                    }
                    depth += 1;
                }
                _ => depth += 1,
            }
        }
        if depth != 1 {
            return Err(SchemaError::InvalidGoal);
        }
        Ok(Self {
            program: machine.program().clone(),
            tape: machine.tape().to_vec(),
            root: root.clone(),
            manifest,
            suffix,
        })
    }
    pub fn program(&self) -> &VerifiedProgram {
        &self.program
    }
    pub fn tape(&self) -> &[Item] {
        &self.tape
    }
    pub fn root(&self) -> &State {
        &self.root
    }
    pub fn manifest(&self) -> &Manifest {
        &self.manifest
    }
    pub fn cardinality(&self) -> u128 {
        self.suffix[0]
    }
    /// For a prefix, the minimum possible (cost, rank) is the assigned cost and zero-suffix rank.
    pub fn bound(&self, choices: &[usize]) -> Result<Key, SchemaError> {
        if choices.len() > self.manifest.domains.len() {
            return Err(SchemaError::InvalidCandidate);
        }
        let mut key = Key { cost: 0, rank: 0 };
        for (i, &j) in choices.iter().enumerate() {
            let c = self.manifest.domains[i]
                .choices
                .get(j)
                .ok_or(SchemaError::InvalidCandidate)?;
            key.cost = key
                .cost
                .checked_add(c.cost())
                .ok_or(SchemaError::Overflow)?;
            key.rank = key
                .rank
                .checked_add(
                    (j as u128)
                        .checked_mul(self.suffix[i + 1])
                        .ok_or(SchemaError::Overflow)?,
                )
                .ok_or(SchemaError::Overflow)?;
        }
        Ok(key)
    }
    pub fn choices_at(&self, rank: u128) -> Result<Vec<usize>, SchemaError> {
        if rank >= self.cardinality() {
            return Err(SchemaError::InvalidCandidate);
        }
        Ok(self
            .manifest
            .domains
            .iter()
            .enumerate()
            .map(|(i, d)| ((rank / self.suffix[i + 1]) % (d.choices.len() as u128)) as usize)
            .collect())
    }
    pub fn schedule(&self, choices: &[usize]) -> Result<reuse::Schedule, SchemaError> {
        if choices.len() != self.manifest.domains.len() {
            return Err(SchemaError::InvalidCandidate);
        }
        self.bound(choices)?;
        let mut schedule = reuse::Schedule::new();
        for (d, &i) in self.manifest.domains.iter().zip(choices) {
            if let Choice::Set { value, .. } = &d.choices[i] {
                schedule
                    .entry(d.step)
                    .or_default()
                    .push((d.target, value.clone()));
            }
        }
        for edits in schedule.values_mut() {
            edits.sort_by_key(|e| e.0);
        }
        Ok(schedule)
    }
    /// Evaluate only a structurally valid terminal state from this problem.
    pub fn satisfies(&self, s: &State) -> bool {
        if !self.manifest.allowed_status.contains(&s.status) {
            return false;
        }
        let mut stack = Vec::new();
        for e in &self.manifest.goal {
            let value = match e.clone() {
                Expr::Bool(x) => x,
                Expr::Status(x) => s.status == x,
                Expr::Step(c, x) => c.test(s.step, x),
                Expr::Fuel(c, x) => c.test(s.fuel, x),
                Expr::Pc(c, x) => c.test(s.pc, x),
                Expr::OutputLen(c, x) => c.test(s.output.len() as u64, x),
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
                        Location::Register(i) => s.registers.get(i as usize).cloned(),
                        Location::Heap(i) => Some(
                            s.heap
                                .get(&i)
                                .cloned()
                                .unwrap_or_else(|| self.program.program().heap.default.clone()),
                        ),
                        Location::Cursor => Some(Value::U64(s.cursor)),
                    };
                    actual.is_some_and(|v| cmp.value(v, value))
                }
                Expr::Not => !stack.pop().unwrap_or(false),
                Expr::And => {
                    let b = stack.pop().unwrap_or(false);
                    stack.pop().unwrap_or(false) && b
                }
                Expr::Or => {
                    let b = stack.pop().unwrap_or(false);
                    stack.pop().unwrap_or(false) || b
                }
            };
            stack.push(value);
        }
        stack == [true]
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct Key {
    pub cost: u128,
    pub rank: u128,
}
#[derive(Clone, Copy, Debug)]
pub struct SearchLimits {
    pub max_candidates: u64,
    pub max_nodes: u64,
    pub max_frontier: usize,
    pub max_ledger: usize,
    pub max_guest_steps: u64,
}
impl Default for SearchLimits {
    fn default() -> Self {
        Self {
            max_candidates: 100_000,
            max_nodes: 1_000_000,
            max_frontier: 100_000,
            max_ledger: 100_000,
            max_guest_steps: 1_000_000,
        }
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Outcome {
    Goal { digest: [u8; 32] },
    Rejected { digest: [u8; 32], status: Status },
    Unreachable { step: u64 },
    Unknown(Error),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Evaluation {
    pub outcome: Outcome,
    pub reached: Vec<u64>,
    pub guest_steps: u64,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Witness {
    pub choices: Vec<usize>,
    pub key: Key,
    pub digest: [u8; 32],
    pub reached: Vec<u64>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RecordKind {
    Evaluated(Outcome),
    BoundPruned,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Record {
    pub prefix: Vec<usize>,
    pub bound: Key,
    pub kind: RecordKind,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Pending {
    pub prefix: Vec<usize>,
    pub bound: Key,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Verdict {
    Optimal,
    Infeasible,
    FeasibleNotProven,
    Unknown,
}
#[derive(Clone, Debug, Default)]
pub struct Stats {
    pub considered: u64,
    pub nodes: u64,
    pub pruned: u64,
    pub unresolved: u64,
    pub guest_steps: u64,
    pub reference_replay_steps: u64,
    pub cancelled: bool,
    pub elapsed_ns: u128,
    pub reuse: reuse::Stats,
}
#[derive(Clone, Debug)]
pub struct Report {
    pub verdict: Verdict,
    pub witness: Option<Witness>,
    pub lower_bound: Option<u128>,
    pub ledger: Vec<Record>,
    pub pending: Vec<Pending>,
    /// Reference enumeration's unexplored suffix [rank, cardinality).
    pub remaining_from_rank: Option<u128>,
    pub stats: Stats,
}
fn finish_eval(
    p: &Problem,
    s: &State,
    reached: Vec<u64>,
    next: Option<u64>,
    error: Option<Error>,
) -> Evaluation {
    let outcome = if let Some(e) = error {
        Outcome::Unknown(e)
    } else if let Some(step) = next {
        Outcome::Unreachable { step }
    } else if s.status == Status::Running {
        Outcome::Unknown(Error::Invariant)
    } else if p.satisfies(s) {
        Outcome::Goal { digest: s.digest() }
    } else {
        Outcome::Rejected {
            digest: s.digest(),
            status: s.status,
        }
    };
    Evaluation {
        outcome,
        reached,
        guest_steps: s.step - p.root.step,
    }
}
/// Independent, simple streaming reference candidate execution, without optimized dispatch or cache.
fn reference_eval(
    p: &Problem,
    m: &Machine,
    choices: &[usize],
    max_steps: u64,
) -> Result<Evaluation, SchemaError> {
    reference_eval_cancellable(p, m, choices, max_steps, None)
}
fn cancelled(flag: Option<&std::sync::atomic::AtomicBool>) -> bool {
    flag.is_some_and(|f| f.load(std::sync::atomic::Ordering::Acquire))
}
fn reference_eval_cancellable(
    p: &Problem,
    m: &Machine,
    choices: &[usize],
    max_steps: u64,
    cancel: Option<&std::sync::atomic::AtomicBool>,
) -> Result<Evaluation, SchemaError> {
    let schedule = p.schedule(choices)?;
    let mut pending = schedule.iter().peekable();
    let mut s = p.root.clone();
    let mut reached = Vec::new();
    let mut error = None;
    while s.status == Status::Running {
        if cancelled(cancel) {
            error = Some(Error::Limit);
            break;
        }
        if let Some((&k, e)) = pending.peek().copied() {
            if k == s.step {
                match m.intervene(&s, e) {
                    Ok(n) => {
                        s = n;
                        reached.push(k);
                        pending.next();
                    }
                    Err(e) => {
                        error = Some(e);
                        break;
                    }
                }
            }
        }
        if s.step - p.root.step >= max_steps {
            error = Some(Error::Limit);
            break;
        }
        match m.step(&s) {
            Ok((n, _)) => s = n,
            Err(e) => {
                error = Some(e);
                break;
            }
        }
    }
    Ok(finish_eval(
        p,
        &s,
        reached,
        pending.peek().map(|(&k, _)| k),
        error,
    ))
}
/// Recompute a candidate from the fixed root, with the reference interpreter alone.
pub fn evaluate_reference(
    p: &Problem,
    choices: &[usize],
    max_steps: u64,
) -> Result<Evaluation, SchemaError> {
    let m =
        Machine::new(p.program.clone(), p.tape.clone()).map_err(|_| SchemaError::InvalidRoot)?;
    reference_eval(p, &m, choices, max_steps)
}
fn optimized_eval(
    p: &Problem,
    e: &mut Engine,
    root: &super::Root,
    choices: &[usize],
    max_steps: u64,
) -> Result<Evaluation, SchemaError> {
    optimized_eval_cancellable(p, e, root, choices, max_steps, None)
}
fn optimized_eval_cancellable(
    p: &Problem,
    e: &mut Engine,
    root: &super::Root,
    choices: &[usize],
    max_steps: u64,
    cancel: Option<&std::sync::atomic::AtomicBool>,
) -> Result<Evaluation, SchemaError> {
    let schedule = p.schedule(choices)?;
    let mut pending = schedule.iter().peekable();
    let mut s = root.clone();
    let mut reached = Vec::new();
    let mut error = None;
    while s.status() == Status::Running {
        if cancelled(cancel) {
            error = Some(Error::Limit);
            break;
        }
        if let Some((&k, edits)) = pending.peek().copied() {
            if k == s.step() {
                match e.vm().intervene(&s, edits) {
                    Ok(n) => {
                        s = n;
                        reached.push(k);
                        pending.next();
                    }
                    Err(err) => {
                        error = Some(err);
                        break;
                    }
                }
            }
        }
        let remaining = max_steps.saturating_sub(s.step() - root.step());
        if remaining == 0 {
            error = Some(Error::Limit);
            break;
        }
        let distance = pending
            .peek()
            .map_or(remaining, |(&k, _)| remaining.min(k - s.step()));
        match e.advance(&s, usize::try_from(distance).unwrap_or(usize::MAX)) {
            Ok(span) => s = span.end().clone(),
            Err(err) => {
                error = Some(err);
                break;
            }
        }
    }
    Ok(finish_eval(
        p,
        &s.snapshot(),
        reached,
        pending.peek().map(|(&k, _)| k),
        error,
    ))
}
fn empty() -> Report {
    Report {
        verdict: Verdict::Unknown,
        witness: None,
        lower_bound: None,
        ledger: Vec::new(),
        pending: Vec::new(),
        remaining_from_rank: None,
        stats: Stats::default(),
    }
}
fn count(r: &mut Report, e: &Evaluation) {
    r.stats.considered += 1;
    r.stats.guest_steps = r.stats.guest_steps.saturating_add(e.guest_steps);
}
fn update(r: &mut Report, key: Key, choices: &[usize], e: &Evaluation) {
    if let Outcome::Goal { digest } = e.outcome {
        if r.witness.as_ref().is_none_or(|w| key < w.key) {
            r.witness = Some(Witness {
                choices: choices.to_vec(),
                key,
                digest,
                reached: e.reached.clone(),
            });
        }
    }
}
fn classify(r: &mut Report, remaining_bound: Option<Key>) {
    let mut lower = r.witness.as_ref().map(|w| w.key.cost);
    let mut threat = false;
    for key in r
        .ledger
        .iter()
        .filter_map(|x| {
            matches!(x.kind, RecordKind::Evaluated(Outcome::Unknown(_))).then_some(x.bound)
        })
        .chain(r.pending.iter().map(|p| p.bound))
        .chain(remaining_bound)
    {
        lower = Some(lower.map_or(key.cost, |x| x.min(key.cost)));
        if r.witness.as_ref().is_none_or(|w| key <= w.key) {
            threat = true;
        }
    }
    r.lower_bound = lower;
    r.verdict = match (r.witness.is_some(), threat) {
        (true, false) => Verdict::Optimal,
        (false, false) => Verdict::Infeasible,
        (true, true) => Verdict::FeasibleNotProven,
        (false, true) => Verdict::Unknown,
    };
}
/// Independent canonical mixed-radix enumeration; no cost pruning or VFR.
pub fn solve_reference(p: &Problem, limits: SearchLimits) -> Result<Report, SchemaError> {
    let start = Instant::now();
    let m =
        Machine::new(p.program.clone(), p.tape.clone()).map_err(|_| SchemaError::InvalidRoot)?;
    let mut r = empty();
    let mut rank = 0;
    while rank < p.cardinality()
        && r.stats.considered < limits.max_candidates
        && r.stats.nodes < limits.max_nodes
        && r.ledger.len() < limits.max_ledger
    {
        let choices = p.choices_at(rank)?;
        let key = p.bound(&choices)?;
        let e = reference_eval(p, &m, &choices, limits.max_guest_steps)?;
        count(&mut r, &e);
        r.stats.nodes += 1;
        if matches!(e.outcome, Outcome::Unknown(_)) {
            r.stats.unresolved += 1;
        }
        update(&mut r, key, &choices, &e);
        r.ledger.push(Record {
            prefix: choices,
            bound: key,
            kind: RecordKind::Evaluated(e.outcome),
        });
        rank += 1;
    }
    let remaining = if rank < p.cardinality() {
        r.remaining_from_rank = Some(rank);
        Some(Key { cost: 0, rank })
    } else {
        None
    };
    classify(&mut r, remaining);
    r.stats.elapsed_ns = start.elapsed().as_nanos();
    Ok(r)
}
/// Best-first exact branch and bound. Every removed subtree appears in the ledger.
pub fn solve(p: &Problem, cfg: reuse::Config, limits: SearchLimits) -> Result<Report, SchemaError> {
    let start = Instant::now();
    let m =
        Machine::new(p.program.clone(), p.tape.clone()).map_err(|_| SchemaError::InvalidRoot)?;
    let vm = Vm::new(p.program.clone(), p.tape.clone()).map_err(|_| SchemaError::InvalidRoot)?;
    let mut engine = Engine::new(vm, cfg).map_err(|_| SchemaError::Limit)?;
    let root = engine
        .vm()
        .import(&p.root)
        .map_err(|_| SchemaError::InvalidRoot)?;
    let mut r = empty();
    let mut q = BinaryHeap::new();
    q.push(Reverse((p.bound(&[])?, Vec::<usize>::new())));
    while let Some(Reverse((key, prefix))) = q.pop() {
        if r.stats.nodes >= limits.max_nodes || r.ledger.len() >= limits.max_ledger {
            q.push(Reverse((key, prefix)));
            break;
        }
        if r.witness.as_ref().is_some_and(|w| key > w.key) {
            r.stats.nodes += 1;
            r.stats.pruned += 1;
            r.ledger.push(Record {
                prefix,
                bound: key,
                kind: RecordKind::BoundPruned,
            });
            continue;
        }
        if prefix.len() == p.manifest.domains.len() {
            if r.stats.considered >= limits.max_candidates {
                q.push(Reverse((key, prefix)));
                break;
            }
            r.stats.nodes += 1;
            let mut e = optimized_eval(p, &mut engine, &root, &prefix, limits.max_guest_steps)?;
            count(&mut r, &e);
            if matches!(e.outcome, Outcome::Goal { .. }) {
                let independent = reference_eval(p, &m, &prefix, limits.max_guest_steps)?;
                r.stats.reference_replay_steps = r
                    .stats
                    .reference_replay_steps
                    .saturating_add(independent.guest_steps);
                if independent != e {
                    e.outcome = Outcome::Unknown(Error::Invariant);
                }
            }
            if matches!(e.outcome, Outcome::Unknown(_)) {
                r.stats.unresolved += 1;
            }
            update(&mut r, key, &prefix, &e);
            r.ledger.push(Record {
                prefix,
                bound: key,
                kind: RecordKind::Evaluated(e.outcome),
            });
        } else {
            let n = p.manifest.domains[prefix.len()].choices.len();
            if n > limits.max_frontier.saturating_sub(q.len()) {
                q.push(Reverse((key, prefix)));
                break;
            }
            r.stats.nodes += 1;
            for j in 0..n {
                let mut child = prefix.clone();
                child.push(j);
                q.push(Reverse((p.bound(&child)?, child)));
            }
        }
    }
    r.pending = q
        .into_sorted_vec()
        .into_iter()
        .map(|Reverse((bound, prefix))| Pending { prefix, bound })
        .collect();
    r.pending
        .sort_by(|a, b| a.bound.cmp(&b.bound).then_with(|| a.prefix.cmp(&b.prefix)));
    classify(&mut r, None);
    r.stats.reuse = engine.stats();
    r.stats.elapsed_ns = start.elapsed().as_nanos();
    Ok(r)
}

/// Parallel reference enumeration with deterministic rank batches and independent worker
/// machines. The coordinator alone commits evidence. Cancellation is observed between batches and at guest/segment boundaries;
/// completed evidence remains valid and the unevaluated rank suffix remains explicit.
/// Resource limits are global except max_guest_steps, which is per candidate.
pub fn solve_parallel(
    p: &Problem,
    config: Option<reuse::Config>,
    limits: SearchLimits,
    workers: usize,
    cancel: &std::sync::atomic::AtomicBool,
) -> Result<Report, SchemaError> {
    use std::sync::atomic::Ordering;
    if !(1..=64).contains(&workers) {
        return Err(SchemaError::Limit);
    }
    let start = Instant::now();
    let mut report = empty();
    let bound = p
        .cardinality()
        .min(u128::from(limits.max_candidates))
        .min(u128::from(limits.max_nodes))
        .min(limits.max_ledger as u128);
    let mut rank = 0u128;
    // A small fixed rank window bounds in-flight data independently of worker scheduling.
    let batch_cap = 256usize.min(limits.max_frontier);
    if batch_cap != 0 {
        while rank < bound && !cancel.load(Ordering::Acquire) {
            let batch_count = (bound - rank).min(batch_cap as u128) as usize;
            let active = workers.min(batch_count);
            let per_worker = batch_count.div_ceil(active);
            let results = std::thread::scope(|scope| {
                let mut handles = Vec::new();
                for worker in 0..active {
                    let lo = worker * per_worker;
                    let hi = batch_count.min(lo + per_worker);
                    if lo >= hi {
                        continue;
                    }
                    handles.push(scope.spawn(move || {
                        let m = Machine::new(p.program.clone(), p.tape.clone())
                            .map_err(|_| SchemaError::InvalidRoot)?;
                        let mut opt = if let Some(cfg) = config {
                            let mut cfg = cfg;
                            // Each worker owns a disjoint cache; divide the configured total budget.
                            cfg.max_bytes /= workers;
                            cfg.max_records /= workers;
                            cfg.max_sites /= workers;
                            let vm = Vm::new(p.program.clone(), p.tape.clone())
                                .map_err(|_| SchemaError::InvalidRoot)?;
                            let engine = Engine::new(vm, cfg).map_err(|_| SchemaError::Limit)?;
                            let root = engine
                                .vm()
                                .import(&p.root)
                                .map_err(|_| SchemaError::InvalidRoot)?;
                            Some((engine, root))
                        } else {
                            None
                        };
                        let mut rows = Vec::with_capacity(hi - lo);
                        for i in lo..hi {
                            let choices = p.choices_at(rank + i as u128)?;
                            let key = p.bound(&choices)?;
                            let (mut evaluation, mut replay_steps) =
                                if let Some((e, root)) = &mut opt {
                                    let result = optimized_eval_cancellable(
                                        p,
                                        e,
                                        root,
                                        &choices,
                                        limits.max_guest_steps,
                                        Some(cancel),
                                    )?;
                                    (result, 0)
                                } else {
                                    (
                                        reference_eval_cancellable(
                                            p,
                                            &m,
                                            &choices,
                                            limits.max_guest_steps,
                                            Some(cancel),
                                        )?,
                                        0,
                                    )
                                };
                            if opt.is_some() && matches!(evaluation.outcome, Outcome::Goal { .. }) {
                                let checked = reference_eval_cancellable(
                                    p,
                                    &m,
                                    &choices,
                                    limits.max_guest_steps,
                                    Some(cancel),
                                )?;
                                replay_steps = checked.guest_steps;
                                if checked != evaluation {
                                    evaluation.outcome = match checked.outcome {
                                        Outcome::Unknown(e) => Outcome::Unknown(e),
                                        _ => Outcome::Unknown(Error::Invariant),
                                    };
                                }
                            }
                            rows.push((choices, key, evaluation, replay_steps));
                        }
                        let stats = opt.map_or_else(reuse::Stats::default, |(e, _)| e.stats());
                        Ok::<_, SchemaError>((rows, stats))
                    }));
                }
                handles
                    .into_iter()
                    .map(|h| h.join().map_err(|_| SchemaError::Limit)?)
                    .collect::<Result<Vec<_>, _>>()
            })?;
            for (rows, stats) in results {
                for (choices, key, evaluation, replay_steps) in rows {
                    if key.rank != rank {
                        return Err(SchemaError::InvalidCandidate);
                    }
                    count(&mut report, &evaluation);
                    report.stats.nodes += 1;
                    report.stats.reference_replay_steps = report
                        .stats
                        .reference_replay_steps
                        .saturating_add(replay_steps);
                    if matches!(evaluation.outcome, Outcome::Unknown(_)) {
                        report.stats.unresolved += 1;
                    }
                    update(&mut report, key, &choices, &evaluation);
                    report.ledger.push(Record {
                        prefix: choices,
                        bound: key,
                        kind: RecordKind::Evaluated(evaluation.outcome),
                    });
                    rank += 1;
                }
                let a = &mut report.stats.reuse;
                macro_rules! sum {
                    ($($f:ident),*) => { $(a.$f = a.$f.saturating_add(stats.$f);)* };
                }
                sum!(
                    interpreted,
                    evaluation_attempts,
                    reused,
                    hits,
                    misses,
                    candidates,
                    shape_probes,
                    exact_checks,
                    evictions,
                    rejected_insertions
                );
                // Caches are dropped at the end of each batch; do not report retained bytes.
            }
        }
    }
    let remaining = if rank < p.cardinality() {
        report.remaining_from_rank = Some(rank);
        Some(Key { cost: 0, rank })
    } else {
        None
    };
    classify(&mut report, remaining);
    report.stats.cancelled = cancel.load(Ordering::Acquire);
    report.stats.elapsed_ns = start.elapsed().as_nanos();
    Ok(report)
}

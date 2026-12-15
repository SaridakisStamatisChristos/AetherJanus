//! Exact finite optimization. No causal-slice pruning. Ledger is provisional until independent I verification.
use super::{
    reuse::{Config, Engine, HistoryLimits, Schedule, Stats},
    Vm,
};
use janus_ir::{Ty, Value};
use janus_ref::{Item, Location, Machine, State, Status};
use std::{
    cmp::Reverse,
    collections::{BTreeMap, BTreeSet, BinaryHeap},
    time::Instant,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Choice {
    NoChange,
    Set { value: Value, cost: u128 },
}
impl Choice {
    fn cost(self) -> u128 {
        match self {
            Self::NoChange => 0,
            Self::Set { cost, .. } => cost,
        }
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Domain {
    pub step: u64,
    pub target: Location,
    pub choices: Vec<Choice>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Predicate {
    True,
    Cell { location: Location, value: Value },
    Output { index: u64, item: Option<Item> },
    OutputLen(u64),
    Status(Status),
    All(Vec<Predicate>),
    Any(Vec<Predicate>),
    Not(Box<Predicate>),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Goal {
    pub allowed: Vec<Status>,
    pub predicate: Predicate,
}
impl Default for Goal {
    fn default() -> Self {
        Self {
            allowed: vec![Status::Halted],
            predicate: Predicate::True,
        }
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Manifest {
    pub domains: Vec<Domain>,
    pub goal: Goal,
}
#[derive(Clone, Copy, Debug)]
pub struct SchemaLimits {
    pub max_domains: usize,
    pub max_choices: usize,
    pub max_cardinality: u128,
    pub max_predicate_nodes: usize,
}
impl Default for SchemaLimits {
    fn default() -> Self {
        Self {
            max_domains: 128,
            max_choices: 65536,
            max_cardinality: 1u128 << 64,
            max_predicate_nodes: 4096,
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SearchError {
    Invalid,
    Overflow,
    Limit,
    Invariant,
}
pub struct Problem {
    machine: Machine,
    root: State,
    manifest: Manifest,
    suffix_count: Vec<u128>,
    suffix_min: Vec<u128>,
}
fn target_ty(m: &Machine, l: Location) -> Option<Ty> {
    let p = m.program().program();
    match l {
        Location::Register(i) => p.registers.get(i as usize).copied(),
        Location::Heap(i) if i < p.heap.capacity => Some(p.heap.ty),
        Location::Heap(_) => None,
        Location::Cursor => Some(Ty::U64),
    }
}
fn validate_predicate(
    m: &Machine,
    p: &Predicate,
    n: &mut usize,
    max: usize,
    depth: usize,
) -> Result<(), SearchError> {
    if depth > 64 || *n >= max {
        return Err(SearchError::Limit);
    }
    *n += 1;
    match p {
        Predicate::Cell { location, value } if target_ty(m, *location) != Some(value.ty()) => {
            Err(SearchError::Invalid)
        }
        Predicate::Output { item: Some(i), .. }
            if m.program()
                .program()
                .channels
                .get(i.channel as usize)
                .map(|c| c.ty)
                != Some(i.value.ty()) =>
        {
            Err(SearchError::Invalid)
        }
        Predicate::All(v) | Predicate::Any(v) => {
            for p in v {
                validate_predicate(m, p, n, max, depth + 1)?;
            }
            Ok(())
        }
        Predicate::Not(p) => validate_predicate(m, p, n, max, depth + 1),
        _ => Ok(()),
    }
}
fn eval(m: &Machine, s: &State, p: &Predicate) -> bool {
    match p {
        Predicate::True => true,
        Predicate::Cell { location, value } => match location {
            Location::Register(i) => s.registers[*i as usize] == *value,
            Location::Heap(i) => {
                s.heap
                    .get(i)
                    .copied()
                    .unwrap_or(m.program().program().heap.default)
                    == *value
            }
            Location::Cursor => Value::U64(s.cursor) == *value,
        },
        Predicate::Output { index, item } => {
            usize::try_from(*index)
                .ok()
                .and_then(|i| s.output.get(i))
                .copied()
                == *item
        }
        Predicate::OutputLen(n) => s.output.len() as u64 == *n,
        Predicate::Status(st) => s.status == *st,
        Predicate::All(v) => v.iter().all(|p| eval(m, s, p)),
        Predicate::Any(v) => v.iter().any(|p| eval(m, s, p)),
        Predicate::Not(p) => !eval(m, s, p),
    }
}
impl Problem {
    pub fn new(
        machine: Machine,
        root: State,
        manifest: Manifest,
        limits: SchemaLimits,
    ) -> Result<Self, SearchError> {
        machine.validate(&root).map_err(|_| SearchError::Invalid)?;
        if manifest.domains.len() > limits.max_domains.min(1024) {
            return Err(SearchError::Limit);
        }
        if manifest.goal.allowed.is_empty()
            || manifest.goal.allowed.len() > 9
            || manifest.goal.allowed.contains(&Status::Running)
        {
            return Err(SearchError::Invalid);
        }
        if manifest
            .goal
            .allowed
            .iter()
            .enumerate()
            .any(|(i, s)| manifest.goal.allowed[..i].contains(s))
        {
            return Err(SearchError::Invalid);
        }
        validate_predicate(
            &machine,
            &manifest.goal.predicate,
            &mut 0,
            limits.max_predicate_nodes,
            0,
        )?;
        let mut seen = BTreeSet::new();
        let mut choices = 0usize;
        let mut max_cost = 0u128;
        for d in &manifest.domains {
            if d.step < root.step
                || d.target == Location::Cursor
                || !seen.insert((d.step, d.target))
                || d.choices.first() != Some(&Choice::NoChange)
            {
                return Err(SearchError::Invalid);
            }
            let ty = target_ty(&machine, d.target).ok_or(SearchError::Invalid)?;
            choices = choices
                .checked_add(d.choices.len())
                .ok_or(SearchError::Overflow)?;
            if choices > limits.max_choices {
                return Err(SearchError::Limit);
            }
            let mut max = 0;
            let mut values = BTreeSet::new();
            for c in &d.choices[1..] {
                match *c {
                    Choice::Set { value, cost } if value.ty() == ty => {
                        let mut encoded = Vec::new();
                        value.encode(&mut encoded);
                        if !values.insert(encoded) {
                            return Err(SearchError::Invalid);
                        }
                        max = max.max(cost);
                    }
                    _ => return Err(SearchError::Invalid),
                }
            }
            max_cost = max_cost.checked_add(max).ok_or(SearchError::Overflow)?;
        }
        let n = manifest.domains.len();
        let mut suffix_count = vec![1u128; n + 1];
        let mut suffix_min = vec![0u128; n + 1];
        for i in (0..n).rev() {
            suffix_count[i] = suffix_count[i + 1]
                .checked_mul(manifest.domains[i].choices.len() as u128)
                .ok_or(SearchError::Overflow)?;
            suffix_min[i] = suffix_min[i + 1]
                .checked_add(
                    manifest.domains[i]
                        .choices
                        .iter()
                        .map(|c| c.cost())
                        .min()
                        .ok_or(SearchError::Invalid)?,
                )
                .ok_or(SearchError::Overflow)?;
        }
        if suffix_count[0] > limits.max_cardinality {
            return Err(SearchError::Limit);
        }
        Ok(Self {
            machine,
            root,
            manifest,
            suffix_count,
            suffix_min,
        })
    }
    pub fn machine(&self) -> &Machine {
        &self.machine
    }
    pub fn root(&self) -> &State {
        &self.root
    }
    pub fn manifest(&self) -> &Manifest {
        &self.manifest
    }
    pub fn cardinality(&self) -> u128 {
        self.suffix_count[0]
    }
    pub fn candidate(&self, choices: &[usize]) -> Result<(u128, u128, Schedule), SearchError> {
        if choices.len() != self.manifest.domains.len() {
            return Err(SearchError::Invalid);
        }
        let mut cost = 0u128;
        let mut rank = 0u128;
        let mut schedule: Schedule = BTreeMap::new();
        for (i, (&j, d)) in choices.iter().zip(&self.manifest.domains).enumerate() {
            let c = *d.choices.get(j).ok_or(SearchError::Invalid)?;
            cost = cost.checked_add(c.cost()).ok_or(SearchError::Overflow)?;
            rank = rank
                .checked_add(
                    (j as u128)
                        .checked_mul(self.suffix_count[i + 1])
                        .ok_or(SearchError::Overflow)?,
                )
                .ok_or(SearchError::Overflow)?;
            if let Choice::Set { value, .. } = c {
                schedule.entry(d.step).or_default().push((d.target, value));
            }
        }
        for e in schedule.values_mut() {
            e.sort_by_key(|e| e.0);
        }
        Ok((cost, rank, schedule))
    }
    pub fn choices_at(&self, rank: u128) -> Result<Vec<usize>, SearchError> {
        if rank >= self.cardinality() {
            return Err(SearchError::Invalid);
        }
        Ok(self
            .manifest
            .domains
            .iter()
            .enumerate()
            .map(|(i, d)| ((rank / self.suffix_count[i + 1]) % (d.choices.len() as u128)) as usize)
            .collect())
    }
    fn goal(&self, s: &State) -> bool {
        self.manifest.goal.allowed.contains(&s.status)
            && eval(&self.machine, s, &self.manifest.goal.predicate)
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Outcome {
    Success,
    GoalFalse,
    Unreachable(u64),
    Unresolved,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Replay {
    pub outcome: Outcome,
    pub end: State,
    pub reached: Vec<u64>,
    pub instructions: u64,
}
#[derive(Clone, Copy, Debug)]
pub struct Budget {
    pub max_candidates: u64,
    pub max_nodes: u64,
    pub max_frontier: usize,
    pub max_ledger: usize,
    pub max_steps_per_candidate: u64,
    pub max_reference_steps: u64,
    pub history: HistoryLimits,
}
impl Default for Budget {
    fn default() -> Self {
        Self {
            max_candidates: 100000,
            max_nodes: 1000000,
            max_frontier: 100000,
            max_ledger: 100000,
            max_steps_per_candidate: 1000000,
            max_reference_steps: 100000000,
            history: HistoryLimits::default(),
        }
    }
}
/// Streaming reference replay uses no optimized cache or graph. Host interruption is unresolved.
pub fn reference_replay(
    p: &Problem,
    choices: &[usize],
    step_budget: u64,
) -> Result<Replay, SearchError> {
    let (_, _, schedule) = p.candidate(choices)?;
    let mut s = p.root.clone();
    let mut pending = schedule.iter().peekable();
    let mut reached = Vec::new();
    let mut instructions = 0;
    while s.status == Status::Running {
        if let Some((&k, e)) = pending.peek().copied() {
            if k == s.step {
                match p.machine.intervene(&s, e) {
                    Ok(n) => {
                        s = n;
                        reached.push(k);
                        pending.next();
                    }
                    Err(_) => {
                        return Ok(Replay {
                            outcome: Outcome::Unresolved,
                            end: s,
                            reached,
                            instructions,
                        })
                    }
                }
            }
        }
        if instructions >= step_budget {
            return Ok(Replay {
                outcome: Outcome::Unresolved,
                end: s,
                reached,
                instructions,
            });
        }
        match p.machine.step(&s) {
            Ok((n, _)) => {
                s = n;
                instructions += 1;
            }
            Err(_) => {
                return Ok(Replay {
                    outcome: Outcome::Unresolved,
                    end: s,
                    reached,
                    instructions,
                })
            }
        }
    }
    let outcome = if let Some((&k, _)) = pending.peek() {
        Outcome::Unreachable(k)
    } else if p.goal(&s) {
        Outcome::Success
    } else {
        Outcome::GoalFalse
    };
    Ok(Replay {
        outcome,
        end: s,
        reached,
        instructions,
    })
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Witness {
    pub choices: Vec<usize>,
    pub cost: u128,
    pub rank: u128,
    pub end: State,
    pub reached: Vec<u64>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Verdict {
    Optimal,
    Infeasible,
    FeasibleNotProven,
    Unknown,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Ledger {
    Leaf {
        rank: u128,
        cost: u128,
        outcome: Outcome,
    },
    Pruned {
        prefix: Vec<usize>,
        first_rank: u128,
        count: u128,
        lower_bound: u128,
    },
}
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct Pending {
    pub lower_bound: u128,
    pub first_rank: u128,
    pub prefix: Vec<usize>,
    pub count: u128,
}
#[derive(Clone, Debug)]
pub struct Report {
    pub verdict: Verdict,
    pub witness: Option<Witness>,
    pub lower_bound: u128,
    pub cardinality: u128,
    pub considered: u64,
    pub expanded: u64,
    pub reference_steps: u64,
    pub pruned: u128,
    pub unresolved: u64,
    pub ledger: Vec<Ledger>,
    pub pending: Vec<Pending>,
    pub unexplored_tail: Option<(u128, u128)>,
    pub reuse: Stats,
    pub elapsed_ns: u128,
}
impl Report {
    fn new(p: &Problem) -> Self {
        Self {
            verdict: Verdict::Unknown,
            witness: None,
            lower_bound: 0,
            cardinality: p.cardinality(),
            considered: 0,
            expanded: 0,
            reference_steps: 0,
            pruned: 0,
            unresolved: 0,
            ledger: Vec::new(),
            pending: Vec::new(),
            unexplored_tail: None,
            reuse: Stats::default(),
            elapsed_ns: 0,
        }
    }
    fn incumbent(&self) -> Option<(u128, u128)> {
        self.witness.as_ref().map(|w| (w.cost, w.rank))
    }
    fn leaf(&mut self, choices: Vec<usize>, cost: u128, rank: u128, replay: Replay) {
        self.considered += 1;
        if replay.outcome == Outcome::Unresolved {
            self.unresolved += 1;
        }
        if replay.outcome == Outcome::Success && self.incumbent().is_none_or(|v| (cost, rank) < v) {
            self.witness = Some(Witness {
                choices,
                cost,
                rank,
                end: replay.end,
                reached: replay.reached,
            });
        }
        self.ledger.push(Ledger::Leaf {
            rank,
            cost,
            outcome: replay.outcome,
        });
    }
    fn finish(&mut self, begin: Instant) {
        let unresolved = self.ledger.iter().filter_map(|l| match l {
            Ledger::Leaf {
                rank,
                cost,
                outcome: Outcome::Unresolved,
            } => Some((*cost, *rank)),
            _ => None,
        });
        let open = self
            .pending
            .iter()
            .map(|p| (p.lower_bound, p.first_rank))
            .chain(unresolved)
            .chain(self.unexplored_tail.map(|(rank, _)| (0, rank)))
            .min();
        let best = self.incumbent();
        self.lower_bound = best.into_iter().chain(open).map(|x| x.0).min().unwrap_or(0);
        self.verdict = match (best, open) {
            (Some(_), None) => Verdict::Optimal,
            (Some(w), Some(o)) if o >= w => Verdict::Optimal,
            (Some(_), _) => Verdict::FeasibleNotProven,
            (None, None) => Verdict::Infeasible,
            _ => Verdict::Unknown,
        };
        self.elapsed_ns = begin.elapsed().as_nanos();
    }
}
/// Independent canonical enumeration, no branch-and-bound or VFR.
pub fn exhaustive(p: &Problem, budget: Budget) -> Result<Report, SearchError> {
    let begin = Instant::now();
    let mut report = Report::new(p);
    let mut rank = 0;
    while rank < p.cardinality()
        && report.considered < budget.max_candidates
        && report.considered < budget.max_nodes
        && report.ledger.len() < budget.max_ledger
        && report.reference_steps < budget.max_reference_steps
    {
        let choices = p.choices_at(rank)?;
        let (cost, _, _) = p.candidate(&choices)?;
        let replay = reference_replay(
            p,
            &choices,
            budget
                .max_steps_per_candidate
                .min(budget.max_reference_steps - report.reference_steps),
        )?;
        report.reference_steps += replay.instructions;
        report.leaf(choices, cost, rank, replay);
        rank += 1;
    }
    if rank < p.cardinality() {
        report.unexplored_tail = Some((rank, p.cardinality() - rank));
    }
    report.finish(begin);
    Ok(report)
}
fn optimized_replay(
    p: &Problem,
    e: &mut Engine,
    root: &super::Root,
    choices: &[usize],
    budget: Budget,
) -> Result<Replay, SearchError> {
    let (_, _, schedule) = p.candidate(choices)?;
    // A caller-specified per-candidate bound smaller than remaining fuel uses the reference oracle.
    // Never reinterpret a host step limit as guest fuel exhaustion.
    if budget.max_steps_per_candidate < root.fuel() {
        return reference_replay(p, choices, budget.max_steps_per_candidate);
    }
    match e.run(root, &schedule, budget.history) {
        Ok(h) => {
            let s = h.end().snapshot();
            let instructions = s.step - p.root.step;
            let outcome = if h.error.is_some() {
                Outcome::Unresolved
            } else if let Some(k) = h.unreachable {
                Outcome::Unreachable(k)
            } else if s.status == Status::Running {
                Outcome::Unresolved
            } else if p.goal(&s) {
                Outcome::Success
            } else {
                Outcome::GoalFalse
            };
            Ok(Replay {
                outcome,
                end: s,
                reached: h.reached,
                instructions,
            })
        }
        Err(_) => Ok(Replay {
            outcome: Outcome::Unresolved,
            end: p.root.clone(),
            reached: vec![],
            instructions: 0,
        }),
    }
}
/// Best-first cost/rank lower bound search. All prunes are explicit and justified by the incumbent.
pub fn solve(p: &Problem, budget: Budget, config: Config) -> Result<Report, SearchError> {
    let begin = Instant::now();
    let mut report = Report::new(p);
    let mut engine = Engine::new(
        Vm::new(p.machine.program().clone(), p.machine.tape().to_vec())
            .map_err(|_| SearchError::Invariant)?,
        config,
    )
    .map_err(|_| SearchError::Invalid)?;
    let root = engine
        .vm()
        .import(&p.root)
        .map_err(|_| SearchError::Invariant)?;
    let mut queue = BinaryHeap::from([Reverse(Pending {
        lower_bound: p.suffix_min[0],
        first_rank: 0,
        prefix: vec![],
        count: p.cardinality(),
    })]);
    while let Some(Reverse(node)) = queue.pop() {
        if report.expanded >= budget.max_nodes || report.ledger.len() >= budget.max_ledger {
            queue.push(Reverse(node));
            break;
        }
        if report
            .incumbent()
            .is_some_and(|best| (node.lower_bound, node.first_rank) >= best)
        {
            report.expanded += 1;
            report.pruned = report
                .pruned
                .checked_add(node.count)
                .ok_or(SearchError::Overflow)?;
            report.ledger.push(Ledger::Pruned {
                prefix: node.prefix,
                first_rank: node.first_rank,
                count: node.count,
                lower_bound: node.lower_bound,
            });
            continue;
        }
        let depth = node.prefix.len();
        if depth == p.manifest.domains.len() {
            if report.considered >= budget.max_candidates
                || report.reference_steps >= budget.max_reference_steps
            {
                queue.push(Reverse(node));
                break;
            }
            let (cost, rank, _) = p.candidate(&node.prefix)?;
            let fallback = budget.max_steps_per_candidate < root.fuel();
            let mut replay = optimized_replay(
                p,
                &mut engine,
                &root,
                &node.prefix,
                Budget {
                    max_steps_per_candidate: if fallback {
                        budget
                            .max_steps_per_candidate
                            .min(budget.max_reference_steps - report.reference_steps)
                    } else {
                        budget.max_steps_per_candidate
                    },
                    ..budget
                },
            )?;
            if fallback {
                report.reference_steps += replay.instructions;
            }
            if replay.outcome == Outcome::Success {
                let checked = reference_replay(
                    p,
                    &node.prefix,
                    budget
                        .max_steps_per_candidate
                        .min(budget.max_reference_steps - report.reference_steps),
                )?;
                report.reference_steps += checked.instructions;
                if checked != replay {
                    replay.outcome = Outcome::Unresolved;
                }
            }
            report.expanded += 1;
            report.leaf(node.prefix, cost, rank, replay);
        } else {
            let d = &p.manifest.domains[depth];
            if queue
                .len()
                .checked_add(d.choices.len())
                .is_none_or(|n| n > budget.max_frontier)
            {
                queue.push(Reverse(node));
                break;
            }
            report.expanded += 1;
            let assigned = node
                .lower_bound
                .checked_sub(p.suffix_min[depth])
                .ok_or(SearchError::Invariant)?;
            for (j, c) in d.choices.iter().enumerate() {
                let mut prefix = node.prefix.clone();
                prefix.push(j);
                let lower_bound = assigned
                    .checked_add(c.cost())
                    .and_then(|v| v.checked_add(p.suffix_min[depth + 1]))
                    .ok_or(SearchError::Overflow)?;
                let first_rank = node
                    .first_rank
                    .checked_add(
                        (j as u128)
                            .checked_mul(p.suffix_count[depth + 1])
                            .ok_or(SearchError::Overflow)?,
                    )
                    .ok_or(SearchError::Overflow)?;
                queue.push(Reverse(Pending {
                    lower_bound,
                    first_rank,
                    prefix,
                    count: p.suffix_count[depth + 1],
                }));
            }
        }
    }
    report.pending = queue.into_iter().map(|r| r.0).collect();
    report.pending.sort();
    report.reuse = engine.stats();
    report.finish(begin);
    Ok(report)
}

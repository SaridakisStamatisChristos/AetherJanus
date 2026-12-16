//! Dynamic provenance, not global causal independence. All imported events are reference-checked.
use super::{reuse, Vm};
use janus_history::{
    persistent::{Branch, PersistentHistory},
    BranchId, History as DeltaHistory, HistoryEvent, Target,
};
use janus_ir::{Instr, Value, VerifiedProgram};
use janus_ref::{Error, Event, Item, Location, Machine, State, Status, Trace};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub max_events: usize,
    pub max_nodes: usize,
    pub max_edges: usize,
    pub max_bytes: usize,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            max_events: 100_000,
            max_nodes: 1_000_000,
            max_edges: 4_000_000,
            max_bytes: 256 * 1024 * 1024,
        }
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Action {
    Guest(Event),
    Edit(Vec<(Location, Value)>),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Entry {
    pub step: u64,
    pub pc: u32,
    pub action: Action,
}
/// Reference-checked history. A detached import root is not a reachability certificate.
pub struct Timeline {
    program: VerifiedProgram,
    tape: Vec<Item>,
    initial: State,
    end: State,
    entries: Vec<Entry>,
    pub reached: Vec<u64>,
    pub unreachable: Option<u64>,
    pub error: Option<Error>,
    bytes: usize,
}
impl Timeline {
    fn new(machine: &Machine, initial: &State, limits: Limits) -> Result<Self, Error> {
        machine.validate(initial)?;
        let bytes = 512
            + 2 * state_bytes(initial)
            + machine.tape().len() * 32
            + machine
                .tape()
                .iter()
                .map(|i| i.value.dynamic_bytes())
                .sum::<usize>()
            + machine.program().canonical_bytes().len() * 4;
        if bytes > limits.max_bytes {
            return Err(Error::Limit);
        }
        Ok(Self {
            program: machine.program().clone(),
            tape: machine.tape().to_vec(),
            initial: initial.clone(),
            end: initial.clone(),
            entries: Vec::new(),
            reached: Vec::new(),
            unreachable: None,
            error: None,
            bytes,
        })
    }
    pub fn initial(&self) -> &State {
        &self.initial
    }
    pub fn end(&self) -> &State {
        &self.end
    }
    pub fn entries(&self) -> &[Entry] {
        &self.entries
    }
    pub fn complete(&self) -> bool {
        self.error.is_none() && self.unreachable.is_none() && self.end.status != Status::Running
    }
    fn push(&mut self, action: Action, next: State, limits: Limits) -> Result<(), Error> {
        let payload = match &action {
            Action::Guest(e) => {
                (e.reads.len() + e.writes.len()) * 32
                    + 128
                    + e.reads
                        .iter()
                        .chain(&e.writes)
                        .map(|(_, v)| v.dynamic_bytes())
                        .sum::<usize>()
                    + e.emitted.as_ref().map_or(0, |i| i.value.dynamic_bytes())
            }
            Action::Edit(e) => {
                e.len() * 32 + 128 + e.iter().map(|(_, v)| v.dynamic_bytes()).sum::<usize>()
            }
        };
        let charge = payload + 2 * state_bytes(&next);
        if self.entries.len() >= limits.max_events
            || charge > limits.max_bytes.saturating_sub(self.bytes)
        {
            return Err(Error::Limit);
        }
        self.bytes += charge;
        self.entries.push(Entry {
            step: self.end.step,
            pc: self.end.pc,
            action,
        });
        self.end = next;
        Ok(())
    }
    /// Independently replay the supplied snapshots and ordered access events.
    pub fn from_trace(machine: &Machine, trace: &Trace, limits: Limits) -> Result<Self, Error> {
        if trace.states.len() != trace.events.len() + 1 {
            return Err(Error::Invariant);
        }
        let mut t = Self::new(
            machine,
            trace.states.first().ok_or(Error::Invariant)?,
            limits,
        )?;
        for (i, e) in trace.events.iter().enumerate() {
            let (n, actual) = machine.step(&t.end)?;
            if actual != *e || n != trace.states[i + 1] {
                return Err(Error::Invariant);
            }
            t.push(Action::Guest(actual), n, limits)?;
        }
        Ok(t)
    }
    fn import_event(
        &mut self,
        machine: &Machine,
        event: &HistoryEvent,
        expected: State,
        limits: Limits,
    ) -> Result<(), Error> {
        match event {
            HistoryEvent::Guest(e) => {
                let (n, actual) = machine.step(&self.end)?;
                if n != expected || actual != *e {
                    return Err(Error::Invariant);
                }
                self.push(Action::Guest(actual), n, limits)?;
            }
            HistoryEvent::Intervention(edits) => {
                let mut e: Vec<_> = edits
                    .iter()
                    .map(|e| {
                        (
                            match e.target {
                                Target::Register(i) => Location::Register(i),
                                Target::Heap(i) => Location::Heap(i),
                            },
                            e.value.clone(),
                        )
                    })
                    .collect();
                e.sort_by_key(|e| e.0);
                let n = machine.intervene(&self.end, &e)?;
                if n != expected {
                    return Err(Error::Invariant);
                }
                let step = self.end.step;
                self.push(Action::Edit(e), n, limits)?;
                self.reached.push(step);
            }
        }
        Ok(())
    }
    /// Independently validate a reversible-delta history branch.
    pub fn from_delta(
        machine: &Machine,
        h: &DeltaHistory,
        b: BranchId,
        limits: Limits,
    ) -> Result<Self, Error> {
        let path = h.ancestry(b).map_err(|_| Error::Invariant)?;
        if path.len().saturating_sub(1) > limits.max_events {
            return Err(Error::Limit);
        }
        let root = *path.first().ok_or(Error::Invariant)?;
        let mut t = Self::new(
            machine,
            &h.seek(b, root).map_err(|_| Error::Invariant)?,
            limits,
        )?;
        for &id in &path[1..] {
            let e = h
                .event(id)
                .map_err(|_| Error::Invariant)?
                .ok_or(Error::Invariant)?;
            t.import_event(
                machine,
                e,
                h.seek(b, id).map_err(|_| Error::Invariant)?,
                limits,
            )?;
        }
        Ok(t)
    }
    /// Independently validate a content-addressed persistent history branch.
    pub fn from_persistent(
        machine: &Machine,
        h: &PersistentHistory,
        b: Branch,
        limits: Limits,
    ) -> Result<Self, Error> {
        let path = h.ancestry(b).map_err(|_| Error::Invariant)?;
        if path.len().saturating_sub(1) > limits.max_events {
            return Err(Error::Limit);
        }
        let root = *path.first().ok_or(Error::Invariant)?;
        let mut t = Self::new(
            machine,
            &h.state(root).map_err(|_| Error::Invariant)?,
            limits,
        )?;
        for &id in &path[1..] {
            let e = h
                .event(id)
                .map_err(|_| Error::Invariant)?
                .ok_or(Error::Invariant)?;
            t.import_event(
                machine,
                e,
                h.state(id).map_err(|_| Error::Invariant)?,
                limits,
            )?;
        }
        Ok(t)
    }
    /// Expand each compact span, then validate every boundary with the reference VM.
    pub fn from_compact(vm: &Vm, history: &reuse::History, limits: Limits) -> Result<Self, Error> {
        let initial = match history.boundaries().first() {
            Some(reuse::Boundary::Guest(s)) => s.entry(),
            Some(reuse::Boundary::Edit { before, .. }) => before,
            None => history.end(),
        };
        vm.owned(initial)?;
        let machine = &vm.context;
        let mut t = Self::new(machine, &initial.snapshot(), limits)?;
        for boundary in history.boundaries() {
            match boundary {
                reuse::Boundary::Guest(span) => {
                    if span.entry().snapshot() != t.end {
                        return Err(Error::Invariant);
                    }
                    for (root, event) in span.expand(vm)? {
                        let (n, e) = machine.step(&t.end)?;
                        if n != root.snapshot() || e != event {
                            return Err(Error::Invariant);
                        }
                        t.push(Action::Guest(e), n, limits)?;
                    }
                    if span.end().snapshot() != t.end {
                        return Err(Error::Invariant);
                    }
                }
                reuse::Boundary::Edit {
                    before,
                    after,
                    edits,
                } => {
                    if before.snapshot() != t.end {
                        return Err(Error::Invariant);
                    }
                    let n = machine.intervene(&t.end, edits)?;
                    if n != after.snapshot() {
                        return Err(Error::Invariant);
                    }
                    let mut edits = edits.clone();
                    edits.sort_by_key(|e| e.0);
                    t.reached.push(t.end.step);
                    t.push(Action::Edit(edits), n, limits)?;
                }
            }
        }
        if t.end != history.end().snapshot() || t.reached != history.reached {
            return Err(Error::Invariant);
        }
        t.error = history.error.clone();
        t.unreachable = history.unreachable;
        Ok(t)
    }
}
fn state_bytes(s: &State) -> usize {
    128 + s.registers.len() * 32 + s.heap.len() * 64 + s.output.len() * 32 + s.dynamic_bytes()
}
fn valid_edits(machine: &Machine, edits: &[(Location, Value)]) -> bool {
    let p = machine.program().program();
    let mut seen = BTreeSet::new();
    !edits.is_empty()
        && edits.len() <= 65536
        && edits.iter().all(|(l, v)| {
            let l = *l;
            v.within_guest_limits()
                && seen.insert(l)
                && match l {
                    Location::Register(i) => p.registers.get(i as usize).copied() == Some(v.ty()),
                    Location::Heap(i) => i < p.heap.capacity && v.ty() == p.heap.ty,
                    Location::Cursor => false,
                }
        })
}
/// Run a declared absolute-boundary intervention schedule. A limit returns a valid prefix.
pub fn replay(
    machine: &Machine,
    initial: &State,
    schedule: &reuse::Schedule,
    limits: Limits,
) -> Result<Timeline, Error> {
    for (&step, edits) in schedule {
        if step < initial.step || !valid_edits(machine, edits) {
            return Err(Error::InvalidInitial);
        }
    }
    let mut t = Timeline::new(machine, initial, limits)?;
    let mut pending = schedule.iter().peekable();
    while t.end.status == Status::Running {
        if t.entries.len() >= limits.max_events {
            t.error = Some(Error::Limit);
            break;
        }
        if let Some((&step, edits)) = pending.peek().copied() {
            if step == t.end.step {
                let n = machine.intervene(&t.end, edits)?;
                let mut e = edits.clone();
                e.sort_by_key(|e| e.0);
                if let Err(err) = t.push(Action::Edit(e), n, limits) {
                    t.error = Some(err);
                    break;
                }
                t.reached.push(step);
                pending.next();
            }
        }
        if t.entries.len() >= limits.max_events {
            t.error = Some(Error::Limit);
            break;
        }
        match machine.step(&t.end) {
            Ok((n, e)) => {
                if let Err(err) = t.push(Action::Guest(e), n, limits) {
                    t.error = Some(err);
                    break;
                }
            }
            Err(e) => {
                t.error = Some(e);
                break;
            }
        }
    }
    if t.end.status != Status::Running {
        t.unreachable = pending.peek().map(|(&k, _)| k);
    }
    Ok(t)
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct NodeId(pub usize);
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum EdgeKind {
    Data,
    Address,
    Control,
    Tape,
    Ordering,
    Terminal,
    Origin,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Kind {
    Initial(Location, Value),
    InitialOutput(u64, Item),
    InitialFuel(u64),
    InitialStatus(Status),
    InitialControl { pc: u32, step: u64 },
    Tape(u64, Option<Item>),
    Event(usize),
    Intervention(usize),
    Version(Location, Value),
    EditVersion(Location, Value),
    Control,
    Output(u64, Item),
    Terminal(Status),
    FinalCell(Location),
    MissingOutput(u64),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Source {
    pub event: usize,
    pub step: u64,
    pub pc: u32,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Node {
    pub kind: Kind,
    pub source: Option<Source>,
    pub dependencies: Vec<(EdgeKind, NodeId)>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Observation {
    Cell(Location),
    Output(u64),
    Status,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Observed {
    Value(Value),
    Output(Option<Item>),
    Status(Status),
}
pub struct Graph {
    nodes: Vec<Node>,
    latest: BTreeMap<Location, NodeId>,
    outputs: Vec<NodeId>,
    terminal: NodeId,
    events: Vec<NodeId>,
    edges: usize,
    limits: Limits,
    initial: State,
    heap_default: Value,
    heap_capacity: u32,
    base_bytes: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Slice {
    pub target: NodeId,
    pub nodes: Vec<NodeId>,
    pub edges: Vec<(NodeId, EdgeKind, NodeId)>,
}
impl Graph {
    fn add(
        &mut self,
        kind: Kind,
        source: Option<Source>,
        mut dependencies: Vec<(EdgeKind, NodeId)>,
    ) -> Result<NodeId, Error> {
        dependencies.sort_unstable();
        dependencies.dedup();
        let payload = match &kind {
            Kind::Initial(_, v) | Kind::Version(_, v) | Kind::EditVersion(_, v) => {
                v.dynamic_bytes()
            }
            Kind::InitialOutput(_, i) | Kind::Output(_, i) | Kind::Tape(_, Some(i)) => {
                i.value.dynamic_bytes()
            }
            _ => 0,
        };
        let edges = self
            .edges
            .checked_add(dependencies.len())
            .ok_or(Error::Limit)?;
        if self.nodes.len() >= self.limits.max_nodes
            || edges > self.limits.max_edges
            || self
                .base_bytes
                .saturating_add(payload)
                .saturating_add(self.nodes.len().saturating_add(1).saturating_mul(256))
                .saturating_add(edges.saturating_mul(32))
                > self.limits.max_bytes
        {
            return Err(Error::Limit);
        }
        let id = NodeId(self.nodes.len());
        if dependencies.iter().any(|&(_, d)| d >= id) {
            return Err(Error::Invariant);
        }
        self.edges = edges;
        self.base_bytes += payload;
        self.nodes.push(Node {
            kind,
            source,
            dependencies,
        });
        Ok(id)
    }
    fn reaching(&mut self, l: Location) -> Result<NodeId, Error> {
        if let Some(&id) = self.latest.get(&l) {
            return Ok(id);
        }
        let v = match l {
            Location::Register(i) => self
                .initial
                .registers
                .get(i as usize)
                .ok_or(Error::Invariant)?
                .clone(),
            Location::Heap(i) if i < self.heap_capacity => self
                .initial
                .heap
                .get(&i)
                .cloned()
                .unwrap_or_else(|| self.heap_default.clone()),
            Location::Heap(_) => return Err(Error::Invariant),
            Location::Cursor => Value::U64(self.initial.cursor),
        };
        let id = self.add(Kind::Initial(l, v), None, vec![])?;
        self.latest.insert(l, id);
        Ok(id)
    }
    pub fn build(t: &Timeline, limits: Limits) -> Result<Self, Error> {
        let p = t.program.program();
        let mut g = Self {
            nodes: Vec::new(),
            latest: BTreeMap::new(),
            outputs: Vec::new(),
            terminal: NodeId(0),
            events: Vec::new(),
            edges: 0,
            limits,
            initial: t.initial.clone(),
            heap_default: p.heap.default.clone(),
            heap_capacity: p.heap.capacity,
            base_bytes: state_bytes(&t.initial),
        };
        if t.entries.len() > limits.max_events {
            return Err(Error::Limit);
        }
        let fuel = g.add(Kind::InitialFuel(t.initial.fuel), None, vec![])?;
        let initial_status = g.add(Kind::InitialStatus(t.initial.status), None, vec![])?;
        let mut control = g.add(
            Kind::InitialControl {
                pc: t.initial.pc,
                step: t.initial.step,
            },
            None,
            vec![(EdgeKind::Control, initial_status)],
        )?;
        for (i, item) in t.initial.output.iter().enumerate() {
            let deps = g
                .outputs
                .last()
                .map(|&id| vec![(EdgeKind::Ordering, id)])
                .unwrap_or_default();
            let id = g.add(Kind::InitialOutput(i as u64, item.clone()), None, deps)?;
            g.outputs.push(id);
        }
        let mut last = initial_status;
        for (i, e) in t.entries.iter().enumerate() {
            let src = Some(Source {
                event: i,
                step: e.step,
                pc: e.pc,
            });
            match &e.action {
                Action::Edit(edits) => {
                    let id = g.add(
                        Kind::Intervention(i),
                        src,
                        vec![(EdgeKind::Control, control)],
                    )?;
                    g.events.push(id);
                    for (l, v) in edits {
                        let l = *l;
                        let w = g.add(
                            Kind::EditVersion(l, v.clone()),
                            src,
                            vec![(EdgeKind::Origin, id)],
                        )?;
                        g.latest.insert(l, w);
                    }
                    last = id;
                }
                Action::Guest(event) => {
                    let ins = p.instructions.get(e.pc as usize).ok_or(Error::Invariant)?;
                    let mut deps = vec![(EdgeKind::Control, control), (EdgeKind::Terminal, fuel)];
                    for (j, &(l, _)) in event.reads.iter().enumerate() {
                        let kind =
                            if j == 0 && matches!(ins, Instr::Load { .. } | Instr::Store { .. }) {
                                EdgeKind::Address
                            } else if l == Location::Cursor {
                                EdgeKind::Tape
                            } else if matches!(ins, Instr::Br { .. } | Instr::Assert { .. }) {
                                EdgeKind::Control
                            } else {
                                EdgeKind::Data
                            };
                        deps.push((kind, g.reaching(l)?));
                    }
                    if matches!(ins, Instr::Read { .. }) {
                        let cursor = event
                            .reads
                            .iter()
                            .find_map(|(l, v)| match (l, v) {
                                (Location::Cursor, Value::U64(c)) => Some(*c),
                                _ => None,
                            })
                            .ok_or(Error::Invariant)?;
                        let origin = g.add(
                            Kind::Tape(cursor, t.tape.get(cursor as usize).cloned()),
                            None,
                            vec![],
                        )?;
                        deps.push((EdgeKind::Tape, origin));
                    }
                    let id = g.add(Kind::Event(i), src, deps)?;
                    g.events.push(id);
                    last = id;
                    for (l, v) in &event.writes {
                        let l = *l;
                        let w =
                            g.add(Kind::Version(l, v.clone()), src, vec![(EdgeKind::Data, id)])?;
                        g.latest.insert(l, w);
                    }
                    if let Some(item) = &event.emitted {
                        let mut deps = vec![(EdgeKind::Data, id)];
                        if let Some(&prior) = g.outputs.last() {
                            deps.push((EdgeKind::Ordering, prior));
                        }
                        let out = g.add(
                            Kind::Output(g.outputs.len() as u64, item.clone()),
                            src,
                            deps,
                        )?;
                        g.outputs.push(out);
                    }
                    // Every potential guest trap is a conservative continuation-control guard.
                    if matches!(
                        ins,
                        Instr::Br { .. }
                            | Instr::Assert { .. }
                            | Instr::Add { .. }
                            | Instr::Sub { .. }
                            | Instr::Mul { .. }
                            | Instr::Div { .. }
                            | Instr::Rem { .. }
                            | Instr::Neg { .. }
                            | Instr::Shl { .. }
                            | Instr::Shr { .. }
                            | Instr::Load { .. }
                            | Instr::Store { .. }
                            | Instr::Read { .. }
                            | Instr::Emit { .. }
                    ) {
                        control = g.add(
                            Kind::Control,
                            src,
                            vec![(EdgeKind::Control, control), (EdgeKind::Control, id)],
                        )?;
                    }
                }
            }
        }
        g.terminal = g.add(
            Kind::Terminal(t.end.status),
            None,
            vec![
                (EdgeKind::Terminal, last),
                (EdgeKind::Control, control),
                (EdgeKind::Terminal, fuel),
            ],
        )?;
        // Untouched final register/heap observations are added lazily by explain.
        Ok(g)
    }
    pub fn nodes(&self) -> &[Node] {
        &self.nodes
    }
    pub fn event_nodes(&self) -> &[NodeId] {
        &self.events
    }
    pub fn explain(&mut self, observation: Observation) -> Result<Slice, Error> {
        // Final-cell observations also depend conservatively on termination of the path.
        let id = match observation {
            Observation::Cell(l) => {
                let v = self.reaching(l)?;
                self.add(
                    Kind::FinalCell(l),
                    None,
                    vec![(EdgeKind::Data, v), (EdgeKind::Terminal, self.terminal)],
                )?
            }
            Observation::Output(i) => match usize::try_from(i)
                .ok()
                .and_then(|i| self.outputs.get(i))
                .copied()
            {
                Some(id) => id,
                None => {
                    let mut deps = vec![(EdgeKind::Terminal, self.terminal)];
                    if let Some(&last) = self.outputs.last() {
                        deps.push((EdgeKind::Ordering, last));
                    }
                    self.add(Kind::MissingOutput(i), None, deps)?
                }
            },
            Observation::Status => self.terminal,
        };
        self.slice(id)
    }
    pub fn slice(&self, id: NodeId) -> Result<Slice, Error> {
        if id.0 >= self.nodes.len() {
            return Err(Error::Invariant);
        }
        let mut seen = BTreeSet::new();
        let mut stack = vec![id];
        let mut edges = Vec::new();
        while let Some(n) = stack.pop() {
            if seen.insert(n) {
                for &(k, d) in &self.nodes[n.0].dependencies {
                    edges.push((n, k, d));
                    stack.push(d);
                }
            }
        }
        edges.sort_unstable();
        Ok(Slice {
            target: id,
            nodes: seen.into_iter().collect(),
            edges,
        })
    }
}
pub fn observe(t: &Timeline, o: Observation) -> Result<Observed, Error> {
    let s = &t.end;
    let p = t.program.program();
    Ok(match o {
        Observation::Status => Observed::Status(s.status),
        Observation::Output(i) => Observed::Output(
            usize::try_from(i)
                .ok()
                .and_then(|i| s.output.get(i))
                .cloned(),
        ),
        Observation::Cell(l) => Observed::Value(match l {
            Location::Register(i) => s.registers.get(i as usize).ok_or(Error::Invariant)?.clone(),
            Location::Heap(i) if i < p.heap.capacity => s
                .heap
                .get(&i)
                .cloned()
                .unwrap_or_else(|| p.heap.default.clone()),
            Location::Heap(_) => return Err(Error::Invariant),
            Location::Cursor => Value::U64(s.cursor),
        }),
    })
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Difference {
    pub location: Location,
    pub left: Value,
    pub right: Value,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Comparison {
    pub same_context: bool,
    pub same_root: bool,
    pub common_prefix: usize,
    pub first_divergence: Option<usize>,
    pub statuses: (Status, Status),
    pub scalar_diff: bool,
    pub cells: Vec<Difference>,
    pub output: Vec<(u64, Option<Item>, Option<Item>)>,
}
/// Exact logical content-prefix comparison, not pointer identity or alignment after divergence.
pub fn compare(a: &Timeline, b: &Timeline) -> Result<Comparison, Error> {
    let same_context = a.program == b.program && a.tape == b.tape;
    let same_root = same_context && a.initial == b.initial;
    if a.program != b.program {
        return Err(Error::Invariant);
    }
    let common_prefix = if same_root {
        a.entries
            .iter()
            .zip(&b.entries)
            .take_while(|(x, y)| x == y)
            .count()
    } else {
        0
    };
    let first_divergence =
        (!same_root || common_prefix < a.entries.len() || common_prefix < b.entries.len())
            .then_some(common_prefix);
    let mut cells = Vec::new();
    let mut locations: BTreeSet<_> = a
        .end
        .heap
        .keys()
        .chain(b.end.heap.keys())
        .map(|&i| Location::Heap(i))
        .collect();
    locations.extend((0..a.end.registers.len()).map(|i| Location::Register(i as u32)));
    locations.insert(Location::Cursor);
    for l in locations {
        let Observed::Value(x) = observe(a, Observation::Cell(l))? else {
            return Err(Error::Invariant);
        };
        let Observed::Value(y) = observe(b, Observation::Cell(l))? else {
            return Err(Error::Invariant);
        };
        if x != y {
            cells.push(Difference {
                location: l,
                left: x,
                right: y,
            });
        }
    }
    let output = (0..a.end.output.len().max(b.end.output.len()))
        .filter_map(|i| {
            let x = a.end.output.get(i).cloned();
            let y = b.end.output.get(i).cloned();
            (x != y).then_some((i as u64, x, y))
        })
        .collect();
    let scalar_diff = (a.end.pc, a.end.step, a.end.fuel, a.end.status)
        != (b.end.pc, b.end.step, b.end.fuel, b.end.status);
    Ok(Comparison {
        same_context,
        same_root,
        common_prefix,
        first_divergence,
        statuses: (a.end.status, b.end.status),
        scalar_diff,
        cells,
        output,
    })
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Finding {
    Changed,
    Unchanged,
    Satisfied,
    NotSatisfied,
    Unknown,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Trial {
    pub finding: Finding,
    pub baseline: Option<Observed>,
    pub alternative: Option<Observed>,
    pub reached: Vec<u64>,
    pub unreachable: Option<u64>,
    pub error: Option<Error>,
    pub baseline_error: Option<Error>,
    pub baseline_unreachable: Option<u64>,
}
struct TrialRun {
    value: Option<Observed>,
    reached: Vec<u64>,
    unreachable: Option<u64>,
    error: Option<Error>,
}
fn run_trial(
    machine: &Machine,
    root: &State,
    schedule: &reuse::Schedule,
    observation: Observation,
    limits: Limits,
) -> Result<TrialRun, Error> {
    match replay(machine, root, schedule, limits) {
        Ok(t) => {
            let value = if t.complete() {
                Some(observe(&t, observation)?)
            } else {
                None
            };
            Ok(TrialRun {
                value,
                reached: t.reached,
                unreachable: t.unreachable,
                error: t.error,
            })
        }
        Err(Error::Limit) => Ok(TrialRun {
            value: None,
            reached: Vec::new(),
            unreachable: None,
            error: Some(Error::Limit),
        }),
        Err(e) => Err(e),
    }
}
/// Necessity is conditional on this explicit alternative, not all possible interventions.
pub fn necessity(
    machine: &Machine,
    root: &State,
    baseline: &reuse::Schedule,
    alternative: &reuse::Schedule,
    observation: Observation,
    limits: Limits,
) -> Result<Trial, Error> {
    let a = run_trial(machine, root, baseline, observation, limits)?;
    let b = run_trial(machine, root, alternative, observation, limits)?;
    let finding = match (&a.value, &b.value) {
        (Some(x), Some(y)) => {
            if x == y {
                Finding::Unchanged
            } else {
                Finding::Changed
            }
        }
        _ => Finding::Unknown,
    };
    Ok(Trial {
        finding,
        baseline: a.value,
        alternative: b.value,
        reached: b.reached,
        unreachable: b.unreachable,
        error: b.error,
        baseline_error: a.error,
        baseline_unreachable: a.unreachable,
    })
}
/// Sufficiency of exactly this named schedule under the fixed model/root/context.
pub fn sufficiency(
    machine: &Machine,
    root: &State,
    edits: &reuse::Schedule,
    observation: Observation,
    goal: Observed,
    limits: Limits,
) -> Result<Trial, Error> {
    let t = run_trial(machine, root, edits, observation, limits)?;
    let finding = match &t.value {
        Some(x) if x == &goal => Finding::Satisfied,
        Some(_) => Finding::NotSatisfied,
        None => Finding::Unknown,
    };
    Ok(Trial {
        finding,
        baseline: None,
        alternative: t.value,
        reached: t.reached,
        unreachable: t.unreachable,
        error: t.error,
        baseline_error: None,
        baseline_unreachable: None,
    })
}

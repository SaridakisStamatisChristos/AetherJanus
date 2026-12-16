#![forbid(unsafe_code)]
//! Immutable ancestry, reversible deltas, and bounded checkpoint replay.
//! Node IDs are local arena handles; portable content addresses belong to campaign D.
pub mod persistent;
use janus_ir::Value;
use janus_ref::{Error as VmError, Event, Item, Location, Machine, State, Status};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct NodeId(usize);
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct BranchId(usize);
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum Target {
    Register(u32),
    Heap(u32),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Edit {
    pub target: Target,
    pub value: Value,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Selector {
    Unique,
    BeforeIntervention,
    AfterIntervention,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Error {
    Vm(VmError),
    InvalidBranch,
    InvalidNode,
    NotAncestor,
    Ambiguous,
    InvalidEdit,
    InvalidSchedule,
    Unreachable(u64),
    Limit,
    Integrity,
}
impl From<VmError> for Error {
    fn from(e: VmError) -> Self {
        Self::Vm(e)
    }
}

fn delta_direction<T>(forward: bool, before: T, after: T) -> (T, T) {
    if forward {
        (before, after)
    } else {
        (after, before)
    }
}

fn delta_replace<T>(slot: &mut T, matched: bool, replacement: T) -> bool {
    if !matched {
        return false;
    }
    *slot = replacement;
    true
}

fn delta_output_undo<T>(output: &mut Vec<T>, prefix: usize, suffix_matches: bool) -> bool {
    if prefix > output.len() || !suffix_matches {
        return false;
    }
    output.truncate(prefix);
    true
}

fn delta_apply_meta<T>(
    pc: &mut u32,
    cursor: &mut u64,
    step: &mut u64,
    fuel: &mut u64,
    status: &mut T,
    next: (u32, u64, u64, u64, T),
) {
    *pc = next.0;
    *cursor = next.1;
    *step = next.2;
    *fuel = next.3;
    *status = next.4;
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Scalars {
    pc: u32,
    cursor: u64,
    step: u64,
    fuel: u64,
    status: Status,
}
impl Scalars {
    fn of(s: &State) -> Self {
        Self {
            pc: s.pc,
            cursor: s.cursor,
            step: s.step,
            fuel: s.fuel,
            status: s.status,
        }
    }
    fn apply(self, s: &mut State) {
        delta_apply_meta(
            &mut s.pc,
            &mut s.cursor,
            &mut s.step,
            &mut s.fuel,
            &mut s.status,
            (self.pc, self.cursor, self.step, self.fuel, self.status),
        );
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
struct Delta {
    regs: Vec<(usize, Value, Value)>,
    heap: Vec<(u32, Option<Value>, Option<Value>)>,
    before: Scalars,
    after: Scalars,
    old_output_len: usize,
    append: Vec<Item>,
    before_hash: [u8; 32],
    after_hash: [u8; 32],
}
impl Delta {
    fn between(a: &State, b: &State) -> Result<Self, Error> {
        if a.context() != b.context()
            || a.registers.len() != b.registers.len()
            || !b.output.starts_with(&a.output)
        {
            return Err(Error::Integrity);
        }
        let regs = a
            .registers
            .iter()
            .zip(&b.registers)
            .enumerate()
            .filter(|(_, (x, y))| x != y)
            .map(|(i, (x, y))| (i, x.clone(), y.clone()))
            .collect();
        let keys: BTreeSet<_> = a.heap.keys().chain(b.heap.keys()).copied().collect();
        let heap = keys
            .into_iter()
            .filter_map(|k| {
                let x = a.heap.get(&k).cloned();
                let y = b.heap.get(&k).cloned();
                (x != y).then_some((k, x, y))
            })
            .collect();
        Ok(Self {
            regs,
            heap,
            before: Scalars::of(a),
            after: Scalars::of(b),
            old_output_len: a.output.len(),
            append: b.output[a.output.len()..].to_vec(),
            before_hash: a.digest(),
            after_hash: b.digest(),
        })
    }
    fn apply(&self, s: &State, forward: bool) -> Result<State, Error> {
        let (src, dst) = delta_direction(forward, self.before_hash, self.after_hash);
        let (_, meta) = delta_direction(forward, self.before, self.after);
        if s.digest() != src {
            return Err(Error::Integrity);
        }
        let mut n = s.clone();
        for (i, a, b) in &self.regs {
            let slot = n.registers.get_mut(*i).ok_or(Error::Integrity)?;
            let (x, y) = delta_direction(forward, a, b);
            let matched = slot == x;
            if !delta_replace(slot, matched, y.clone()) {
                return Err(Error::Integrity);
            }
        }
        for (k, a, b) in &self.heap {
            let (x, y) = delta_direction(forward, a, b);
            if n.heap.get(k) != x.as_ref() {
                return Err(Error::Integrity);
            }
            match y {
                Some(v) => {
                    n.heap.insert(*k, v.clone());
                }
                None => {
                    n.heap.remove(k);
                }
            }
        }
        if forward {
            if n.output.len() != self.old_output_len {
                return Err(Error::Integrity);
            }
            n.output.extend_from_slice(&self.append);
        } else {
            let suffix_matches =
                n.output.get(self.old_output_len..) == Some(self.append.as_slice());
            if !delta_output_undo(&mut n.output, self.old_output_len, suffix_matches) {
                return Err(Error::Integrity);
            }
        }
        meta.apply(&mut n);
        if n.digest() != dst {
            return Err(Error::Integrity);
        }
        Ok(n)
    }
    fn bytes(&self) -> usize {
        256 + self.regs.len() * 80
            + self.heap.len() * 96
            + self.append.len() * 32
            + self
                .regs
                .iter()
                .map(|(_, a, b)| a.dynamic_bytes() + b.dynamic_bytes())
                .sum::<usize>()
            + self
                .heap
                .iter()
                .map(|(_, a, b)| {
                    a.as_ref().map_or(0, Value::dynamic_bytes)
                        + b.as_ref().map_or(0, Value::dynamic_bytes)
                })
                .sum::<usize>()
            + self
                .append
                .iter()
                .map(|i| i.value.dynamic_bytes())
                .sum::<usize>()
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HistoryEvent {
    Guest(Event),
    Intervention(Vec<Edit>),
}
#[derive(Clone)]
struct Node {
    parent: Option<NodeId>,
    step: u64,
    digest: [u8; 32],
    event: Option<HistoryEvent>,
    delta: Option<Delta>,
    checkpoint: Option<State>,
}
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub max_nodes: usize,
    pub max_branches: usize,
    pub logical_bytes: usize,
    pub checkpoint_period: u64,
    pub max_edits: usize,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            max_nodes: 1_000_000,
            max_branches: 10_000,
            logical_bytes: 256 * 1024 * 1024,
            checkpoint_period: 256,
            max_edits: 65_536,
        }
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RunReport {
    pub head: NodeId,
    pub status: Status,
    pub reached: Vec<u64>,
    pub error: Option<Error>,
}
pub type Schedule = BTreeMap<u64, Vec<Edit>>;

pub struct History {
    machine: Machine,
    nodes: Vec<Node>,
    branches: Vec<NodeId>,
    limits: Limits,
    used: usize,
}
impl History {
    pub fn new(
        machine: Machine,
        registers: Option<Vec<Value>>,
        heap: BTreeMap<u32, Value>,
        fuel: u64,
        limits: Limits,
    ) -> Result<Self, Error> {
        if limits.checkpoint_period == 0 || limits.max_nodes == 0 || limits.max_branches == 0 {
            return Err(Error::Limit);
        }
        let s = machine.initial(registers, heap, fuel)?;
        let used = state_bytes(&s) + 256;
        if used > limits.logical_bytes {
            return Err(Error::Limit);
        }
        Ok(Self {
            machine,
            nodes: vec![Node {
                parent: None,
                step: 0,
                digest: s.digest(),
                event: None,
                delta: None,
                checkpoint: Some(s),
            }],
            branches: vec![NodeId(0)],
            limits,
            used,
        })
    }
    pub fn root_branch(&self) -> BranchId {
        BranchId(0)
    }
    pub fn head(&self, b: BranchId) -> Result<NodeId, Error> {
        self.branches.get(b.0).copied().ok_or(Error::InvalidBranch)
    }
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }
    pub fn logical_bytes(&self) -> usize {
        self.used
    }
    fn node(&self, n: NodeId) -> Result<&Node, Error> {
        self.nodes.get(n.0).ok_or(Error::InvalidNode)
    }
    pub fn parent(&self, n: NodeId) -> Result<Option<NodeId>, Error> {
        Ok(self.node(n)?.parent)
    }
    pub fn event(&self, n: NodeId) -> Result<Option<&HistoryEvent>, Error> {
        Ok(self.node(n)?.event.as_ref())
    }
    pub fn ancestry(&self, b: BranchId) -> Result<Vec<NodeId>, Error> {
        let mut n = self.head(b)?;
        let mut path = vec![n];
        while let Some(p) = self.parent(n)? {
            n = p;
            path.push(n);
        }
        path.reverse();
        Ok(path)
    }
    /// Latest actual shared ancestor in this history arena.
    pub fn common_ancestor(&self, a: BranchId, b: BranchId) -> Result<Option<NodeId>, Error> {
        let a = self.ancestry(a)?;
        let b = self.ancestry(b)?;
        Ok(a.into_iter()
            .zip(b)
            .take_while(|(x, y)| x == y)
            .last()
            .map(|(x, _)| x))
    }
    fn contains(&self, b: BranchId, n: NodeId) -> Result<(), Error> {
        self.node(n)?;
        let mut h = self.head(b)?;
        loop {
            if h == n {
                return Ok(());
            }
            match self.parent(h)? {
                Some(p) => h = p,
                None => return Err(Error::NotAncestor),
            }
        }
    }
    pub fn seek(&self, b: BranchId, n: NodeId) -> Result<State, Error> {
        self.contains(b, n)?;
        self.reconstruct(n)
    }
    fn reconstruct(&self, n: NodeId) -> Result<State, Error> {
        let mut h = n;
        let mut path = Vec::new();
        let mut s = loop {
            let node = self.node(h)?;
            if let Some(s) = &node.checkpoint {
                if s.digest() != node.digest {
                    return Err(Error::Integrity);
                }
                break s.clone();
            }
            path.push(h);
            h = node.parent.ok_or(Error::Integrity)?;
        };
        for id in path.into_iter().rev() {
            let node = self.node(id)?;
            s = node
                .delta
                .as_ref()
                .ok_or(Error::Integrity)?
                .apply(&s, true)?;
            if s.digest() != node.digest {
                return Err(Error::Integrity);
            }
        }
        if s.digest() != self.node(n)?.digest {
            return Err(Error::Integrity);
        }
        Ok(s)
    }
    pub fn seek_step(&self, b: BranchId, step: u64, selector: Selector) -> Result<NodeId, Error> {
        let matches: Vec<_> = self
            .ancestry(b)?
            .into_iter()
            .filter(|n| self.nodes[n.0].step == step)
            .collect();
        match (matches.first(), matches.last(), selector) {
            (Some(a), Some(z), Selector::Unique) if a == z => Ok(*a),
            (Some(a), _, Selector::BeforeIntervention) => Ok(*a),
            (_, Some(z), Selector::AfterIntervention) => Ok(*z),
            (None, _, _) => Err(Error::InvalidNode),
            _ => Err(Error::Ambiguous),
        }
    }
    pub fn fork(&mut self, b: BranchId, n: NodeId) -> Result<BranchId, Error> {
        self.contains(b, n)?;
        if self.branches.len() >= self.limits.max_branches {
            return Err(Error::Limit);
        }
        let id = BranchId(self.branches.len());
        self.branches.push(n);
        Ok(id)
    }
    /// Reverse or replay adjacent nodes without altering any history.
    pub fn undo(&self, n: NodeId, state: &State) -> Result<(NodeId, State), Error> {
        let node = self.node(n)?;
        let p = node.parent.ok_or(Error::InvalidNode)?;
        Ok((
            p,
            node.delta
                .as_ref()
                .ok_or(Error::Integrity)?
                .apply(state, false)?,
        ))
    }
    pub fn redo(&self, parent: NodeId, child: NodeId, state: &State) -> Result<State, Error> {
        let node = self.node(child)?;
        if node.parent != Some(parent) {
            return Err(Error::NotAncestor);
        }
        node.delta
            .as_ref()
            .ok_or(Error::Integrity)?
            .apply(state, true)
    }
    fn commit(
        &mut self,
        b: BranchId,
        a: &State,
        n: State,
        event: HistoryEvent,
    ) -> Result<NodeId, Error> {
        let parent = self.head(b)?;
        if self.node(parent)?.digest != a.digest() {
            return Err(Error::Integrity);
        }
        let delta = Delta::between(a, &n)?;
        let checkpoint = matches!(&event, HistoryEvent::Intervention(_))
            || n.step % self.limits.checkpoint_period == 0;
        let event_bytes = match &event {
            HistoryEvent::Guest(e) => {
                128 + (e.reads.len() + e.writes.len()) * 64
                    + e.reads
                        .iter()
                        .chain(&e.writes)
                        .map(|(_, v)| v.dynamic_bytes())
                        .sum::<usize>()
                    + e.emitted.as_ref().map_or(0, |i| i.value.dynamic_bytes())
            }
            HistoryEvent::Intervention(e) => {
                128 + e.len() * 64 + e.iter().map(|e| e.value.dynamic_bytes()).sum::<usize>()
            }
        };
        let cost = 256 + delta.bytes() + event_bytes + if checkpoint { state_bytes(&n) } else { 0 };
        let next_used = self.used.checked_add(cost).ok_or(Error::Limit)?;
        if next_used > self.limits.logical_bytes || self.nodes.len() >= self.limits.max_nodes {
            return Err(Error::Limit);
        }
        let id = NodeId(self.nodes.len());
        let digest = n.digest();
        let step = n.step;
        self.nodes.push(Node {
            parent: Some(parent),
            step,
            digest,
            event: Some(event),
            delta: Some(delta),
            checkpoint: checkpoint.then_some(n),
        });
        self.branches[b.0] = id;
        self.used = next_used;
        Ok(id)
    }
    pub fn step(&mut self, b: BranchId) -> Result<NodeId, Error> {
        let a = self.reconstruct(self.head(b)?)?;
        let (n, e) = self.machine.step(&a)?;
        self.commit(b, &a, n, HistoryEvent::Guest(e))
    }
    fn validate_edits(&self, edits: &[Edit]) -> Result<(), Error> {
        if edits.is_empty() || edits.len() > self.limits.max_edits {
            return Err(Error::InvalidEdit);
        }
        let p = self.machine.program().program();
        let mut seen = BTreeSet::new();
        for e in edits {
            if !seen.insert(e.target) {
                return Err(Error::InvalidEdit);
            }
            let valid = match e.target {
                Target::Register(i) => p.registers.get(i as usize).copied() == Some(e.value.ty()),
                Target::Heap(i) => i < p.heap.capacity && p.heap.ty == e.value.ty(),
            };
            if !valid || !e.value.within_guest_limits() {
                return Err(Error::InvalidEdit);
            }
        }
        Ok(())
    }
    pub fn intervene(&mut self, b: BranchId, edits: &[Edit]) -> Result<NodeId, Error> {
        self.validate_edits(edits)?;
        let a = self.reconstruct(self.head(b)?)?;
        if a.status != Status::Running {
            return Err(Error::Vm(VmError::Terminal));
        }
        let mut canonical = edits.to_vec();
        canonical.sort_by_key(|e| e.target);
        let assignments: Vec<_> = canonical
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
        let n = self.machine.intervene(&a, &assignments)?;
        self.commit(b, &a, n, HistoryEvent::Intervention(canonical))
    }
    /// Validate schedule before any write, then preserve every committed boundary on interruption.
    pub fn run(&mut self, b: BranchId, schedule: &Schedule) -> Result<RunReport, Error> {
        let mut head = self.head(b)?;
        let mut s = self.reconstruct(head)?;
        for (&step, edits) in schedule {
            if step < s.step {
                return Err(Error::InvalidSchedule);
            }
            self.validate_edits(edits)?;
        }
        let mut pending = schedule.iter().peekable();
        let mut reached = Vec::new();
        let error = loop {
            if s.status != Status::Running {
                break pending.peek().map(|(k, _)| Error::Unreachable(**k));
            }
            if let Some((&k, edits)) = pending.peek().copied() {
                if k == s.step {
                    match self.intervene(b, edits) {
                        Ok(id) => {
                            head = id;
                            reached.push(k);
                            pending.next();
                            s = self.reconstruct(head)?;
                        }
                        Err(e) => break Some(e),
                    }
                }
            }
            match self.machine.step(&s) {
                Ok((n, e)) => match self.commit(b, &s, n.clone(), HistoryEvent::Guest(e)) {
                    Ok(id) => {
                        head = id;
                        s = n;
                    }
                    Err(e) => break Some(e),
                },
                Err(e) => break Some(e.into()),
            }
        };
        Ok(RunReport {
            head,
            status: s.status,
            reached,
            error,
        })
    }
}
fn state_bytes(s: &State) -> usize {
    256 + s.registers.len() * 32 + s.heap.len() * 64 + s.output.len() * 32 + s.dynamic_bytes()
}

#[cfg(test)]
mod omega_delta_tests {
    use super::*;

    #[test]
    fn delta_local_forward_reverse_and_rejection() {
        let (before, after) = delta_direction(true, 12, 31);
        let mut slot = before;
        assert!(delta_replace(&mut slot, true, after));
        assert_eq!(slot, 31);
        let (_, replacement) = delta_direction(false, 12, 31);
        assert!(delta_replace(&mut slot, true, replacement));
        assert_eq!(slot, 12);
        assert!(!delta_replace(&mut slot, false, 99));
        assert_eq!(slot, 12);

        let mut output = vec![1, 2, 3];
        assert!(!delta_output_undo(&mut output, 1, false));
        assert!(!delta_output_undo(&mut output, 4, true));
        assert_eq!(output, vec![1, 2, 3]);
        assert!(delta_output_undo(&mut output, 1, true));
        assert_eq!(output, vec![1]);
    }
}

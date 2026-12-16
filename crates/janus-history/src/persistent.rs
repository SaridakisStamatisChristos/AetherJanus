//! Campaign D alternate backend; C delta history remains a baseline.
pub mod archive;
use super::{Edit, Error, HistoryEvent, Limits, Schedule, Selector, Target};
use janus_ir::{sha256, Value};
use janus_ref::{Error as VmError, Event, Fault, Location, Machine, State, Status};
use janus_store::{Accounting, PatchMeta, PersistentState};
use std::{
    collections::{BTreeMap, BTreeSet},
    mem::size_of,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct ObjectId(pub [u8; 32]);
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct Branch(u64);
struct Object {
    parent: Option<ObjectId>,
    event: Option<HistoryEvent>,
    state: PersistentState,
    digest: [u8; 32],
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Report {
    pub head: ObjectId,
    pub status: Status,
    pub reached: Vec<u64>,
    pub error: Option<Error>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StorageStats {
    pub objects: usize,
    pub unique_trie_nodes: usize,
    pub retained_bytes: usize,
    pub charged_bytes: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GcReport {
    pub removed: usize,
    pub before: StorageStats,
    pub after: StorageStats,
}
pub struct PersistentHistory {
    machine: Machine,
    objects: BTreeMap<ObjectId, Object>,
    branches: BTreeMap<Branch, ObjectId>,
    pins: BTreeSet<ObjectId>,
    next_branch: u64,
    limits: Limits,
    charged: usize,
    hash: fn(&[u8]) -> [u8; 32],
    scan_baseline: bool,
}
fn persistent_publish<K: Ord + Copy, B: Ord + Copy, V>(
    objects: &mut BTreeMap<K, V>,
    branches: &mut BTreeMap<B, K>,
    charged: &mut usize,
    branch: B,
    entry: (K, V, usize),
) -> bool {
    let (id, object, next_charged) = entry;
    if objects.contains_key(&id) || !branches.contains_key(&branch) {
        return false;
    }
    objects.insert(id, object);
    branches.insert(branch, id);
    *charged = next_charged;
    true
}

fn status_bytes(s: Status, b: &mut Vec<u8>) {
    match s {
        Status::Running => b.push(0),
        Status::Halted => b.push(1),
        Status::AssertFailed => b.push(2),
        Status::FuelExhausted => b.push(3),
        Status::Fault(f) => {
            b.push(4);
            b.push(match f {
                Fault::Overflow => 0,
                Fault::DivideByZero => 1,
                Fault::InvalidShift => 2,
                Fault::Address => 3,
                Fault::TapeExhausted => 4,
                Fault::TapeMismatch => 5,
            });
        }
    }
}
fn location(l: Location, b: &mut Vec<u8>) {
    match l {
        Location::Register(i) => {
            b.push(0);
            b.extend(i.to_be_bytes());
        }
        Location::Heap(i) => {
            b.push(1);
            b.extend(i.to_be_bytes());
        }
        Location::Cursor => b.push(2),
    }
}
fn target(t: Target, b: &mut Vec<u8>) {
    match t {
        Target::Register(i) => location(Location::Register(i), b),
        Target::Heap(i) => location(Location::Heap(i), b),
    }
}
fn encode_event(e: &Option<HistoryEvent>, b: &mut Vec<u8>) {
    match e {
        None => b.push(0),
        Some(HistoryEvent::Guest(Event {
            pc,
            reads,
            writes,
            emitted,
            status,
        })) => {
            b.push(1);
            b.extend(pc.to_be_bytes());
            for list in [reads, writes] {
                b.extend((list.len() as u64).to_be_bytes());
                for (l, v) in list {
                    location(*l, b);
                    v.encode(b);
                }
            }
            match emitted {
                None => b.push(0),
                Some(i) => {
                    b.push(1);
                    b.extend(i.channel.to_be_bytes());
                    i.value.encode(b);
                }
            }
            status_bytes(*status, b);
        }
        Some(HistoryEvent::Intervention(edits)) => {
            b.push(2);
            b.extend((edits.len() as u64).to_be_bytes());
            for e in edits {
                target(e.target, b);
                e.value.encode(b);
            }
        }
    }
}
fn object_id(
    hash: fn(&[u8]) -> [u8; 32],
    parent: Option<ObjectId>,
    digest: [u8; 32],
    event: &Option<HistoryEvent>,
) -> ObjectId {
    let mut b = b"janus:history:v1\0".to_vec();
    match parent {
        None => b.push(0),
        Some(p) => {
            b.push(1);
            b.extend(p.0);
        }
    }
    b.extend(digest);
    encode_event(event, &mut b);
    ObjectId(hash(&b))
}
fn overhead(e: &Option<HistoryEvent>) -> usize {
    // PersistentState inline bytes are separately counted by Accounting.
    size_of::<Object>() - size_of::<PersistentState>()
        + size_of::<ObjectId>()
        + 64
        + match e {
            None => 0,
            Some(HistoryEvent::Guest(e)) => {
                (e.reads.capacity() + e.writes.capacity()) * size_of::<(Location, Value)>()
                    + e.reads
                        .iter()
                        .chain(&e.writes)
                        .map(|(_, v)| v.dynamic_bytes())
                        .sum::<usize>()
                    + e.emitted.as_ref().map_or(0, |i| i.value.dynamic_bytes())
            }
            Some(HistoryEvent::Intervention(e)) => {
                e.capacity() * size_of::<Edit>()
                    + e.iter().map(|e| e.value.dynamic_bytes()).sum::<usize>()
            }
        }
}
impl PersistentHistory {
    pub fn new(
        machine: Machine,
        registers: Option<Vec<Value>>,
        heap: BTreeMap<u32, Value>,
        fuel: u64,
        limits: Limits,
    ) -> Result<Self, Error> {
        Self::with_hash(machine, registers, heap, fuel, limits, sha256)
    }
    /// Historical full-snapshot derivation baseline for paired performance tests.
    pub fn new_scan_baseline(
        machine: Machine,
        registers: Option<Vec<Value>>,
        heap: BTreeMap<u32, Value>,
        fuel: u64,
        limits: Limits,
    ) -> Result<Self, Error> {
        let mut h = Self::new(machine, registers, heap, fuel, limits)?;
        h.scan_baseline = true;
        Ok(h)
    }
    fn with_hash(
        machine: Machine,
        registers: Option<Vec<Value>>,
        heap: BTreeMap<u32, Value>,
        fuel: u64,
        limits: Limits,
        hash: fn(&[u8]) -> [u8; 32],
    ) -> Result<Self, Error> {
        if limits.max_nodes == 0 || limits.max_branches == 0 || limits.checkpoint_period == 0 {
            return Err(Error::Limit);
        }
        let s = machine.initial(registers, heap, fuel)?;
        let digest = s.digest();
        let state = PersistentState::from_state(&s).map_err(|_| Error::Integrity)?;
        let mut accounting = Accounting::default();
        state.account(&mut accounting);
        let charged = accounting.bytes + overhead(&None);
        if charged > limits.logical_bytes {
            return Err(Error::Limit);
        }
        let id = object_id(hash, None, digest, &None);
        Ok(Self {
            machine,
            objects: BTreeMap::from([(
                id,
                Object {
                    parent: None,
                    event: None,
                    state,
                    digest,
                },
            )]),
            branches: BTreeMap::from([(Branch(0), id)]),
            pins: BTreeSet::new(),
            next_branch: 1,
            limits,
            charged,
            hash,
            scan_baseline: false,
        })
    }
    pub fn root_branch(&self) -> Branch {
        Branch(0)
    }
    pub fn head(&self, b: Branch) -> Result<ObjectId, Error> {
        self.branches.get(&b).copied().ok_or(Error::InvalidBranch)
    }
    fn object(&self, id: ObjectId) -> Result<&Object, Error> {
        self.objects.get(&id).ok_or(Error::InvalidNode)
    }
    pub fn parent(&self, id: ObjectId) -> Result<Option<ObjectId>, Error> {
        Ok(self.object(id)?.parent)
    }
    pub fn event(&self, id: ObjectId) -> Result<Option<&HistoryEvent>, Error> {
        Ok(self.object(id)?.event.as_ref())
    }
    pub fn state(&self, id: ObjectId) -> Result<State, Error> {
        let o = self.object(id)?;
        let s = o.state.materialize();
        if s.digest() != o.digest {
            return Err(Error::Integrity);
        }
        Ok(s)
    }
    pub fn ancestry(&self, b: Branch) -> Result<Vec<ObjectId>, Error> {
        let mut p = Some(self.head(b)?);
        let mut out = Vec::new();
        while let Some(id) = p {
            out.push(id);
            p = self.parent(id)?;
        }
        out.reverse();
        Ok(out)
    }
    /// Latest actual shared ancestor in this history arena.
    pub fn common_ancestor(&self, a: Branch, b: Branch) -> Result<Option<ObjectId>, Error> {
        let a = self.ancestry(a)?;
        let b = self.ancestry(b)?;
        let length = super::history_common_prefix(&a, &b);
        Ok(length.checked_sub(1).map(|i| a[i]))
    }
    pub fn seek(&self, b: Branch, id: ObjectId) -> Result<State, Error> {
        if !self.ancestry(b)?.contains(&id) {
            return Err(Error::NotAncestor);
        }
        self.state(id)
    }
    pub fn seek_step(&self, b: Branch, step: u64, selector: Selector) -> Result<ObjectId, Error> {
        let a: Vec<_> = self
            .ancestry(b)?
            .into_iter()
            .filter(|id| self.objects[id].state.step() == step)
            .collect();
        match (a.first(), a.last(), selector) {
            (Some(x), Some(y), Selector::Unique) if x == y => Ok(*x),
            (Some(x), _, Selector::BeforeIntervention) => Ok(*x),
            (_, Some(y), Selector::AfterIntervention) => Ok(*y),
            (None, _, _) => Err(Error::InvalidNode),
            _ => Err(Error::Ambiguous),
        }
    }
    pub fn fork(&mut self, b: Branch, id: ObjectId) -> Result<Branch, Error> {
        if !self.ancestry(b)?.contains(&id) {
            return Err(Error::NotAncestor);
        }
        self.attach(id)
    }
    pub fn fork_pinned(&mut self, id: ObjectId) -> Result<Branch, Error> {
        if !self.pins.contains(&id) {
            return Err(Error::InvalidNode);
        }
        self.attach(id)
    }
    fn attach(&mut self, id: ObjectId) -> Result<Branch, Error> {
        if self.branches.len() >= self.limits.max_branches {
            return Err(Error::Limit);
        }
        let b = Branch(self.next_branch);
        self.next_branch = self.next_branch.checked_add(1).ok_or(Error::Limit)?;
        self.branches.insert(b, id);
        Ok(b)
    }
    pub fn drop_branch(&mut self, b: Branch) -> Result<(), Error> {
        self.branches
            .remove(&b)
            .map(|_| ())
            .ok_or(Error::InvalidBranch)
    }
    pub fn pin(&mut self, id: ObjectId) -> Result<(), Error> {
        self.object(id)?;
        if self.pins.len() >= self.limits.max_nodes && !self.pins.contains(&id) {
            return Err(Error::Limit);
        }
        self.pins.insert(id);
        Ok(())
    }
    pub fn unpin(&mut self, id: ObjectId) -> bool {
        self.pins.remove(&id)
    }
    pub fn stats(&self) -> StorageStats {
        let mut a = Accounting::default();
        let mut overhead_bytes = 0;
        for o in self.objects.values() {
            o.state.account(&mut a);
            overhead_bytes += overhead(&o.event);
        }
        StorageStats {
            objects: self.objects.len(),
            unique_trie_nodes: a.unique_nodes,
            retained_bytes: a.bytes + overhead_bytes,
            charged_bytes: self.charged,
        }
    }
    pub fn gc(&mut self) -> Result<GcReport, Error> {
        let before = self.stats();
        let mut live = BTreeSet::new();
        for &root in self.branches.values().chain(self.pins.iter()) {
            let mut at = Some(root);
            while let Some(id) = at {
                if !live.insert(id) {
                    break;
                }
                at = self.parent(id)?;
            }
        }
        self.objects.retain(|k, _| live.contains(k));
        self.charged = self.stats().retained_bytes;
        let after = self.stats();
        Ok(GcReport {
            removed: before.objects - after.objects,
            before,
            after,
        })
    }
    fn commit(&mut self, b: Branch, next: State, event: HistoryEvent) -> Result<ObjectId, Error> {
        let parent = self.head(b)?;
        let digest = next.digest();
        let event = Some(event);
        let id = object_id(self.hash, Some(parent), digest, &event);
        if let Some(old) = self.objects.get(&id) {
            // Exact equality, not hash equality alone, authorizes deduplication.
            if old.parent != Some(parent)
                || old.event != event
                || old.digest != digest
                || old.state.materialize() != next
            {
                return Err(Error::Integrity);
            }
            self.branches.insert(b, id);
            return Ok(id);
        }
        if self.objects.len() >= self.limits.max_nodes {
            return Err(Error::Limit);
        }
        let previous = &self.object(parent)?.state;
        let (state, cost) = if self.scan_baseline {
            previous.derive(&next).map_err(|_| Error::Integrity)?
        } else {
            // The caller supplies reference-checked effects. Still compare the complete
            // reconstructed snapshot, including untouched cells and all metadata, before
            // admitting a new object; this preserves the original exact collision contract.
            let (writes, emitted): (Vec<_>, Vec<_>) = match &event {
                Some(HistoryEvent::Guest(e)) => {
                    (e.writes.clone(), e.emitted.iter().cloned().collect())
                }
                Some(HistoryEvent::Intervention(edits)) => (
                    edits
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
                        .collect(),
                    Vec::new(),
                ),
                None => return Err(Error::Integrity),
            };
            let heap = &self.machine.program().program().heap;
            let (state, cost) = previous
                .patch(
                    &writes,
                    &emitted,
                    heap.default.clone(),
                    heap.capacity,
                    PatchMeta {
                        pc: next.pc,
                        step: next.step,
                        fuel: next.fuel,
                        status: next.status,
                    },
                )
                .map_err(|_| Error::Integrity)?;
            if state.materialize() != next {
                return Err(Error::Integrity);
            }
            (state, cost)
        };
        let charged = self
            .charged
            .checked_add(cost)
            .and_then(|n| n.checked_add(overhead(&event)))
            .ok_or(Error::Limit)?;
        if charged > self.limits.logical_bytes {
            return Err(Error::Limit);
        }
        let object = Object {
            parent: Some(parent),
            event,
            state,
            digest,
        };
        if !persistent_publish(
            &mut self.objects,
            &mut self.branches,
            &mut self.charged,
            b,
            (id, object, charged),
        ) {
            return Err(Error::Integrity);
        }
        Ok(id)
    }
    pub fn step(&mut self, b: Branch) -> Result<ObjectId, Error> {
        let s = self.state(self.head(b)?)?;
        let (n, e) = self.machine.step(&s)?;
        self.commit(b, n, HistoryEvent::Guest(e))
    }
    fn validate_edits(&self, edits: &[Edit]) -> Result<(), Error> {
        if edits.is_empty() || edits.len() > self.limits.max_edits {
            return Err(Error::InvalidEdit);
        }
        let p = self.machine.program().program();
        let mut seen = BTreeSet::new();
        for e in edits {
            let valid = match e.target {
                Target::Register(i) => p.registers.get(i as usize).copied() == Some(e.value.ty()),
                Target::Heap(i) => i < p.heap.capacity && p.heap.ty == e.value.ty(),
            };
            if !valid || !seen.insert(e.target) {
                return Err(Error::InvalidEdit);
            }
        }
        Ok(())
    }
    pub fn intervene(&mut self, b: Branch, edits: &[Edit]) -> Result<ObjectId, Error> {
        self.validate_edits(edits)?;
        let s = self.state(self.head(b)?)?;
        if s.status != Status::Running {
            return Err(Error::Vm(VmError::Terminal));
        }
        let mut edits = edits.to_vec();
        edits.sort_by_key(|e| e.target);
        let assignments: Vec<_> = edits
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
        let n = self.machine.intervene(&s, &assignments)?;
        self.commit(b, n, HistoryEvent::Intervention(edits))
    }
    pub fn run(&mut self, b: Branch, schedule: &Schedule) -> Result<Report, Error> {
        let mut head = self.head(b)?;
        let mut s = self.state(head)?;
        for (&k, e) in schedule {
            if k < s.step {
                return Err(Error::InvalidSchedule);
            }
            self.validate_edits(e)?;
        }
        let mut pending = schedule.iter().peekable();
        let mut reached = Vec::new();
        let error = loop {
            if s.status != Status::Running {
                break pending.peek().map(|(k, _)| Error::Unreachable(**k));
            }
            if let Some((&k, e)) = pending.peek().copied() {
                if k == s.step {
                    match self.intervene(b, e) {
                        Ok(id) => {
                            head = id;
                            reached.push(k);
                            pending.next();
                            s = self.state(id)?;
                        }
                        Err(e) => break Some(e),
                    }
                }
            }
            match self.machine.step(&s) {
                Ok((n, e)) => match self.commit(b, n.clone(), HistoryEvent::Guest(e)) {
                    Ok(id) => {
                        head = id;
                        s = n;
                    }
                    Err(e) => break Some(e),
                },
                Err(e) => break Some(e.into()),
            }
        };
        Ok(Report {
            head,
            status: s.status,
            reached,
            error,
        })
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use janus_ir::assembly;
    #[test]
    fn collision_never_aliases() {
        let m = Machine::new(assembly::compile(".heap i64 0 0\nhalt").unwrap(), vec![]).unwrap();
        let mut h =
            PersistentHistory::with_hash(m, None, BTreeMap::new(), 2, Limits::default(), |_| {
                [0; 32]
            })
            .unwrap();
        let b = h.root_branch();
        let root = h.head(b).unwrap();
        assert_eq!(h.step(b), Err(Error::Integrity));
        assert_eq!(h.head(b), Ok(root));
        assert_eq!(h.stats().objects, 1);
    }
}

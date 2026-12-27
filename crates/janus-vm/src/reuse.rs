//! Trusted in-memory reuse. Hashes filter candidates; exact comparisons authorize hits.
use super::{Error, Event, Location, Root, Segment, State, Status, Value, Vm, MAX_SEGMENT};
use janus_ir::sha256;
use janus_store::Accounting;
use std::{
    collections::{BTreeMap, VecDeque},
    mem::size_of,
    sync::Arc,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Policy {
    Off,
    Exact,
    Footprint,
    Adaptive,
    /// Keep segment length stable while sampling insertions after sustained misses.
    AdaptiveStable,
}
#[derive(Clone, Copy, Debug)]
pub struct Config {
    pub policy: Policy,
    pub segment_cap: usize,
    pub max_records: usize,
    pub max_bytes: usize,
    pub max_shapes_per_pc: usize,
    pub max_bucket: usize,
    pub max_sites: usize,
}
impl Default for Config {
    fn default() -> Self {
        Self {
            policy: Policy::Footprint,
            segment_cap: 64,
            max_records: 4096,
            max_bytes: 64 * 1024 * 1024,
            max_shapes_per_pc: 16,
            max_bucket: 16,
            max_sites: 4096,
        }
    }
}
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Stats {
    pub interpreted: u64,
    pub evaluation_attempts: u64,
    pub reused: u64,
    pub hits: u64,
    pub misses: u64,
    pub candidates: u64,
    pub shape_probes: u64,
    pub exact_checks: u64,
    pub evictions: u64,
    pub rejected_insertions: u64,
    pub records: usize,
    pub bytes: usize,
}
#[derive(Clone, Copy, Debug, Default)]
pub struct Site {
    pub hits: u64,
    pub misses: u64,
    pub interpreted: u64,
    pub skipped: u64,
    pub recorded_bytes: u64,
    pub cap: usize,
    pub miss_streak: u64,
}
type Digest = [u8; 32];
type Shape = Vec<Location>;
type Buckets = BTreeMap<Digest, Vec<u64>>;
type ShapeIndex = BTreeMap<u32, BTreeMap<Shape, Buckets>>;
enum Key {
    Exact(Digest, State),
    Footprint(Shape, Digest),
}
struct Record {
    segment: Arc<Segment>,
    key: Key,
    bytes: usize,
}
pub struct Engine {
    vm: Vm,
    cfg: Config,
    records: BTreeMap<u64, Record>,
    exact: Buckets,
    shapes: ShapeIndex,
    fifo: VecDeque<u64>,
    next_id: u64,
    sites: BTreeMap<u32, Site>,
    stats: Stats,
    fingerprint: fn(&[u8]) -> Digest,
    block_distances: Option<Vec<usize>>,
}
/// Logical retained-byte charge (includes indexes, owned keys and event payload estimates).
/// It is not a hard RSS bound or an allocator measurement.
fn segment_bytes(s: &Segment) -> usize {
    512 + s.templates.capacity() * size_of::<super::Template>()
        + s.templates
            .iter()
            .map(|t| {
                (t.event.reads.capacity() + t.event.writes.capacity())
                    * size_of::<(Location, Value)>()
                    + t.event
                        .reads
                        .iter()
                        .chain(&t.event.writes)
                        .map(|(_, v)| v.dynamic_bytes())
                        .sum::<usize>()
                    + t.event
                        .emitted
                        .as_ref()
                        .map_or(0, |i| i.value.dynamic_bytes())
            })
            .sum::<usize>()
        + (s.footprint.len() + s.writes.len()) * 96
        + s.output.capacity() * size_of::<janus_ref::Item>()
        + s.footprint
            .values()
            .chain(s.writes.values())
            .map(Value::dynamic_bytes)
            .sum::<usize>()
        + s.output
            .iter()
            .map(|i| i.value.dynamic_bytes())
            .sum::<usize>()
}
fn values_hash(hash: fn(&[u8]) -> Digest, values: impl IntoIterator<Item = Value>) -> Digest {
    let mut b = b"janus:footprint:v1\0".to_vec();
    for v in values {
        v.encode(&mut b);
    }
    hash(&b)
}
fn snapshot_bytes(s: &State) -> usize {
    size_of::<State>()
        + s.registers.capacity() * size_of::<Value>()
        + s.heap.len() * 96
        + s.output.capacity() * size_of::<janus_ref::Item>()
        + s.dynamic_bytes()
}
fn remove_id(b: &mut Buckets, h: Digest, id: u64) {
    if let Some(ids) = b.get_mut(&h) {
        ids.retain(|&x| x != id);
        if ids.is_empty() {
            b.remove(&h);
        }
    }
}
/// A compact immutable history span. Owns the template independently of cache eviction.
#[derive(Clone)]
pub struct Span {
    entry: Root,
    end: Root,
    segment: Arc<Segment>,
    reused: bool,
}
impl Span {
    pub fn entry(&self) -> &Root {
        &self.entry
    }
    pub fn end(&self) -> &Root {
        &self.end
    }
    pub fn len(&self) -> usize {
        self.segment.len()
    }
    pub fn is_empty(&self) -> bool {
        self.segment.is_empty()
    }
    pub fn reused(&self) -> bool {
        self.reused
    }
    pub fn expand(&self, vm: &Vm) -> Result<Vec<(Root, Event)>, Error> {
        vm.expand(&self.entry, &self.segment, self.len())
    }
    pub fn at(&self, vm: &Vm, offset: usize) -> Result<Root, Error> {
        vm.owned(&self.entry)?;
        if offset > self.len() {
            return Err(Error::Invariant);
        }
        if offset == self.len() {
            return Ok(self.end.clone());
        }
        let mut r = self.entry.clone();
        for t in self.segment.templates.iter().take(offset) {
            r = vm.advance_root(&r, t)?;
        }
        Ok(r)
    }
}
pub type Schedule = BTreeMap<u64, Vec<(Location, Value)>>;
#[derive(Clone)]
pub enum Boundary {
    Guest(Span),
    Edit {
        before: Root,
        after: Root,
        edits: Vec<(Location, Value)>,
    },
}
#[derive(Clone, Copy, Debug)]
pub struct HistoryLimits {
    pub max_boundaries: usize,
    pub logical_bytes: usize,
}
impl Default for HistoryLimits {
    fn default() -> Self {
        Self {
            max_boundaries: 100_000,
            logical_bytes: 256 * 1024 * 1024,
        }
    }
}
pub struct History {
    initial: Root,
    end: Root,
    boundaries: Vec<Boundary>,
    pub reached: Vec<u64>,
    pub error: Option<Error>,
    pub unreachable: Option<u64>,
    pub logical_bytes: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Side {
    Before,
    After,
    Unique,
}
impl History {
    pub fn end(&self) -> &Root {
        &self.end
    }
    pub fn boundaries(&self) -> &[Boundary] {
        &self.boundaries
    }
    /// Seek a logical step. An intervention at that step requires an explicit side.
    pub fn seek(&self, vm: &Vm, step: u64, side: Side) -> Result<Root, Error> {
        vm.owned(&self.initial)?;
        if step < self.initial.step() || step > self.end.step() {
            return Err(Error::Invariant);
        }
        for b in &self.boundaries {
            if let Boundary::Edit { before, after, .. } = b {
                if before.step() == step {
                    return match side {
                        Side::Before => Ok(before.clone()),
                        Side::After => Ok(after.clone()),
                        Side::Unique => Err(Error::Invariant),
                    };
                }
            }
        }
        if self.initial.step() == step {
            return Ok(self.initial.clone());
        }
        for b in &self.boundaries {
            if let Boundary::Guest(s) = b {
                if step >= s.entry.step() && step <= s.end.step() {
                    return s.at(vm, (step - s.entry.step()) as usize);
                }
            }
        }
        Err(Error::Invariant)
    }
}
impl Engine {
    pub fn new(vm: Vm, cfg: Config) -> Result<Self, Error> {
        Self::with_hash(vm, cfg, sha256)
    }
    /// Controlled B3 comparator: the same footprint cache, confined to static basic blocks.
    /// No instruction semantics or history representation changes.
    pub fn new_block_memo(vm: Vm, mut cfg: Config) -> Result<Self, Error> {
        cfg.policy = Policy::Footprint;
        let code = &vm.context.program().program().instructions;
        let mut leaders = vec![false; code.len() + 1];
        leaders[0] = true;
        leaders[code.len()] = true;
        for (i, instr) in code.iter().enumerate() {
            match instr {
                janus_ir::Instr::Jmp { target } => {
                    leaders[*target as usize] = true;
                    leaders[i + 1] = true;
                }
                janus_ir::Instr::Br { yes, no, .. } => {
                    leaders[*yes as usize] = true;
                    leaders[*no as usize] = true;
                    leaders[i + 1] = true;
                }
                janus_ir::Instr::Halt {} => leaders[i + 1] = true,
                _ => {}
            }
        }
        let mut next = code.len();
        let mut distances = vec![0; code.len()];
        for i in (0..code.len()).rev() {
            distances[i] = next - i;
            if leaders[i] {
                next = i;
            }
        }
        let mut engine = Self::new(vm, cfg)?;
        engine.block_distances = Some(distances);
        Ok(engine)
    }
    fn with_hash(vm: Vm, cfg: Config, fingerprint: fn(&[u8]) -> Digest) -> Result<Self, Error> {
        if cfg.segment_cap == 0
            || cfg.segment_cap > MAX_SEGMENT
            || cfg.max_bucket == 0
            || cfg.max_shapes_per_pc == 0
        {
            return Err(Error::Limit);
        }
        Ok(Self {
            vm,
            cfg,
            records: BTreeMap::new(),
            exact: BTreeMap::new(),
            shapes: BTreeMap::new(),
            fifo: VecDeque::new(),
            next_id: 0,
            sites: BTreeMap::new(),
            stats: Stats::default(),
            fingerprint,
            block_distances: None,
        })
    }
    pub fn vm(&self) -> &Vm {
        &self.vm
    }
    pub fn stats(&self) -> Stats {
        self.stats
    }
    pub fn site(&self, pc: u32) -> Option<Site> {
        self.sites.get(&pc).copied()
    }
    fn site_mut(&mut self, pc: u32) -> Option<&mut Site> {
        if !self.sites.contains_key(&pc) && self.sites.len() >= self.cfg.max_sites {
            return None;
        }
        Some(self.sites.entry(pc).or_insert(Site {
            cap: self.cfg.segment_cap,
            ..Site::default()
        }))
    }
    fn evict(&mut self) {
        if let Some(id) = self.fifo.pop_front() {
            if let Some(r) = self.records.remove(&id) {
                match r.key {
                    Key::Exact(h, _) => remove_id(&mut self.exact, h, id),
                    Key::Footprint(shape, h) => {
                        let pc = r.segment.entry_pc();
                        if let Some(index) = self.shapes.get_mut(&pc) {
                            if let Some(b) = index.get_mut(&shape) {
                                remove_id(b, h, id);
                                if b.is_empty() {
                                    index.remove(&shape);
                                }
                            }
                            if index.is_empty() {
                                self.shapes.remove(&pc);
                            }
                        }
                    }
                }
                self.stats.bytes -= r.bytes;
                self.stats.evictions += 1;
                self.stats.records = self.records.len();
            }
        }
    }
    fn insert(&mut self, entry: &Root, segment: Arc<Segment>) {
        let key = if self.cfg.policy == Policy::Exact {
            let s = entry.snapshot();
            Key::Exact((self.fingerprint)(&s.canonical_bytes()), s)
        } else {
            Key::Footprint(
                segment.footprint.keys().copied().collect(),
                values_hash(self.fingerprint, segment.footprint.values().cloned()),
            )
        };
        let bytes = segment_bytes(&segment)
            + 256
            + match &key {
                Key::Exact(_, s) => snapshot_bytes(s),
                Key::Footprint(shape, _) => shape.capacity() * size_of::<Location>() * 2 + 128,
            };
        if bytes > self.cfg.max_bytes || self.cfg.max_records == 0 {
            self.stats.rejected_insertions += 1;
            return;
        }
        let pc = entry.pc();
        // FIFO pressure is global and deterministic; an overfull shape or hash bucket is declined.
        let crowded = match &key {
            Key::Exact(h, _) => self
                .exact
                .get(h)
                .is_some_and(|b| b.len() >= self.cfg.max_bucket),
            Key::Footprint(shape, h) => self.shapes.get(&pc).is_some_and(|index| {
                (!index.contains_key(shape) && index.len() >= self.cfg.max_shapes_per_pc)
                    || index
                        .get(shape)
                        .and_then(|b| b.get(h))
                        .is_some_and(|b| b.len() >= self.cfg.max_bucket)
            }),
        };
        if crowded {
            self.stats.rejected_insertions += 1;
            return;
        }
        while self.records.len() >= self.cfg.max_records
            || self.stats.bytes > self.cfg.max_bytes - bytes
        {
            self.evict();
        }
        let id = self.next_id;
        let Some(next) = id.checked_add(1) else {
            self.stats.rejected_insertions += 1;
            return;
        };
        self.next_id = next;
        match &key {
            Key::Exact(h, _) => self.exact.entry(*h).or_default().push(id),
            Key::Footprint(shape, h) => self
                .shapes
                .entry(pc)
                .or_default()
                .entry(shape.clone())
                .or_default()
                .entry(*h)
                .or_default()
                .push(id),
        }
        self.records.insert(
            id,
            Record {
                segment,
                key,
                bytes,
            },
        );
        self.fifo.push_back(id);
        self.stats.bytes += bytes;
        self.stats.records = self.records.len();
        if let Some(s) = self.site_mut(pc) {
            s.recorded_bytes = s.recorded_bytes.saturating_add(bytes as u64);
        }
    }
    fn lookup(&mut self, r: &Root, distance: usize) -> Result<Option<Arc<Segment>>, Error> {
        let mut ids: Vec<u64> = Vec::new();
        let exact_state = if self.cfg.policy == Policy::Exact {
            let s = r.snapshot();
            let h = (self.fingerprint)(&s.canonical_bytes());
            if let Some(v) = self.exact.get(&h) {
                ids.extend(v);
            }
            Some(s)
        } else {
            if let Some(index) = self.shapes.get(&r.pc()) {
                for (shape, buckets) in index {
                    self.stats.shape_probes += 1;
                    let values = shape
                        .iter()
                        .map(|&l| self.vm.value(r, l))
                        .collect::<Result<Vec<_>, _>>()?;
                    let h = values_hash(self.fingerprint, values);
                    if let Some(v) = buckets.get(&h) {
                        ids.extend(v);
                    }
                }
            }
            None
        };
        ids.sort_by_key(|id| (std::cmp::Reverse(self.records[id].segment.len()), *id));
        for id in ids {
            self.stats.candidates += 1;
            let record = &self.records[&id];
            if let Key::Exact(_, s) = &record.key {
                self.stats.exact_checks += 1;
                if exact_state.as_ref() != Some(s) {
                    continue;
                }
            }
            self.stats.exact_checks += record.segment.footprint.len() as u64;
            if self.vm.matches(r, &record.segment, distance)? {
                return Ok(Some(record.segment.clone()));
            }
        }
        Ok(None)
    }
    // Preserve a valid prefix even if a later guest operation hits a host resource limit.
    fn record_prefix(&mut self, r: &Root, cap: usize) -> Result<(Root, Segment), Error> {
        let mut state = r.clone();
        let mut s = Segment {
            owner: self.vm.context.clone(),
            entry_pc: r.pc(),
            templates: Vec::new(),
            footprint: BTreeMap::new(),
            writes: BTreeMap::new(),
            output: Vec::new(),
        };
        while s.len() < cap && state.status() == Status::Running {
            self.stats.evaluation_attempts += 1;
            let t = match self.vm.evaluate(&state) {
                Ok(t) => t,
                Err(Error::Limit) if !s.is_empty() => break,
                Err(e) => return Err(e),
            };
            let next = match self.vm.advance_root(&state, &t) {
                Ok(n) => n,
                Err(Error::Limit) if !s.is_empty() => break,
                Err(e) => return Err(e),
            };
            for (l, v) in &t.event.reads {
                if !s.writes.contains_key(l) {
                    s.footprint.entry(*l).or_insert_with(|| v.clone());
                }
            }
            for (l, v) in &t.event.writes {
                s.writes.insert(*l, v.clone());
            }
            if let Some(i) = &t.event.emitted {
                s.output.push(i.clone());
            }
            s.templates.push(t);
            state = next;
        }
        Ok((state, s))
    }
    /// Advance at most one segment. distance is the exact number of guest steps before the next edit.
    pub fn advance(&mut self, r: &Root, distance: usize) -> Result<Span, Error> {
        self.vm.owned(r)?;
        if r.status() != Status::Running {
            return Err(Error::Terminal);
        }
        if distance == 0 {
            return Err(Error::Limit);
        }
        let pc = r.pc();
        let cfg = self.cfg;
        let site = self.site(pc).unwrap_or(Site {
            cap: cfg.segment_cap,
            ..Site::default()
        });
        let block_cap = self
            .block_distances
            .as_ref()
            .map_or(usize::MAX, |v| v[pc as usize]);
        let cap = distance.min(site.cap).min(r.fuel() as usize).min(block_cap);
        // Adaptive sites periodically probe again after a low-hit window; decisions use counts only.
        let cache = cfg.policy != Policy::Off
            && !(cfg.policy == Policy::Adaptive
                && site.misses >= 8
                && site.hits == 0
                && !site.misses.is_multiple_of(8));
        if cache {
            if let Some(segment) = self.lookup(r, cap)? {
                let end = self.vm.apply_final(r, &segment, cap)?;
                self.stats.hits += 1;
                self.stats.reused += segment.len() as u64;
                if let Some(s) = self.site_mut(pc) {
                    s.hits += 1;
                    s.miss_streak = 0;
                    s.skipped += segment.len() as u64;
                    if cfg.policy == Policy::Adaptive && s.hits % 4 == 0 {
                        s.cap = (s.cap * 2).min(MAX_SEGMENT);
                    }
                }
                return Ok(Span {
                    entry: r.clone(),
                    end,
                    segment,
                    reused: true,
                });
            }
        }
        self.stats.misses += 1;
        let (end, segment) = self.record_prefix(r, cap)?;
        self.stats.interpreted += segment.len() as u64;
        let segment = Arc::new(segment);
        if let Some(s) = self.site_mut(pc) {
            s.misses += 1;
            s.miss_streak = s.miss_streak.saturating_add(1);
            s.interpreted += segment.len() as u64;
            if cfg.policy == Policy::Adaptive && s.misses % 8 == 0 && s.hits * 4 < s.misses {
                s.cap = (s.cap / 2).max(1);
            }
        }
        // Stable adaptive policy still probes existing exact entries on every span.
        // Avoid cache churn under sustained misses without shrinking the execution span.
        let admit = cfg.policy != Policy::AdaptiveStable
            || site.miss_streak < 32
            || site.miss_streak.is_multiple_of(8);
        if cache && admit {
            self.insert(r, segment.clone());
        }
        Ok(Span {
            entry: r.clone(),
            end,
            segment,
            reused: false,
        })
    }
    /// Run with explicit scheduled edits and a bounded recoverable compact history.
    /// The logical charge is conservative: full retained root estimates per boundary,
    /// plus owned template bytes even when also retained by the cache.
    pub fn run(
        &mut self,
        initial: &Root,
        schedule: &Schedule,
        limits: HistoryLimits,
    ) -> Result<History, Error> {
        self.vm.owned(initial)?;
        for (&step, edits) in schedule {
            if step < initial.step() || edits.is_empty() || edits.len() > 65536 {
                return Err(Error::InvalidInitial);
            }
            let mut seen = std::collections::BTreeSet::new();
            for (l, v) in edits {
                let l = *l;
                if l == Location::Cursor
                    || !seen.insert(l)
                    || self.vm.value(initial, l)?.ty() != v.ty()
                    || !v.within_guest_limits()
                {
                    return Err(Error::InvalidInitial);
                }
            }
        }
        let root_bytes = |r: &Root| {
            let mut a = Accounting::default();
            r.state.account(&mut a);
            a.bytes + size_of::<Root>()
        };
        let initial_bytes = root_bytes(initial);
        if initial_bytes > limits.logical_bytes {
            return Err(Error::Limit);
        }
        let mut h = History {
            initial: initial.clone(),
            end: initial.clone(),
            boundaries: Vec::new(),
            reached: Vec::new(),
            error: None,
            unreachable: None,
            logical_bytes: initial_bytes,
        };
        let mut pending = schedule.iter().peekable();
        while h.end.status() == Status::Running {
            if h.boundaries.len() >= limits.max_boundaries {
                h.error = Some(Error::Limit);
                break;
            }
            if let Some((&k, edits)) = pending.peek().copied() {
                if k == h.end.step() {
                    let after = self.vm.intervene(&h.end, edits)?;
                    let charge = root_bytes(&after)
                        + size_of::<Boundary>()
                        + edits.len() * size_of::<(Location, Value)>();
                    if charge > limits.logical_bytes - h.logical_bytes {
                        h.error = Some(Error::Limit);
                        break;
                    }
                    h.logical_bytes += charge;
                    h.boundaries.push(Boundary::Edit {
                        before: h.end.clone(),
                        after: after.clone(),
                        edits: edits.clone(),
                    });
                    h.end = after;
                    h.reached.push(k);
                    pending.next();
                    continue;
                }
            }
            let distance = pending.peek().map_or(MAX_SEGMENT, |(&k, _)| {
                usize::try_from(k - h.end.step()).unwrap_or(usize::MAX)
            });
            let span = match self.advance(&h.end, distance) {
                Ok(s) => s,
                Err(e) => {
                    h.error = Some(e);
                    break;
                }
            };
            let charge =
                root_bytes(span.end()) + segment_bytes(&span.segment) + size_of::<Boundary>();
            if charge > limits.logical_bytes - h.logical_bytes {
                h.error = Some(Error::Limit);
                break;
            }
            h.logical_bytes += charge;
            h.end = span.end.clone();
            h.boundaries.push(Boundary::Guest(span));
        }
        if h.end.status() != Status::Running {
            h.unreachable = pending.peek().map(|(&k, _)| k);
        }
        Ok(h)
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use janus_ir::assembly;
    #[test]
    fn injected_hash_collision_never_authorizes_reuse() {
        for policy in [Policy::Exact, Policy::Footprint] {
            let vm = Vm::new(
                assembly::compile(".reg a i64\n.reg b i64\n.heap i64 0 0\nmov b, a\nhalt").unwrap(),
                vec![],
            )
            .unwrap();
            let mut e = Engine::with_hash(
                vm,
                Config {
                    policy,
                    ..Config::default()
                },
                |_| [0; 32],
            )
            .unwrap();
            let a = e
                .vm()
                .initial(Some(vec![Value::I64(1), Value::I64(0)]), BTreeMap::new(), 2)
                .unwrap();
            let b = e
                .vm()
                .initial(Some(vec![Value::I64(2), Value::I64(0)]), BTreeMap::new(), 2)
                .unwrap();
            assert!(!e.advance(&a, 2).unwrap().reused());
            let s = e.advance(&b, 2).unwrap();
            assert!(!s.reused());
            assert_eq!(s.end().snapshot().registers[1], Value::I64(2));
            assert!(e.advance(&a, 2).unwrap().reused());
            assert!(e.advance(&b, 2).unwrap().reused());
        }
    }
}

//! Uncompressed portable archives. No imported executable or cache objects.
use super::*;
use janus_ir::{decode::Reader, VerifiedProgram};
use janus_ref::{decode_tape, encode_tape, Item};
use std::io::{Read, Write};

const MAGIC: &[u8] = b"janus:archive:v1\0";
#[derive(Clone, Copy, Debug)]
pub struct ArchiveLimits {
    pub max_bytes: usize,
    pub max_objects: usize,
    pub max_branches: usize,
    pub max_replay: usize,
    pub max_certificates: usize,
}
impl Default for ArchiveLimits {
    fn default() -> Self {
        Self {
            max_bytes: 64 * 1024 * 1024,
            max_objects: 100_000,
            max_branches: 10_000,
            max_replay: 100_000,
            max_certificates: 256,
        }
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ArchiveError {
    Invalid,
    Limit,
    Io,
    History(Error),
}
type AResult<T> = Result<T, ArchiveError>;
impl From<janus_ir::decode::DecodeError> for ArchiveError {
    fn from(_: janus_ir::decode::DecodeError) -> Self {
        Self::Invalid
    }
}
impl From<Error> for ArchiveError {
    fn from(e: Error) -> Self {
        if matches!(e, Error::Limit | Error::Vm(VmError::Limit)) {
            Self::Limit
        } else {
            Self::History(e)
        }
    }
}
fn bytes(out: &mut Vec<u8>, b: &[u8], limit: usize) -> AResult<()> {
    if out
        .len()
        .checked_add(8)
        .and_then(|n| n.checked_add(b.len()))
        .is_none_or(|n| n > limit)
    {
        return Err(ArchiveError::Limit);
    }
    out.extend((b.len() as u64).to_be_bytes());
    out.extend(b);
    Ok(())
}
fn blob<'a>(r: &mut Reader<'a>, limit: usize) -> AResult<&'a [u8]> {
    let n = usize::try_from(r.u64()?).map_err(|_| ArchiveError::Limit)?;
    if n > limit {
        return Err(ArchiveError::Limit);
    }
    Ok(r.take(n)?)
}
fn read_location(r: &mut Reader<'_>) -> AResult<Location> {
    Ok(match r.tag()? {
        0 => Location::Register(r.u32()?),
        1 => Location::Heap(r.u32()?),
        2 => Location::Cursor,
        _ => return Err(ArchiveError::Invalid),
    })
}
fn read_status(r: &mut Reader<'_>) -> AResult<Status> {
    Ok(match r.tag()? {
        0 => Status::Running,
        1 => Status::Halted,
        2 => Status::AssertFailed,
        3 => Status::FuelExhausted,
        4 => Status::Fault(match r.tag()? {
            0 => Fault::Overflow,
            1 => Fault::DivideByZero,
            2 => Fault::InvalidShift,
            3 => Fault::Address,
            4 => Fault::TapeExhausted,
            5 => Fault::TapeMismatch,
            _ => return Err(ArchiveError::Invalid),
        }),
        _ => return Err(ArchiveError::Invalid),
    })
}
fn accesses(r: &mut Reader<'_>) -> AResult<Vec<(Location, Value)>> {
    let n = r.count64(65536, 3)?;
    let mut v = Vec::with_capacity(n);
    for _ in 0..n {
        v.push((read_location(r)?, r.value()?));
    }
    Ok(v)
}
fn read_event(b: &[u8]) -> AResult<Option<HistoryEvent>> {
    let mut r = Reader::new(b)?;
    let e = match r.tag()? {
        0 => None,
        1 => {
            let pc = r.u32()?;
            let reads = accesses(&mut r)?;
            let writes = accesses(&mut r)?;
            let emitted = match r.tag()? {
                0 => None,
                1 => Some(Item {
                    channel: r.u32()?,
                    value: r.value()?,
                }),
                _ => return Err(ArchiveError::Invalid),
            };
            Some(HistoryEvent::Guest(Event {
                pc,
                reads,
                writes,
                emitted,
                status: read_status(&mut r)?,
            }))
        }
        2 => {
            let a = accesses(&mut r)?;
            let mut edits = Vec::new();
            for (l, value) in a {
                edits.push(Edit {
                    target: match l {
                        Location::Register(i) => Target::Register(i),
                        Location::Heap(i) => Target::Heap(i),
                        Location::Cursor => return Err(ArchiveError::Invalid),
                    },
                    value,
                });
            }
            if edits.is_empty() || edits.windows(2).any(|p| p[0].target >= p[1].target) {
                return Err(ArchiveError::Invalid);
            }
            Some(HistoryEvent::Intervention(edits))
        }
        _ => return Err(ArchiveError::Invalid),
    };
    r.finish()?;
    let mut canon = Vec::new();
    encode_event(&e, &mut canon);
    if canon != b {
        return Err(ArchiveError::Invalid);
    }
    Ok(e)
}
/// Named branch map is external to immutable object identities.
pub struct Archive {
    history: PersistentHistory,
    names: BTreeMap<String, Branch>,
    certificates: BTreeMap<[u8; 32], Vec<u8>>,
}
fn name_ok(s: &str) -> bool {
    !s.is_empty()
        && s.len() <= 128
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.'))
        && s != "."
        && s != ".."
}
impl Archive {
    pub fn new(history: PersistentHistory, names: BTreeMap<String, Branch>) -> AResult<Self> {
        if names.is_empty() || names.len() != history.branches.len() {
            return Err(ArchiveError::Invalid);
        }
        let mut seen = BTreeSet::new();
        for (n, &b) in &names {
            if !name_ok(n) || !seen.insert(b) || history.head(b).is_err() {
                return Err(ArchiveError::Invalid);
            }
        }
        Ok(Self {
            history,
            names,
            certificates: BTreeMap::new(),
        })
    }
    pub fn single(history: PersistentHistory) -> AResult<Self> {
        let b = history.root_branch();
        Self::new(history, BTreeMap::from([("main".into(), b)]))
    }
    pub fn history(&self) -> &PersistentHistory {
        &self.history
    }
    pub fn machine(&self) -> &Machine {
        &self.history.machine
    }
    pub fn names(&self) -> &BTreeMap<String, Branch> {
        &self.names
    }
    pub fn certificates(&self) -> &BTreeMap<[u8; 32], Vec<u8>> {
        &self.certificates
    }
    fn check_certificate(&self, data: &[u8], remaining: u64) -> AResult<([u8; 32], u64)> {
        let root = self
            .history
            .objects
            .iter()
            .find(|(_, o)| o.parent.is_none())
            .ok_or(ArchiveError::Invalid)?
            .0;
        let genesis = self.history.state(*root)?.canonical_bytes();
        let mut r = Reader::new(data)?;
        r.prefix(janus_cert::MAGIC)?;
        for expected in [
            self.machine().program().canonical_bytes(),
            encode_tape(self.machine().tape()),
            genesis,
        ] {
            let n = r.u32()? as usize;
            if r.take(n)? != expected {
                return Err(ArchiveError::Invalid);
            }
        }
        let v = match janus_cert::verify(
            data,
            janus_cert::Limits {
                max_guest_steps: remaining,
                ..janus_cert::Limits::default()
            },
            None,
        ) {
            janus_cert::Verdict::Verified(v) => v,
            janus_cert::Verdict::Unknown => return Err(ArchiveError::Limit),
            janus_cert::Verdict::Rejected(_) => return Err(ArchiveError::Invalid),
        };
        let mut domain = b"janus:archive-certificate:v1\0".to_vec();
        domain.extend(data);
        Ok((sha256(&domain), v.guest_steps))
    }
    pub fn attach_certificate(
        &mut self,
        data: Vec<u8>,
        limits: ArchiveLimits,
    ) -> AResult<[u8; 32]> {
        if data.len() > limits.max_bytes || self.certificates.len() >= limits.max_certificates {
            return Err(ArchiveError::Limit);
        }
        let (id, _) = self.check_certificate(&data, limits.max_replay as u64)?;
        if let Some(old) = self.certificates.get(&id) {
            if old != &data {
                return Err(ArchiveError::Invalid);
            }
            return Ok(id);
        }
        let total = self
            .certificates
            .values()
            .try_fold(data.len(), |n, x| n.checked_add(x.len()))
            .ok_or(ArchiveError::Limit)?;
        if total > limits.max_bytes {
            return Err(ArchiveError::Limit);
        }
        self.certificates.insert(id, data);
        Ok(id)
    }
    pub fn branch(&self, name: &str) -> AResult<Branch> {
        self.names.get(name).copied().ok_or(ArchiveError::Invalid)
    }
    pub fn fork(&mut self, source: &str, id: ObjectId, name: &str) -> AResult<Branch> {
        if !name_ok(name) || self.names.contains_key(name) {
            return Err(ArchiveError::Invalid);
        }
        let b = self.history.fork(self.branch(source)?, id)?;
        self.names.insert(name.into(), b);
        Ok(b)
    }
    pub fn edit(&mut self, name: &str, edits: &[Edit]) -> AResult<ObjectId> {
        Ok(self.history.intervene(self.branch(name)?, edits)?)
    }
    pub fn run(&mut self, name: &str, schedule: &Schedule) -> AResult<Report> {
        Ok(self.history.run(self.branch(name)?, schedule)?)
    }
    pub fn step(&mut self, name: &str) -> AResult<ObjectId> {
        Ok(self.history.step(self.branch(name)?)?)
    }
    pub fn pin(&mut self, id: ObjectId) -> AResult<()> {
        Ok(self.history.pin(id)?)
    }
    /// Integrate optimized spans only after exact reference replay of every guest boundary.
    pub fn checked_step(
        &mut self,
        name: &str,
        expected: &State,
        event: &Event,
    ) -> AResult<ObjectId> {
        let b = self.branch(name)?;
        let s = self.history.state(self.history.head(b)?)?;
        let (n, e) = self.history.machine.step(&s).map_err(Error::from)?;
        if &n != expected || &e != event {
            return Err(ArchiveError::Invalid);
        }
        Ok(self.history.commit(b, n, HistoryEvent::Guest(e))?)
    }
    /// Canonical `.janus` bytes (ADR 0007). Decoding them yields this archive
    /// and encoding again yields the same bytes.
    pub fn encode(&self, limits: ArchiveLimits) -> AResult<Vec<u8>> {
        let h = &self.history;
        if h.objects.len() > limits.max_objects
            || self.names.len() > limits.max_branches
            || h.objects.len().saturating_sub(1) > limits.max_replay
        {
            return Err(ArchiveError::Limit);
        }
        let mut out = MAGIC.to_vec();
        bytes(
            &mut out,
            &h.machine.program().canonical_bytes(),
            limits.max_bytes,
        )?;
        bytes(&mut out, &encode_tape(h.machine.tape()), limits.max_bytes)?;
        // Parent-before-child canonical order: depth then ID. Each state/object is exact.
        let mut depth = BTreeMap::new();
        for &id in h.objects.keys() {
            let mut chain = Vec::new();
            let mut at = Some(id);
            while let Some(k) = at {
                if depth.contains_key(&k) {
                    break;
                }
                chain.push(k);
                at = h.parent(k)?;
            }
            let mut d = at.map_or(0, |p| depth[&p] + 1);
            for k in chain.into_iter().rev() {
                depth.insert(k, d);
                d += 1;
            }
        }
        let mut ids: Vec<_> = h.objects.keys().copied().collect();
        ids.sort_by_key(|id| (depth[id], *id));
        out.extend((ids.len() as u64).to_be_bytes());
        for id in ids {
            let o = h.object(id)?;
            let s = h.state(id)?;
            let mut record = id.0.to_vec();
            match o.parent {
                None => record.push(0),
                Some(p) => {
                    record.push(1);
                    record.extend(p.0);
                }
            }
            bytes(&mut record, &s.canonical_bytes(), limits.max_bytes)?;
            let mut e = Vec::new();
            encode_event(&o.event, &mut e);
            bytes(&mut record, &e, limits.max_bytes)?;
            bytes(&mut out, &record, limits.max_bytes)?;
        }
        out.extend((self.names.len() as u64).to_be_bytes());
        for (name, &b) in &self.names {
            bytes(&mut out, name.as_bytes(), limits.max_bytes)?;
            out.extend(h.head(b)?.0);
        }
        out.extend((h.pins.len() as u64).to_be_bytes());
        for id in &h.pins {
            out.extend(id.0);
        }
        if self.certificates.len() > limits.max_certificates {
            return Err(ArchiveError::Limit);
        }
        out.extend((self.certificates.len() as u64).to_be_bytes());
        let mut remaining = limits
            .max_replay
            .saturating_sub(h.objects.len().saturating_sub(1)) as u64;
        for (id, data) in &self.certificates {
            let (actual, steps) = self.check_certificate(data, remaining)?;
            if actual != *id {
                return Err(ArchiveError::Invalid);
            }
            remaining = remaining.checked_sub(steps).ok_or(ArchiveError::Limit)?;
            out.extend(id);
            bytes(&mut out, data, limits.max_bytes)?;
        }
        if out
            .len()
            .checked_add(32)
            .is_none_or(|n| n > limits.max_bytes)
        {
            return Err(ArchiveError::Limit);
        }
        let digest = sha256(&out);
        out.extend(digest);
        Ok(out)
    }
    /// Full semantic validation only. The checksum is not a proof of a transition.
    pub fn decode(data: &[u8], limits: ArchiveLimits, history_limits: Limits) -> AResult<Self> {
        if data.len() > limits.max_bytes {
            return Err(ArchiveError::Limit);
        }
        let end = data.len().checked_sub(32).ok_or(ArchiveError::Invalid)?;
        if sha256(&data[..end]).as_slice() != &data[end..] {
            return Err(ArchiveError::Invalid);
        }
        let mut r = Reader::new(&data[..end])?;
        r.prefix(MAGIC)?;
        let p = VerifiedProgram::from_canonical(blob(&mut r, limits.max_bytes)?)?;
        let tape = decode_tape(blob(&mut r, limits.max_bytes)?)?;
        let m = Machine::new(p, tape).map_err(Error::from)?;
        let count = r.count64(limits.max_objects.min(history_limits.max_nodes), 8)?;
        if count == 0 || count.saturating_sub(1) > limits.max_replay {
            return Err(ArchiveError::Limit);
        }
        let mut h = PersistentHistory {
            machine: m,
            objects: BTreeMap::new(),
            branches: BTreeMap::new(),
            pins: BTreeSet::new(),
            next_branch: 0,
            limits: history_limits,
            charged: 0,
            hash: sha256,
            scan_baseline: false,
        };
        let mut depths = BTreeMap::new();
        let mut prior = None;
        let mut root_count = 0;
        for _ in 0..count {
            let mut q = Reader::new(blob(&mut r, limits.max_bytes)?)?;
            let id = ObjectId(q.array()?);
            let parent = match q.tag()? {
                0 => None,
                1 => Some(ObjectId(q.array()?)),
                _ => return Err(ArchiveError::Invalid),
            };
            let s = h.machine.decode_state(blob(&mut q, limits.max_bytes)?)?;
            let event = read_event(blob(&mut q, limits.max_bytes)?)?;
            q.finish()?;
            if h.objects.contains_key(&id) || object_id(sha256, parent, s.digest(), &event) != id {
                return Err(ArchiveError::Invalid);
            }
            let (d, state, cost) = match (parent, &event) {
                (None, None) => {
                    root_count += 1;
                    if root_count != 1 {
                        return Err(ArchiveError::Invalid);
                    }
                    if h.machine
                        .initial(Some(s.registers.clone()), s.heap.clone(), s.fuel)
                        .map_err(Error::from)?
                        != s
                    {
                        return Err(ArchiveError::Invalid);
                    }
                    let st = PersistentState::from_state(&s).map_err(|_| ArchiveError::Invalid)?;
                    let mut a = Accounting::default();
                    st.account(&mut a);
                    (0, st, a.bytes)
                }
                (Some(p), Some(e)) => {
                    let prev = h.state(p)?;
                    let expected = match e {
                        HistoryEvent::Guest(ev) => {
                            let (n, actual) = h.machine.step(&prev).map_err(Error::from)?;
                            if &actual != ev {
                                return Err(ArchiveError::Invalid);
                            }
                            n
                        }
                        HistoryEvent::Intervention(edits) => {
                            h.validate_edits(edits)?;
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
                            h.machine
                                .intervene(&prev, &assignments)
                                .map_err(Error::from)?
                        }
                    };
                    if expected != s {
                        return Err(ArchiveError::Invalid);
                    }
                    let (st, cost) = h
                        .object(p)?
                        .state
                        .derive(&s)
                        .map_err(|_| ArchiveError::Invalid)?;
                    (
                        depths.get(&p).copied().ok_or(ArchiveError::Invalid)? + 1,
                        st,
                        cost,
                    )
                }
                _ => return Err(ArchiveError::Invalid),
            };
            if prior.is_some_and(|k| k >= (d, id)) {
                return Err(ArchiveError::Invalid);
            }
            prior = Some((d, id));
            h.charged = h
                .charged
                .checked_add(cost)
                .and_then(|n| n.checked_add(overhead(&event)))
                .ok_or(ArchiveError::Limit)?;
            if h.charged > history_limits.logical_bytes {
                return Err(ArchiveError::Limit);
            }
            depths.insert(id, d);
            h.objects.insert(
                id,
                Object {
                    parent,
                    event,
                    state,
                    digest: s.digest(),
                },
            );
        }
        let n = r.count64(limits.max_branches.min(history_limits.max_branches), 40)?;
        if n == 0 {
            return Err(ArchiveError::Invalid);
        }
        let mut names = BTreeMap::new();
        let mut previous = String::new();
        for _ in 0..n {
            let name = std::str::from_utf8(blob(&mut r, 128)?)
                .map_err(|_| ArchiveError::Invalid)?
                .to_owned();
            let id = ObjectId(r.array()?);
            if !name_ok(&name) || name <= previous || !h.objects.contains_key(&id) {
                return Err(ArchiveError::Invalid);
            }
            let b = h.attach(id)?;
            previous = name.clone();
            names.insert(name, b);
        }
        let n = r.count64(limits.max_objects, 32)?;
        let mut prior = None;
        for _ in 0..n {
            let id = ObjectId(r.array()?);
            if prior.is_some_and(|p| p >= id) || !h.objects.contains_key(&id) {
                return Err(ArchiveError::Invalid);
            }
            h.pins.insert(id);
            prior = Some(id);
        }
        let n = r.count64(limits.max_certificates, 40)?;
        let mut a = Self::new(h, names)?;
        let mut remaining = limits.max_replay.saturating_sub(count.saturating_sub(1)) as u64;
        let mut prior = None;
        for _ in 0..n {
            let id: [u8; 32] = r.array()?;
            if prior.is_some_and(|p| p >= id) {
                return Err(ArchiveError::Invalid);
            }
            let data = blob(&mut r, limits.max_bytes)?;
            let (actual, steps) = a.check_certificate(data, remaining)?;
            if actual != id {
                return Err(ArchiveError::Invalid);
            }
            remaining = remaining.checked_sub(steps).ok_or(ArchiveError::Limit)?;
            a.certificates.insert(id, data.to_vec());
            prior = Some(id);
        }
        r.finish()?;
        Ok(a)
    }
    pub fn read<R: Read>(r: R, limits: ArchiveLimits, history_limits: Limits) -> AResult<Self> {
        let mut data = Vec::new();
        r.take(limits.max_bytes as u64 + 1)
            .read_to_end(&mut data)
            .map_err(|_| ArchiveError::Io)?;
        Self::decode(&data, limits, history_limits)
    }
    pub fn write<W: Write>(&self, mut w: W, limits: ArchiveLimits) -> AResult<()> {
        w.write_all(&self.encode(limits)?)
            .map_err(|_| ArchiveError::Io)
    }
}

#![forbid(unsafe_code)]
//! Independent dispatch and arithmetic; reference interpreter used only to validate initial snapshots.
pub mod causality;
pub mod certificates;
mod fixed_width;
mod guest_ops;
pub mod inverse;
mod metadata;
pub mod reuse;
pub mod search;
pub mod symbolic;
use fixed_width::Arithmetic;
use guest_ops::{BinaryOp, UnaryOp};
use janus_ir::{exact, Instr, Value, VerifiedProgram, EXACT_LIMITS};
use janus_ref::{
    Error, Event, Fault, Item, Location, Machine, State, Status, MAX_FUEL, MAX_OUTPUT,
};
use janus_store::{PatchMeta, PersistentState, StoreError};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};
pub const MAX_SEGMENT: usize = 1024;
#[derive(Clone)]
pub struct Root {
    state: PersistentState,
    owner: Arc<Machine>,
}
impl Root {
    pub fn snapshot(&self) -> State {
        self.state.materialize()
    }
    pub fn pc(&self) -> u32 {
        self.state.pc()
    }
    pub fn fuel(&self) -> u64 {
        self.state.fuel()
    }
    pub fn step(&self) -> u64 {
        self.state.step()
    }
    pub fn status(&self) -> Status {
        self.state.status()
    }
    pub fn output_len(&self) -> u32 {
        self.state.output_len()
    }
}
pub struct Vm {
    context: Arc<Machine>,
}
fn storage_error(e: StoreError) -> Error {
    match e {
        StoreError::Limit => Error::Limit,
        _ => Error::Invariant,
    }
}
fn u64v(v: Value) -> Result<u64, Error> {
    if let Value::U64(x) = v {
        Ok(x)
    } else {
        Err(Error::Invariant)
    }
}
fn boolv(v: Value) -> Result<bool, Error> {
    if let Value::Bool(x) = v {
        Ok(x)
    } else {
        Err(Error::Invariant)
    }
}
fn exact_error(e: exact::Error) -> Error {
    if e == exact::Error::Limit {
        Error::Limit
    } else {
        Error::Invariant
    }
}
fn exact_op(op: Arithmetic) -> exact::Op {
    match op {
        Arithmetic::Add => exact::Op::Add,
        Arithmetic::Sub => exact::Op::Sub,
        Arithmetic::Mul => exact::Op::Mul,
        Arithmetic::Div => exact::Op::Div,
        Arithmetic::Rem => exact::Op::Rem,
    }
}
fn exact_result<T>(
    r: Result<T, exact::Error>,
    wrap: impl FnOnce(T) -> Value,
) -> Result<Result<Value, Fault>, Error> {
    match r {
        Ok(v) => Ok(Ok(wrap(v))),
        Err(exact::Error::DivideByZero) => Ok(Err(Fault::DivideByZero)),
        Err(e) => Err(exact_error(e)),
    }
}
fn binary(op: BinaryOp, a: Value, b: Value) -> Result<Result<Value, Fault>, Error> {
    if let Some(result) = guest_ops::binary_value(op, &a, &b) {
        return Ok(result);
    }
    match (op, a, b) {
        (BinaryOp::Arithmetic(op), Value::Bigint(a), Value::Bigint(b)) => {
            exact_result(a.binary(&b, exact_op(op), EXACT_LIMITS), Value::Bigint)
        }
        (BinaryOp::Arithmetic(op), Value::Rational(a), Value::Rational(b)) => exact_result(
            a.binary(&b, exact_op(op), exact::Path::Reduced, EXACT_LIMITS),
            Value::Rational,
        ),
        (BinaryOp::Compare(op), a, b) => {
            let cmp = ordering(a, b)?;
            Ok(Ok(Value::Bool(guest_ops::compare_order(
                op,
                cmp.is_lt(),
                cmp.is_eq(),
            ))))
        }
        _ => Err(Error::Invariant),
    }
}
fn unary(op: UnaryOp, value: Value) -> Result<Result<Value, Fault>, Error> {
    if let Some(result) = guest_ops::unary_value(op, &value) {
        return Ok(result);
    }
    match (op, value) {
        (UnaryOp::Neg, Value::Bigint(v)) => {
            Ok(Ok(Value::Bigint(v.neg(EXACT_LIMITS).map_err(exact_error)?)))
        }
        (UnaryOp::Neg, Value::Rational(v)) => Ok(Ok(Value::Rational(
            v.neg(EXACT_LIMITS).map_err(exact_error)?,
        ))),
        _ => Err(Error::Invariant),
    }
}
fn ordering(a: Value, b: Value) -> Result<std::cmp::Ordering, Error> {
    Ok(match (a, b) {
        (Value::Bool(a), Value::Bool(b)) => a.cmp(&b),
        (Value::I64(a), Value::I64(b)) => a.cmp(&b),
        (Value::U64(a), Value::U64(b)) => a.cmp(&b),
        (Value::Bigint(a), Value::Bigint(b)) => a.compare(&b),
        (Value::Rational(a), Value::Rational(b)) => {
            a.compare(&b, EXACT_LIMITS).map_err(exact_error)?
        }
        _ => return Err(Error::Invariant),
    })
}
fn heap_value<T: Clone>(cell: Option<T>, default: &T) -> T {
    match cell {
        Some(value) => value,
        None => default.clone(),
    }
}

fn tape_selection<T: Eq>(observed: Option<(u32, T)>, expected: (u32, T)) -> Result<(), Fault> {
    match observed {
        None => Err(Fault::TapeExhausted),
        Some((channel, ty)) => {
            if channel == expected.0 && ty == expected.1 {
                Ok(())
            } else {
                Err(Fault::TapeMismatch)
            }
        }
    }
}

fn ordered_push<T>(log: &mut Vec<T>, entry: T) {
    log.push(entry);
}

fn select_operand<T>(cond: bool, yes: T, no: T) -> T {
    if cond {
        yes
    } else {
        no
    }
}

fn checked_address(index: u64, capacity: u32) -> Option<u32> {
    if index < u64::from(capacity) {
        Some(index as u32)
    } else {
        None
    }
}

fn assertion_status(cond: bool) -> Status {
    if cond {
        Status::Running
    } else {
        Status::AssertFailed
    }
}

fn record_tape_cursor(cursor: u64, writes: &mut Vec<(Location, Value)>) {
    ordered_push(writes, (Location::Cursor, Value::U64(cursor + 1)));
}

// Replay eligibility is independent of the representation of guest values.
fn replay_bounds(
    root: (bool, Status, u32, u64, usize),
    segment: (u32, usize, usize),
    distance: usize,
    output_limit: usize,
) -> bool {
    let (owned, status, pc, fuel, output) = root;
    let (entry, length, emitted) = segment;
    if !owned || pc != entry {
        return false;
    }
    match status {
        Status::Running => {}
        _ => return false,
    }
    if length == 0 || length > distance || length as u64 > fuel {
        return false;
    }
    match output.checked_add(emitted) {
        Some(total) => total <= output_limit,
        None => false,
    }
}

fn replay_final_metadata(
    step: u64,
    fuel: u64,
    length: u64,
    intrinsic: Status,
) -> Result<(u64, u64, Status), Error> {
    if length == 0 {
        return Err(Error::Invariant);
    }
    let fuel = fuel.checked_sub(length).ok_or(Error::Invariant)?;
    let step = step.checked_add(length).ok_or(Error::Limit)?;
    let status = match intrinsic {
        Status::Running if fuel == 0 => Status::FuelExhausted,
        status => status,
    };
    Ok((step, fuel, status))
}

fn replay_payload_delta(bytes: usize, previous: usize, replacement: usize) -> Result<usize, Error> {
    let remaining = bytes.checked_sub(previous).ok_or(Error::Invariant)?;
    remaining.checked_add(replacement).ok_or(Error::Invariant)
}

fn replay_heap_payload(is_heap: bool, is_default: bool, bytes: usize) -> usize {
    if is_heap && is_default {
        0
    } else {
        bytes
    }
}

fn replay_record_cap(cap: usize, limit: usize) -> bool {
    cap != 0 && cap <= limit
}

// Only the first read preceding any write depends on the segment entry.
fn replay_external_read(written: bool, recorded: bool) -> bool {
    !written && !recorded
}

// Fold one actual template in guest observation order. The first read
// before any write is an entry dependency, and the newest write wins.
fn replay_record_effects<K: Ord + Copy, V: Clone>(
    footprint: &mut BTreeMap<K, V>,
    writes: &mut BTreeMap<K, V>,
    reads: &[(K, V)],
    changes: &[(K, V)],
) {
    let mut index = 0;
    while index < reads.len() {
        let (key, value) = &reads[index];
        if replay_external_read(writes.contains_key(key), footprint.contains_key(key)) {
            let copied = value.clone();
            footprint.insert(*key, copied);
        }
        index += 1;
    }
    let mut index = 0;
    while index < changes.len() {
        let (key, value) = &changes[index];
        let copied = value.clone();
        writes.insert(*key, copied);
        index += 1;
    }
}

// Expand one ordered template stream on a detached root.  The caller
// supplies the actual transition and has already checked replay eligibility.
// Explicit error arm is the proof boundary for sticky prefix failure.
#[allow(clippy::question_mark)]
fn replay_expand_fold<S: Clone, T, E, X, F>(
    state_at_entry: S,
    templates: &[T],
    apply: F,
) -> Result<Vec<(S, E)>, X>
where
    F: Fn(&S, &T) -> Result<(S, E), X>,
{
    let mut state = state_at_entry;
    let mut out = Vec::with_capacity(templates.len());
    let mut index = 0;
    while index < templates.len() {
        let (next, event) = match apply(&state, &templates[index]) {
            Ok(pair) => pair,
            Err(error) => return Err(error),
        };
        let copied = next.clone();
        out.push((copied, event));
        state = next;
        index += 1;
    }
    Ok(out)
}

// Checked conservative resource accounting.  This path rejects arithmetic
// overflow and falls back to the existing exact per-template accounting when
// the sum may exceed the cap.
fn replay_budget_fits(initial: usize, added: usize, limit: usize) -> bool {
    match initial.checked_add(added) {
        Some(total) => total <= limit,
        None => false,
    }
}

// Exact slow-path accounting. A cost is either a cell replacement
// (Some(key)), an emission (None), or an instruction boundary (None, true).
// Once rejected, the result is sticky, even if a later write would reduce
// the payload below the cap.
fn replay_exact_payloads<K: Ord + Copy>(
    initial: usize,
    sizes_at_entry: BTreeMap<K, usize>,
    costs: &[(Option<K>, usize, bool)],
    limit: usize,
) -> Result<bool, Error> {
    let mut sizes = sizes_at_entry;
    let mut current = Ok(Some(initial));
    let mut index = 0;
    while index < costs.len() {
        let (key, replacement, boundary) = costs[index];
        current = match current {
            Ok(Some(bytes)) => {
                if let Some(key) = key {
                    match sizes.get(&key) {
                        Some(previous) => match replay_payload_delta(bytes, *previous, replacement)
                        {
                            Ok(next) => {
                                sizes.insert(key, replacement);
                                Ok(Some(next))
                            }
                            Err(error) => Err(error),
                        },
                        None => Err(Error::Invariant),
                    }
                } else if boundary {
                    if bytes > limit {
                        Ok(None)
                    } else {
                        Ok(Some(bytes))
                    }
                } else {
                    match bytes.checked_add(replacement) {
                        Some(next) => Ok(Some(next)),
                        None => Err(Error::Limit),
                    }
                }
            }
            other => other,
        };
        index += 1;
    }
    match current {
        Ok(Some(_)) => Ok(true),
        Ok(None) => Ok(false),
        Err(error) => Err(error),
    }
}

// Execute and retain the exact bounded prefix, stopping at the first
// terminal state or host error. Summary construction consumes this prefix.
fn replay_record_walk<S, T, E, F, G>(
    entry: S,
    cap: usize,
    running: G,
    advance: F,
) -> Result<(S, Vec<T>), E>
where
    F: Fn(&S) -> Result<(S, T), E>,
    G: Fn(&S) -> bool,
{
    let mut state = entry;
    let mut templates = Vec::new();
    while templates.len() < cap && running(&state) {
        let (next, template) = advance(&state)?;
        templates.push(template);
        state = next;
    }
    Ok((state, templates))
}

struct Access<'a> {
    root: &'a Root,
    heap_default: Value,
    reads: Vec<(Location, Value)>,
    writes: Vec<(Location, Value)>,
}
impl Access<'_> {
    fn read(&mut self, l: Location) -> Result<Value, Error> {
        let v = match l {
            Location::Register(i) => self.root.state.register(i).ok_or(Error::Invariant)?,
            Location::Heap(i) => heap_value(self.root.state.heap_cell(i), &self.heap_default),
            Location::Cursor => Value::U64(self.root.state.cursor()),
        };
        ordered_push(&mut self.reads, (l, v.clone()));
        Ok(v)
    }
    fn reg(&mut self, i: u32) -> Result<Value, Error> {
        self.read(Location::Register(i))
    }
    fn write(&mut self, i: u32, v: Value) {
        ordered_push(&mut self.writes, (Location::Register(i), v));
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Template {
    event: Event,
    next_pc: u32,
    intrinsic: Status,
}
impl Template {
    pub fn event(&self) -> &Event {
        &self.event
    }
    pub fn next_pc(&self) -> u32 {
        self.next_pc
    }
    pub fn intrinsic(&self) -> Status {
        self.intrinsic
    }
}
pub struct Segment {
    owner: Arc<Machine>,
    entry_pc: u32,
    templates: Vec<Template>,
    footprint: BTreeMap<Location, Value>,
    writes: BTreeMap<Location, Value>,
    output: Vec<Item>,
}
impl Segment {
    pub fn len(&self) -> usize {
        self.templates.len()
    }
    pub fn is_empty(&self) -> bool {
        self.templates.is_empty()
    }
    pub fn footprint(&self) -> &BTreeMap<Location, Value> {
        &self.footprint
    }
    pub fn writes(&self) -> &BTreeMap<Location, Value> {
        &self.writes
    }
    pub fn output(&self) -> &[Item] {
        &self.output
    }
    pub fn templates(&self) -> &[Template] {
        &self.templates
    }
    pub fn entry_pc(&self) -> u32 {
        self.entry_pc
    }
}
impl Vm {
    pub fn new(p: VerifiedProgram, tape: Vec<Item>) -> Result<Self, Error> {
        Ok(Self {
            context: Arc::new(Machine::new(p, tape)?),
        })
    }
    pub fn initial(
        &self,
        registers: Option<Vec<Value>>,
        heap: BTreeMap<u32, Value>,
        fuel: u64,
    ) -> Result<Root, Error> {
        self.import(&self.context.initial(registers, heap, fuel)?)
    }
    pub fn import(&self, s: &State) -> Result<Root, Error> {
        self.context.validate(s)?;
        Ok(Root {
            state: PersistentState::from_state(s).map_err(storage_error)?,
            owner: self.context.clone(),
        })
    }
    fn owned(&self, r: &Root) -> Result<(), Error> {
        if !Arc::ptr_eq(&self.context, &r.owner) {
            return Err(Error::Invariant);
        }
        Ok(())
    }
    pub fn value(&self, r: &Root, l: Location) -> Result<Value, Error> {
        self.owned(r)?;
        let p = self.context.program().program();
        match l {
            Location::Register(i) => r.state.register(i).ok_or(Error::Invariant),
            Location::Heap(i) if i < p.heap.capacity => {
                Ok(heap_value(r.state.heap_cell(i), &p.heap.default))
            }
            Location::Heap(_) => Err(Error::Invariant),
            Location::Cursor => Ok(Value::U64(r.state.cursor())),
        }
    }
    /// Apply a typed simultaneous edit without executing a guest instruction.
    pub fn intervene(&self, r: &Root, edits: &[(Location, Value)]) -> Result<Root, Error> {
        self.owned(r)?;
        if r.status() != Status::Running {
            return Err(Error::Terminal);
        }
        if edits.is_empty() || edits.len() > 65536 {
            return Err(Error::InvalidInitial);
        }
        let mut seen = BTreeSet::new();
        for (l, v) in edits {
            let l = *l;
            if l == Location::Cursor
                || !seen.insert(l)
                || self.value(r, l)?.ty() != v.ty()
                || !v.within_guest_limits()
            {
                return Err(Error::InvalidInitial);
            }
        }
        let p = self.context.program().program();
        let (state, _) = r
            .state
            .patch(
                edits,
                &[],
                p.heap.default.clone(),
                p.heap.capacity,
                PatchMeta {
                    pc: r.pc(),
                    step: r.step(),
                    fuel: r.fuel(),
                    status: r.status(),
                },
            )
            .map_err(storage_error)?;
        Ok(Root {
            state,
            owner: self.context.clone(),
        })
    }
    fn evaluate(&self, r: &Root) -> Result<Template, Error> {
        self.owned(r)?;
        if r.status() != Status::Running {
            return Err(Error::Terminal);
        }
        if r.fuel() == 0 || r.fuel() > MAX_FUEL {
            return Err(Error::Invariant);
        }
        let p = self.context.program().program();
        let instr = p
            .instructions
            .get(r.pc() as usize)
            .ok_or(Error::Invariant)?
            .clone();
        let mut a = Access {
            root: r,
            heap_default: p.heap.default.clone(),
            reads: Vec::new(),
            writes: Vec::new(),
        };
        let mut pc = r.pc() + 1;
        let mut status = Status::Running;
        let mut output = None;
        use Instr::*;
        match instr {
            Nop { .. } => {}
            Const { dst, value } => a.write(dst, value),
            Mov { dst, src } => {
                let v = a.reg(src)?;
                a.write(dst, v);
            }
            Add { .. }
            | Sub { .. }
            | Mul { .. }
            | Div { .. }
            | Rem { .. }
            | And { .. }
            | Or { .. }
            | Xor { .. }
            | Shl { .. }
            | Shr { .. }
            | Eq { .. }
            | Ne { .. }
            | Lt { .. }
            | Le { .. }
            | Gt { .. }
            | Ge { .. } => {
                let (op, dst, lhs, rhs) = guest_ops::decode_binary(&instr)?;
                let x = a.reg(lhs)?;
                let y = a.reg(rhs)?;
                let (write, next_status) = guest_ops::effect(dst, binary(op, x, y)?);
                if let Some((r, v)) = write {
                    a.write(r, v);
                }
                status = next_status;
            }
            Neg { .. } | Not { .. } => {
                let (op, dst, src) = guest_ops::decode_unary(&instr)?;
                let value = a.reg(src)?;
                let (write, next_status) = guest_ops::effect(dst, unary(op, value)?);
                if let Some((r, v)) = write {
                    a.write(r, v);
                }
                status = next_status;
            }
            Select { dst, cond, yes, no } => {
                let c = boolv(a.reg(cond)?)?;
                let y = a.reg(yes)?;
                let n = a.reg(no)?;
                a.write(dst, select_operand(c, y, n));
            }
            Load { dst, index } => {
                let i = u64v(a.reg(index)?)?;
                if let Some(i) = checked_address(i, p.heap.capacity) {
                    let v = a.read(Location::Heap(i))?;
                    a.write(dst, v);
                } else {
                    status = Status::Fault(Fault::Address);
                }
            }
            Store { index, src } => {
                let i = u64v(a.reg(index)?)?;
                let v = a.reg(src)?;
                if let Some(i) = checked_address(i, p.heap.capacity) {
                    ordered_push(&mut a.writes, (Location::Heap(i), v));
                } else {
                    status = Status::Fault(Fault::Address);
                }
            }
            Read { dst, channel } => {
                let cursor = u64v(a.read(Location::Cursor)?)?;
                let item = self.context.tape().get(cursor as usize);
                match tape_selection(
                    item.map(|i| (i.channel, i.value.ty())),
                    (channel, p.channels[channel as usize].ty),
                ) {
                    Err(fault) => status = Status::Fault(fault),
                    Ok(()) => {
                        let i = item.ok_or(Error::Invariant)?;
                        a.write(dst, i.value.clone());
                        record_tape_cursor(cursor, &mut a.writes);
                    }
                }
            }
            Emit { channel, src } => {
                let value = a.reg(src)?;
                if r.output_len() as usize >= MAX_OUTPUT {
                    return Err(Error::Limit);
                }
                output = Some(Item { channel, value });
            }
            Jmp { target } => pc = target,
            Br { cond, yes, no } => pc = select_operand(boolv(a.reg(cond)?)?, yes, no),
            Assert { cond } => {
                status = assertion_status(boolv(a.reg(cond)?)?);
            }
            Halt { .. } => status = Status::Halted,
        }
        pc = metadata::select_pc(r.pc(), pc, status);
        Ok(Template {
            event: Event {
                pc: r.pc(),
                reads: a.reads,
                writes: a.writes,
                emitted: output,
                status,
            },
            next_pc: pc,
            intrinsic: status,
        })
    }
    fn apply(&self, r: &Root, t: &Template) -> Result<(Root, Event), Error> {
        self.owned(r)?;
        if r.status() != Status::Running || r.fuel() == 0 || r.pc() != t.event.pc {
            return Err(Error::Invariant);
        }
        let (step, fuel, status) = metadata::advance(r.step(), r.fuel(), t.intrinsic)?;
        let p = self.context.program().program();
        let (state, _) = r
            .state
            .patch(
                &t.event.writes,
                t.event.emitted.as_slice(),
                p.heap.default.clone(),
                p.heap.capacity,
                PatchMeta {
                    pc: t.next_pc,
                    step,
                    fuel,
                    status,
                },
            )
            .map_err(storage_error)?;
        let mut event = t.event.clone();
        event.status = status;
        Ok((
            Root {
                state,
                owner: self.context.clone(),
            },
            event,
        ))
    }
    pub fn step(&self, r: &Root) -> Result<(Root, Event), Error> {
        let t = self.evaluate(r)?;
        self.apply(r, &t)
    }
    /// Record at most cap guest instructions. Caller caps at intervention boundaries.
    pub fn record(&self, r: &Root, cap: usize) -> Result<(Root, Segment), Error> {
        self.owned(r)?;
        if r.status() != Status::Running {
            return Err(Error::Terminal);
        }
        if !replay_record_cap(cap, MAX_SEGMENT) {
            return Err(Error::Limit);
        }
        let (state, templates) = replay_record_walk(
            r.clone(),
            cap,
            |state| state.status() == Status::Running,
            |state| {
                let t = self.evaluate(state)?;
                let next = self.apply(state, &t)?.0;
                Ok::<_, Error>((next, t))
            },
        )?;
        let mut segment = Segment {
            owner: self.context.clone(),
            entry_pc: r.pc(),
            templates,
            footprint: BTreeMap::new(),
            writes: BTreeMap::new(),
            output: Vec::new(),
        };
        for t in &segment.templates {
            replay_record_effects(
                &mut segment.footprint,
                &mut segment.writes,
                &t.event.reads,
                &t.event.writes,
            );
            if let Some(i) = &t.event.emitted {
                segment.output.push(i.clone());
            }
        }
        Ok((state, segment))
    }
    /// Exact preconditions for replay; no hash-only equality and no crossing an edit.
    pub fn matches(&self, r: &Root, s: &Segment, distance: usize) -> Result<bool, Error> {
        self.owned(r)?;
        if !replay_bounds(
            (
                Arc::ptr_eq(&self.context, &s.owner),
                r.status(),
                r.pc(),
                r.fuel(),
                r.output_len() as usize,
            ),
            (s.entry_pc, s.len(), s.output.len()),
            distance,
            MAX_OUTPUT,
        ) {
            return Ok(false);
        }
        // Fast conservative guard. Near the cap, compute the exact per-instruction
        // logical payload delta, including overwrites and sparse default deletion.
        // This is necessary even for expanding a segment on its original root.
        if self.context.program().program().format == janus_ir::EXACT_VERSION {
            let added = s
                .templates
                .iter()
                .flat_map(|t| {
                    t.event
                        .writes
                        .iter()
                        .map(|(_, v)| v.dynamic_bytes())
                        .chain(t.event.emitted.iter().map(|i| i.value.dynamic_bytes()))
                })
                .try_fold(0usize, usize::checked_add)
                .ok_or(Error::Limit)?;
            if !replay_budget_fits(r.state.dynamic_bytes(), added, 32 * 1024 * 1024) {
                let mut sizes = BTreeMap::new();
                let mut costs = Vec::new();
                let default = &self.context.program().program().heap.default;
                for t in &s.templates {
                    for (l, v) in &t.event.writes {
                        sizes.entry(*l).or_insert_with(|| match *l {
                            Location::Register(i) => {
                                r.state.register(i).map_or(0, |v| v.dynamic_bytes())
                            }
                            Location::Heap(i) => {
                                r.state.heap_cell(i).map_or(0, |v| v.dynamic_bytes())
                            }
                            Location::Cursor => 0,
                        });
                        let is_heap = matches!(l, Location::Heap(_));
                        let new = replay_heap_payload(
                            is_heap,
                            is_heap && v == default,
                            v.dynamic_bytes(),
                        );
                        costs.push((Some(*l), new, false));
                    }
                    if let Some(item) = &t.event.emitted {
                        costs.push((None, item.value.dynamic_bytes(), false));
                    }
                    costs.push((None, 0, true));
                }
                if !replay_exact_payloads(r.state.dynamic_bytes(), sizes, &costs, 32 * 1024 * 1024)?
                {
                    return Ok(false);
                }
            }
        }
        for (&l, v) in &s.footprint {
            if self.value(r, l)? != *v {
                return Ok(false);
            }
        }
        Ok(true)
    }
    /// Apply only the final write map and relative output; no intermediate evaluation.
    pub fn apply_final(&self, r: &Root, s: &Segment, distance: usize) -> Result<Root, Error> {
        if !self.matches(r, s, distance)? {
            return Err(Error::Invariant);
        }
        let last = s.templates.last().ok_or(Error::Invariant)?;
        let (step, fuel, status) =
            replay_final_metadata(r.step(), r.fuel(), s.len() as u64, last.intrinsic)?;
        let p = self.context.program().program();
        let writes: Vec<_> = s.writes.iter().map(|(&l, v)| (l, v.clone())).collect();
        let (state, _) = r
            .state
            .patch(
                &writes,
                &s.output,
                p.heap.default.clone(),
                p.heap.capacity,
                PatchMeta {
                    pc: last.next_pc,
                    step,
                    fuel,
                    status,
                },
            )
            .map_err(storage_error)?;
        Ok(Root {
            state,
            owner: self.context.clone(),
        })
    }
    /// Independently audit an admitted segment against fresh reference execution.
    /// This is a diagnostic oracle, not the optimized replay path or a formal proof.
    pub fn audit_replay(&self, r: &Root, s: &Segment, distance: usize) -> Result<(), Error> {
        let entry = r.snapshot();
        let final_root = self.apply_final(r, s, distance)?;
        let expanded = self.expand(r, s, distance)?;
        if expanded.len() != s.len() {
            return Err(Error::Invariant);
        }
        let mut reference = entry.clone();
        let mut fresh = r.clone();
        for (root, event) in &expanded {
            let (next_reference, reference_event) = self.context.step(&reference)?;
            let (next_fresh, fresh_event) = self.step(&fresh)?;
            if root.snapshot() != next_reference
                || next_fresh.snapshot() != next_reference
                || *event != reference_event
                || fresh_event != reference_event
            {
                return Err(Error::Invariant);
            }
            reference = next_reference;
            fresh = next_fresh;
        }
        if final_root.snapshot() != reference || r.snapshot() != entry {
            return Err(Error::Invariant);
        }
        Ok(())
    }

    /// Expand a trusted in-memory template using relative effects, without evaluating opcodes.
    /// No source-branch old values or absolute output indices are retained.
    pub fn expand(
        &self,
        r: &Root,
        s: &Segment,
        distance: usize,
    ) -> Result<Vec<(Root, Event)>, Error> {
        if !self.matches(r, s, distance)? {
            return Err(Error::Invariant);
        }
        replay_expand_fold(r.clone(), &s.templates, |state, template| {
            self.apply(state, template)
        })
    }
}

#[cfg(test)]
mod replay_core_tests {
    use super::*;

    // Exercise actual recorder, eligibility, persistent patch, optimized
    // expansion, fresh VM and independent reference at every admitted prefix.
    #[test]
    fn replay_end_to_end_opcode_and_alternate_root_matrix() {
        use janus_ir::assembly;

        let preamble = ".reg a i64\n.reg b i64\n.reg dst i64\n.reg flag bool\n.reg idx u64\n.reg spare i64\n.heap i64 4 0\n.channel x i64\n";
        let programs = [
            "nop",
            "const dst, 9",
            "mov dst, a",
            "add dst, a, b",
            "sub dst, a, b",
            "mul dst, a, b",
            "div dst, a, b",
            "rem dst, a, b",
            "neg dst, a",
            "and dst, a, b",
            "or dst, a, b",
            "xor dst, a, b",
            "not dst, a",
            "shl dst, a, idx",
            "shr dst, a, idx",
            "eq flag, a, b",
            "ne flag, a, b",
            "lt flag, a, b",
            "le flag, a, b",
            "gt flag, a, b",
            "ge flag, a, b",
            "select dst, flag, a, b",
            "load dst, idx",
            "store idx, a",
            "read dst, x",
            "emit x, a",
            "jmp end",
            "br flag, end, other\nother:\nnop",
            "assert flag",
            "halt",
            "store idx, a\nload dst, idx\nconst a, 0\nstore idx, a\nload dst, idx\nemit x, dst",
        ];
        for code in programs {
            let source = format!("{preamble}{code}\nend:\nhalt");
            let vm = Vm::new(
                assembly::compile(&source).unwrap(),
                vec![Item {
                    channel: 0,
                    value: Value::I64(13),
                }],
            )
            .unwrap();
            for a in [i64::MIN, -1, 0, 7, i64::MAX] {
                for b in [0, 1, -1] {
                    for idx in [0, 3, 64] {
                        let registers = vec![
                            Value::I64(a),
                            Value::I64(b),
                            Value::I64(0),
                            Value::Bool(a != 0),
                            Value::U64(idx),
                            Value::I64(0),
                        ];
                        let root = vm
                            .initial(Some(registers), BTreeMap::from([(0, Value::I64(5))]), 16)
                            .unwrap();
                        let alternate = vm
                            .intervene(&root, &[(Location::Register(5), Value::I64(91))])
                            .unwrap();
                        for cap in [1, 2, 8] {
                            let (_, segment) = vm.record(&root, cap).unwrap();
                            assert!(vm.matches(&alternate, &segment, cap).unwrap());
                            vm.audit_replay(&root, &segment, cap).unwrap();
                            vm.audit_replay(&alternate, &segment, cap).unwrap();
                            let replayed = vm.apply_final(&alternate, &segment, cap).unwrap();
                            assert_eq!(replayed.snapshot().registers[5], Value::I64(91));
                            assert!(!vm.matches(&alternate, &segment, segment.len() - 1).unwrap());
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn replay_end_to_end_exact_arithmetic_and_tape_faults() {
        use janus_ir::assembly;

        for (ty, a, b) in [
            ("bigint", "123456789012345678901234567890", "3"),
            ("rational", "17/3", "2/5"),
        ] {
            let source = format!(
                ".reg a {ty}\n.reg b {ty}\n.reg c {ty}\n.reg spare {ty}\n.heap {ty} 1 {zero}\n.channel x {ty}\nconst a, {a}\nconst b, {b}\nadd c, a, b\nmul c, c, b\ndiv c, c, b\nneg c, c\nemit x, c\nhalt",
                zero = if ty == "bigint" { "0" } else { "0/1" }
            );
            let vm = Vm::new(assembly::compile(&source).unwrap(), vec![]).unwrap();
            let root = vm.initial(None, BTreeMap::new(), 16).unwrap();
            for cap in 1..=8 {
                let (_, segment) = vm.record(&root, cap).unwrap();
                vm.audit_replay(&root, &segment, cap).unwrap();
            }
        }
        let source = ".reg a i64\n.heap i64 0 0\n.channel x i64\n.channel y i64\nread a, x\nhalt";
        for tape in [
            vec![],
            vec![Item {
                channel: 1,
                value: Value::I64(42),
            }],
        ] {
            let vm = Vm::new(assembly::compile(source).unwrap(), tape).unwrap();
            let root = vm.initial(None, BTreeMap::new(), 2).unwrap();
            let (_, segment) = vm.record(&root, 2).unwrap();
            vm.audit_replay(&root, &segment, 2).unwrap();
        }
    }

    #[test]
    fn oversized_exact_imports_reject_consistently() {
        use janus_ir::assembly;

        let vm = Vm::new(
            assembly::compile(".reg a bigint\n.reg b bigint\n.heap bigint 1 0\nmov b, a\nhalt")
                .unwrap(),
            vec![],
        )
        .unwrap();
        let initial = vm.initial(None, BTreeMap::new(), 4).unwrap().snapshot();
        let oversized = Value::Bigint(
            exact::Int::parse(
                &"9".repeat(20_000),
                exact::Limits {
                    max_bits: 131_072,
                    max_work: u64::MAX,
                },
            )
            .unwrap(),
        );
        assert!(!oversized.within_guest_limits());
        let mut bad_register = initial.clone();
        bad_register.registers[0] = oversized.clone();
        assert_eq!(vm.context.validate(&bad_register), Err(Error::Invariant));
        assert_eq!(vm.context.step(&bad_register), Err(Error::Invariant));
        assert!(matches!(vm.import(&bad_register), Err(Error::Invariant)));
        let mut bad_heap = initial;
        bad_heap.heap.insert(0, oversized);
        assert_eq!(vm.context.validate(&bad_heap), Err(Error::Invariant));
        assert_eq!(vm.context.step(&bad_heap), Err(Error::Invariant));
        assert!(matches!(vm.import(&bad_heap), Err(Error::Invariant)));
    }

    #[test]
    fn exact_replay_costs_preserve_first_rejection_and_overwrites() {
        let sizes = BTreeMap::from([(0u32, 3usize)]);
        let costs = [
            (Some(0), 8, false),
            (None, 0, true),
            (Some(0), 1, false),
            (None, 0, true),
        ];
        assert_eq!(
            replay_exact_payloads(3, sizes.clone(), &costs, 7),
            Ok(false)
        );
        assert_eq!(replay_exact_payloads(3, sizes.clone(), &costs, 8), Ok(true));
        assert_eq!(
            replay_exact_payloads(3, sizes, &[(Some(1), 0, false)], 8),
            Err(Error::Invariant)
        );
        assert_eq!(
            replay_exact_payloads(
                usize::MAX,
                BTreeMap::<u32, usize>::new(),
                &[(None, 1, false)],
                8
            ),
            Err(Error::Limit)
        );
    }

    #[test]
    fn replay_expansion_order_and_first_error() {
        let trace = replay_expand_fold(0i32, &[2, 4, 8], |state, amount| {
            Ok::<_, ()>((*state + *amount, *amount))
        })
        .unwrap();
        assert_eq!(trace, vec![(2, 2), (6, 4), (14, 8)]);
        let rejected = replay_expand_fold(0i32, &[2, -1, 8], |state, amount| {
            if *amount < 0 {
                Err(*amount)
            } else {
                Ok((*state + *amount, *amount))
            }
        });
        assert_eq!(rejected, Err(-1));
        assert!(replay_budget_fits(5, 6, 11));
        assert!(!replay_budget_fits(5, 6, 10));
        assert!(!replay_budget_fits(usize::MAX, 1, usize::MAX));
    }

    #[test]
    fn recorder_keeps_entry_reads_and_last_writes() {
        let mut footprint = BTreeMap::new();
        let mut writes = BTreeMap::new();
        replay_record_effects(
            &mut footprint,
            &mut writes,
            &[(0, 10), (0, 10), (1, 20)],
            &[(0, 11), (0, 12), (2, 30)],
        );
        replay_record_effects(
            &mut footprint,
            &mut writes,
            &[(0, 12), (2, 30), (3, 40)],
            &[(2, 31), (3, 41)],
        );
        assert_eq!(footprint, BTreeMap::from([(0, 10), (1, 20), (3, 40)]));
        assert_eq!(writes, BTreeMap::from([(0, 12), (2, 31), (3, 41)]));
    }

    #[test]
    fn external_reads_record_only_first_pre_write_observation() {
        let mut recorded = false;
        let mut written = false;
        assert!(replay_external_read(written, recorded));
        recorded = true;
        assert!(!replay_external_read(written, recorded));
        written = true;
        assert!(!replay_external_read(written, recorded));
        assert!(!replay_external_read(written, false));
    }

    #[test]
    fn replay_bounds_reject_crossing_and_overflow() {
        let root = (true, Status::Running, 7, 4, 2);
        let segment = (7, 4, 3);
        assert!(replay_bounds(root, segment, 4, 5));
        assert!(!replay_bounds(root, segment, 3, 5));
        assert!(!replay_bounds(root, segment, 4, 4));
        assert!(!replay_bounds((false, root.1, 7, 4, 2), segment, 4, 5));
        assert!(!replay_bounds(
            (true, Status::Halted, 7, 4, 2),
            segment,
            4,
            5
        ));
        assert!(!replay_bounds(root, (8, 4, 3), 4, 5));
        assert!(!replay_bounds(root, (7, 0, 0), 4, 5));
        assert!(!replay_bounds(root, (7, 5, 0), 5, 5));
        assert!(!replay_bounds(
            (true, Status::Running, 7, 4, usize::MAX),
            segment,
            4,
            usize::MAX,
        ));
    }

    #[test]
    fn relative_final_metadata_matches_individual_advances() {
        for length in 1..=16 {
            for fuel in length..=20 {
                for intrinsic in [
                    Status::Running,
                    Status::Halted,
                    Status::AssertFailed,
                    Status::Fault(Fault::Address),
                ] {
                    let mut sequential = (100, fuel, Status::Running);
                    for i in 1..=length {
                        sequential = metadata::advance(
                            sequential.0,
                            sequential.1,
                            if i == length {
                                intrinsic
                            } else {
                                Status::Running
                            },
                        )
                        .unwrap();
                    }
                    assert_eq!(
                        replay_final_metadata(100, fuel, length, intrinsic),
                        Ok(sequential)
                    );
                }
            }
        }
        assert_eq!(
            replay_final_metadata(u64::MAX, 1, 1, Status::Running),
            Err(Error::Limit)
        );
        assert_eq!(
            replay_final_metadata(0, 0, 1, Status::Running),
            Err(Error::Invariant)
        );
    }

    #[test]
    fn sparse_payload_replacement_is_checked() {
        assert_eq!(replay_heap_payload(true, true, 10), 0);
        assert_eq!(replay_heap_payload(false, true, 10), 10);
        assert_eq!(replay_payload_delta(100, 30, 20), Ok(90));
        assert_eq!(replay_payload_delta(100, 30, 0), Ok(70));
        assert_eq!(replay_payload_delta(1, 2, 0), Err(Error::Invariant));
        assert_eq!(
            replay_payload_delta(usize::MAX, 0, 1),
            Err(Error::Invariant)
        );
    }
}

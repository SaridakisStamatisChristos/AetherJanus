#![forbid(unsafe_code)]
//! Optimized interpreter, reuse engine, causality analysis and inverse search.
//!
//! [`Vm`] evaluates every opcode with its own dispatch and arithmetic,
//! independently of `janus-ref`, and steps directly on persistent roots. The
//! reference [`janus_ref::Machine`] is used only to hold the program context
//! and to validate imported snapshots, so the two interpreters can be compared
//! against each other.
//!
//! - [`reuse`]: Verified Footprint Reuse (VFR). Records which locations a
//!   segment read and wrote, and replays the segment on another root only
//!   after checking that every read location holds the same values.
//! - [`causality`]: which earlier writes and interventions an observed value
//!   depends on, checked against reference transitions.
//! - [`inverse`] and [`search`]: find the cheapest set of interventions that
//!   reaches a goal, with deterministic parallel search.
//! - [`certificates`]: emit evidence for those results, which `janus-cert`
//!   checks without trusting this crate.
//! - [`symbolic`]: bit-vector encodings for bounded symbolic checks.
pub mod causality;
pub mod certificates;
pub mod inverse;
pub mod reuse;
pub mod search;
pub mod symbolic;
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
#[derive(Clone, Copy)]
enum Arithmetic {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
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
fn arithmetic(op: Arithmetic, a: Value, b: Value) -> Result<Result<Value, Fault>, Error> {
    // Widened arithmetic, rather than the reference checked-op dispatch.
    use Arithmetic::*;
    Ok(match (a, b) {
        (Value::I64(a), Value::I64(b)) => {
            if matches!(op, Div | Rem) && b == 0 {
                Err(Fault::DivideByZero)
            } else if matches!(op, Div | Rem) && a == i64::MIN && b == -1 {
                Err(Fault::Overflow)
            } else {
                let (a, b) = (i128::from(a), i128::from(b));
                let v = match op {
                    Add => a + b,
                    Sub => a - b,
                    Mul => a * b,
                    Div => a / b,
                    Rem => a % b,
                };
                i64::try_from(v)
                    .map(Value::I64)
                    .map_err(|_| Fault::Overflow)
            }
        }
        (Value::U64(a), Value::U64(b)) => {
            if matches!(op, Div | Rem) && b == 0 {
                Err(Fault::DivideByZero)
            } else if matches!(op, Sub) && a < b {
                Err(Fault::Overflow)
            } else {
                let (a, b) = (u128::from(a), u128::from(b));
                let v = match op {
                    Add => a + b,
                    Sub => a - b,
                    Mul => a * b,
                    Div => a / b,
                    Rem => a % b,
                };
                u64::try_from(v)
                    .map(Value::U64)
                    .map_err(|_| Fault::Overflow)
            }
        }
        (Value::Bigint(a), Value::Bigint(b)) => {
            return exact_result(a.binary(&b, exact_op(op), EXACT_LIMITS), Value::Bigint)
        }
        (Value::Rational(a), Value::Rational(b)) => {
            return exact_result(
                a.binary(&b, exact_op(op), exact::Path::Reduced, EXACT_LIMITS),
                Value::Rational,
            )
        }
        _ => return Err(Error::Invariant),
    })
}
#[derive(Clone, Copy)]
enum Bit {
    And,
    Or,
    Xor,
}
fn bit(op: Bit, a: Value, b: Value) -> Result<Value, Error> {
    macro_rules! apply {
        ($a:expr,$b:expr) => {
            match op {
                Bit::And => $a & $b,
                Bit::Or => $a | $b,
                Bit::Xor => $a ^ $b,
            }
        };
    }
    Ok(match (a, b) {
        (Value::Bool(a), Value::Bool(b)) => Value::Bool(apply!(a, b)),
        (Value::I64(a), Value::I64(b)) => Value::I64(apply!(a, b)),
        (Value::U64(a), Value::U64(b)) => Value::U64(apply!(a, b)),
        _ => return Err(Error::Invariant),
    })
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
            Location::Heap(i) => self
                .root
                .state
                .heap_cell(i)
                .unwrap_or_else(|| self.heap_default.clone()),
            Location::Cursor => Value::U64(self.root.state.cursor()),
        };
        self.reads.push((l, v.clone()));
        Ok(v)
    }
    fn reg(&mut self, i: u32) -> Result<Value, Error> {
        self.read(Location::Register(i))
    }
    fn write(&mut self, i: u32, v: Value) {
        self.writes.push((Location::Register(i), v));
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
    /// Creates an optimized interpreter for a program and input tape.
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
    /// Validates a full state with the reference checks and converts it into
    /// a persistent root owned by this VM. Roots from another VM are rejected.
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
            Location::Heap(i) if i < p.heap.capacity => Ok(r
                .state
                .heap_cell(i)
                .unwrap_or_else(|| p.heap.default.clone())),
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
            Add { dst, lhs, rhs }
            | Sub { dst, lhs, rhs }
            | Mul { dst, lhs, rhs }
            | Div { dst, lhs, rhs }
            | Rem { dst, lhs, rhs } => {
                let x = a.reg(lhs)?;
                let y = a.reg(rhs)?;
                let op = match instr {
                    Add { .. } => Arithmetic::Add,
                    Sub { .. } => Arithmetic::Sub,
                    Mul { .. } => Arithmetic::Mul,
                    Div { .. } => Arithmetic::Div,
                    _ => Arithmetic::Rem,
                };
                match arithmetic(op, x, y)? {
                    Ok(v) => a.write(dst, v),
                    Err(f) => status = Status::Fault(f),
                }
            }
            Neg { dst, src } => match a.reg(src)? {
                Value::I64(x) if x == i64::MIN => status = Status::Fault(Fault::Overflow),
                Value::I64(x) => a.write(dst, Value::I64(-x)),
                Value::Bigint(x) => a.write(
                    dst,
                    Value::Bigint(x.neg(EXACT_LIMITS).map_err(exact_error)?),
                ),
                Value::Rational(x) => a.write(
                    dst,
                    Value::Rational(x.neg(EXACT_LIMITS).map_err(exact_error)?),
                ),
                _ => return Err(Error::Invariant),
            },
            And { dst, lhs, rhs } | Or { dst, lhs, rhs } | Xor { dst, lhs, rhs } => {
                let x = a.reg(lhs)?;
                let y = a.reg(rhs)?;
                let op = match instr {
                    And { .. } => Bit::And,
                    Or { .. } => Bit::Or,
                    _ => Bit::Xor,
                };
                a.write(dst, bit(op, x, y)?);
            }
            Not { dst, src } => {
                let v = match a.reg(src)? {
                    Value::Bool(x) => Value::Bool(!x),
                    Value::I64(x) => Value::I64(!x),
                    Value::U64(x) => Value::U64(!x),
                    _ => return Err(Error::Invariant),
                };
                a.write(dst, v);
            }
            Shl { dst, value, count } | Shr { dst, value, count } => {
                let v = a.reg(value)?;
                let n = u64v(a.reg(count)?)?;
                if n >= 64 {
                    status = Status::Fault(Fault::InvalidShift);
                } else {
                    let left = matches!(instr, Shl { .. });
                    let v = match v {
                        Value::I64(x) => Value::I64(if left {
                            ((x as u64) << n) as i64
                        } else {
                            x >> n
                        }),
                        Value::U64(x) => Value::U64(if left { x << n } else { x >> n }),
                        _ => return Err(Error::Invariant),
                    };
                    a.write(dst, v);
                }
            }
            Eq { dst, lhs, rhs }
            | Ne { dst, lhs, rhs }
            | Lt { dst, lhs, rhs }
            | Le { dst, lhs, rhs }
            | Gt { dst, lhs, rhs }
            | Ge { dst, lhs, rhs } => {
                let x = a.reg(lhs)?;
                let y = a.reg(rhs)?;
                let o = ordering(x, y)?;
                use std::cmp::Ordering::{Equal, Greater, Less};
                let yes = match instr {
                    Eq { .. } => o == Equal,
                    Ne { .. } => o != Equal,
                    Lt { .. } => o == Less,
                    Le { .. } => o != Greater,
                    Gt { .. } => o == Greater,
                    _ => o != Less,
                };
                a.write(dst, Value::Bool(yes));
            }
            Select { dst, cond, yes, no } => {
                let c = boolv(a.reg(cond)?)?;
                let y = a.reg(yes)?;
                let n = a.reg(no)?;
                a.write(dst, if c { y } else { n });
            }
            Load { dst, index } => {
                let i = u64v(a.reg(index)?)?;
                if i >= u64::from(p.heap.capacity) {
                    status = Status::Fault(Fault::Address);
                } else {
                    let v = a.read(Location::Heap(i as u32))?;
                    a.write(dst, v);
                }
            }
            Store { index, src } => {
                let i = u64v(a.reg(index)?)?;
                let v = a.reg(src)?;
                if i >= u64::from(p.heap.capacity) {
                    status = Status::Fault(Fault::Address);
                } else {
                    a.writes.push((Location::Heap(i as u32), v));
                }
            }
            Read { dst, channel } => {
                let cursor = u64v(a.read(Location::Cursor)?)?;
                match self.context.tape().get(cursor as usize) {
                    None => status = Status::Fault(Fault::TapeExhausted),
                    Some(i)
                        if i.channel != channel
                            || i.value.ty() != p.channels[channel as usize].ty =>
                    {
                        status = Status::Fault(Fault::TapeMismatch)
                    }
                    Some(i) => {
                        a.write(dst, i.value.clone());
                        a.writes.push((Location::Cursor, Value::U64(cursor + 1)));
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
            Br { cond, yes, no } => pc = if boolv(a.reg(cond)?)? { yes } else { no },
            Assert { cond } => {
                if !boolv(a.reg(cond)?)? {
                    status = Status::AssertFailed;
                }
            }
            Halt { .. } => status = Status::Halted,
        }
        if status != Status::Running {
            pc = r.pc();
        }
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
        let next = self.advance_root(r, t)?;
        let mut event = t.event.clone();
        event.status = next.status();
        Ok((next, event))
    }
    /// The successor root alone, for callers that do not need the event.
    fn advance_root(&self, r: &Root, t: &Template) -> Result<Root, Error> {
        self.owned(r)?;
        if r.status() != Status::Running || r.fuel() == 0 || r.pc() != t.event.pc {
            return Err(Error::Invariant);
        }
        let fuel = r.fuel() - 1;
        let step = r.step().checked_add(1).ok_or(Error::Limit)?;
        let status = if t.intrinsic == Status::Running && fuel == 0 {
            Status::FuelExhausted
        } else {
            t.intrinsic
        };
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
        Ok(Root {
            state,
            owner: self.context.clone(),
        })
    }
    /// One guest transition using this crate's own evaluator. Must produce the
    /// same state and event as `janus_ref::Machine::step`.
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
        if cap == 0 || cap > MAX_SEGMENT {
            return Err(Error::Limit);
        }
        let mut state = r.clone();
        let mut segment = Segment {
            owner: self.context.clone(),
            entry_pc: r.pc(),
            templates: Vec::new(),
            footprint: BTreeMap::new(),
            writes: BTreeMap::new(),
            output: Vec::new(),
        };
        while segment.len() < cap && state.status() == Status::Running {
            let t = self.evaluate(&state)?;
            for (l, v) in &t.event.reads {
                if !segment.writes.contains_key(l) {
                    segment.footprint.entry(*l).or_insert_with(|| v.clone());
                }
            }
            for (l, v) in &t.event.writes {
                segment.writes.insert(*l, v.clone());
            }
            if let Some(i) = &t.event.emitted {
                segment.output.push(i.clone());
            }
            state = self.advance_root(&state, &t)?;
            segment.templates.push(t);
        }
        Ok((state, segment))
    }
    /// Exact preconditions for replay; no hash-only equality and no crossing an edit.
    pub fn matches(&self, r: &Root, s: &Segment, distance: usize) -> Result<bool, Error> {
        self.owned(r)?;
        if !Arc::ptr_eq(&self.context, &s.owner)
            || r.status() != Status::Running
            || r.pc() != s.entry_pc
            || s.is_empty()
            || s.len() > distance
            || s.len() as u64 > r.fuel()
        {
            return Ok(false);
        }
        if r.output_len() as usize + s.output.len() > MAX_OUTPUT {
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
            if r.state
                .dynamic_bytes()
                .checked_add(added)
                .is_none_or(|n| n > 32 * 1024 * 1024)
            {
                let mut bytes = r.state.dynamic_bytes();
                let mut sizes = BTreeMap::new();
                let default = &self.context.program().program().heap.default;
                for t in &s.templates {
                    for (l, v) in &t.event.writes {
                        let old = *sizes.entry(*l).or_insert_with(|| match *l {
                            Location::Register(i) => {
                                r.state.register(i).map_or(0, |v| v.dynamic_bytes())
                            }
                            Location::Heap(i) => {
                                r.state.heap_cell(i).map_or(0, |v| v.dynamic_bytes())
                            }
                            Location::Cursor => 0,
                        });
                        let new = if matches!(l, Location::Heap(_)) && v == default {
                            0
                        } else {
                            v.dynamic_bytes()
                        };
                        bytes = bytes
                            .checked_sub(old)
                            .and_then(|n| n.checked_add(new))
                            .ok_or(Error::Invariant)?;
                        sizes.insert(*l, new);
                    }
                    if let Some(item) = &t.event.emitted {
                        bytes = bytes
                            .checked_add(item.value.dynamic_bytes())
                            .ok_or(Error::Limit)?;
                    }
                    if bytes > 32 * 1024 * 1024 {
                        return Ok(false);
                    }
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
        let fuel = r.fuel() - s.len() as u64;
        let step = r.step().checked_add(s.len() as u64).ok_or(Error::Limit)?;
        let status = if last.intrinsic == Status::Running && fuel == 0 {
            Status::FuelExhausted
        } else {
            last.intrinsic
        };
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
        let mut out = Vec::with_capacity(s.len());
        let mut state = r.clone();
        for t in &s.templates {
            let (n, e) = self.apply(&state, t)?;
            out.push((n.clone(), e));
            state = n;
        }
        Ok(out)
    }
}

#![forbid(unsafe_code)]
//! Reference interpreter: the executable definition of guest semantics.
//!
//! [`Machine`] binds a verified program to an input tape. [`Machine::initial`]
//! builds a starting [`State`], [`Machine::step`] performs exactly one guest
//! transition and returns the next state with its observable [`Event`], and
//! [`Machine::run`] steps until the machine stops. Faults (overflow, division
//! by zero, bad addresses, empty tape, assertion failure, fuel exhaustion) are
//! guest outcomes recorded in [`Status`]; they are not Rust errors. An [`Error`]
//! means the host rejected the request, for example an invalid or foreign
//! state ([`Machine::validate`]) or a resource limit.
//!
//! This crate is deliberately simple and is the oracle the optimized VM, the
//! histories and the certificate checker are all compared against.
use janus_ir::decode::{DecodeError, Reader};
use janus_ir::{exact, sha256, Instr, Value, VerifiedProgram, EXACT_LIMITS, EXACT_VERSION};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

pub const MAX_FUEL: u64 = 1_000_000;
pub const MAX_TAPE: usize = 1_000_000;
pub const MAX_OUTPUT: usize = 100_000;
// Conservative logical snapshot allowance; not an RSS guarantee.
pub const HISTORY_BYTES: usize = 256 * 1024 * 1024;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum Fault {
    Overflow,
    DivideByZero,
    InvalidShift,
    Address,
    TapeExhausted,
    TapeMismatch,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum Status {
    Running,
    Halted,
    Fault(Fault),
    AssertFailed,
    FuelExhausted,
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Item {
    pub channel: u32,
    pub value: Value,
}
/// Detached snapshot DTO. Editing this value cannot mutate a retained history.
/// Use StateView and the checked Machine operations for controlled execution.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct State {
    program_digest: [u8; 32],
    tape_digest: [u8; 32],
    pub pc: u32,
    pub registers: Vec<Value>,
    pub heap: BTreeMap<u32, Value>,
    pub cursor: u64,
    pub output: Vec<Item>,
    pub step: u64,
    pub fuel: u64,
    pub status: Status,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Error {
    InvalidInitial,
    Limit,
    Invariant,
    Terminal,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
pub enum Location {
    Register(u32),
    Heap(u32),
    Cursor,
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct Event {
    pub pc: u32,
    pub reads: Vec<(Location, Value)>,
    pub writes: Vec<(Location, Value)>,
    pub emitted: Option<Item>,
    pub status: Status,
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct Trace {
    pub states: Vec<State>,
    pub events: Vec<Event>,
}

/// Owned, read-only snapshot. An exported State is a detached DTO, not a live handle.
/// ```compile_fail
/// use janus_ref::StateView;
/// fn forbidden(mut view: StateView) { view.fuel = 100; }
/// ```
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StateView(State);
impl StateView {
    pub fn snapshot(&self) -> State {
        self.0.clone()
    }
}
impl std::ops::Deref for StateView {
    type Target = State;
    fn deref(&self) -> &State {
        &self.0
    }
}
impl Trace {
    pub fn view(&self, index: usize) -> Option<StateView> {
        self.states.get(index).cloned().map(StateView)
    }
}

pub struct Machine {
    program: VerifiedProgram,
    tape: Vec<Item>,
    tape_digest: [u8; 32],
}
impl Machine {
    /// Binds a verified program to an input tape. Fails with `Error::Limit` if
    /// the tape is too long or holds values beyond the guest limits.
    pub fn new(program: VerifiedProgram, tape: Vec<Item>) -> Result<Self, Error> {
        if tape.len() > MAX_TAPE
            || tape.iter().any(|t| !t.value.within_guest_limits())
            || tape.iter().map(|t| t.value.dynamic_bytes()).sum::<usize>() > HISTORY_BYTES
        {
            return Err(Error::Limit);
        }
        if program.program().format != EXACT_VERSION && tape.iter().any(|t| t.value.ty().is_exact())
        {
            return Err(Error::InvalidInitial);
        }
        let bytes = encode_tape(&tape);
        if bytes.len() > janus_ir::decode::MAX_BINARY {
            return Err(Error::Limit);
        }
        Ok(Self {
            program,
            tape,
            tape_digest: sha256(&bytes),
        })
    }
    pub fn program(&self) -> &VerifiedProgram {
        &self.program
    }
    pub fn tape(&self) -> &[Item] {
        &self.tape
    }
    /// Starting state with the given registers (zero values if `None`), sparse
    /// heap and fuel. The inputs are type- and limit-checked.
    pub fn initial(
        &self,
        registers: Option<Vec<Value>>,
        mut heap: BTreeMap<u32, Value>,
        fuel: u64,
    ) -> Result<State, Error> {
        let p = self.program.program();
        if fuel > MAX_FUEL {
            return Err(Error::Limit);
        }
        let registers = registers.unwrap_or_else(|| p.registers.iter().map(|t| t.zero()).collect());
        if registers.len() != p.registers.len()
            || registers
                .iter()
                .zip(&p.registers)
                .any(|(v, t)| v.ty() != *t || !v.within_guest_limits())
            || heap.iter().any(|(k, v)| {
                *k >= p.heap.capacity || v.ty() != p.heap.ty || !v.within_guest_limits()
            })
        {
            return Err(Error::InvalidInitial);
        }
        heap.retain(|_, v| *v != p.heap.default);
        let state = State {
            program_digest: self.program.digest(),
            tape_digest: self.tape_digest,
            pc: 0,
            registers,
            heap,
            cursor: 0,
            output: vec![],
            step: 0,
            fuel,
            status: if fuel == 0 {
                Status::FuelExhausted
            } else {
                Status::Running
            },
        };
        self.validate(&state)?;
        Ok(state)
    }
    /// Initialize a controlled execution root.
    pub fn start(
        &self,
        registers: Option<Vec<Value>>,
        heap: BTreeMap<u32, Value>,
        fuel: u64,
    ) -> Result<StateView, Error> {
        self.initial(registers, heap, fuel).map(StateView)
    }
    /// Explicitly import a detached snapshot as a new checked execution root.
    /// This validates its structure, not its historical reachability.
    pub fn import_view(&self, s: State) -> Result<StateView, Error> {
        self.validate(&s)?;
        Ok(StateView(s))
    }
    pub fn advance(&self, s: &StateView) -> Result<(StateView, Event), Error> {
        let (n, e) = self.step(s)?;
        Ok((StateView(n), e))
    }
    pub fn edit_view(
        &self,
        s: &StateView,
        edits: &[(Location, Value)],
    ) -> Result<StateView, Error> {
        self.intervene(s, edits).map(StateView)
    }
    /// Checks that `s` belongs to this program and tape and is well formed:
    /// types, heap capacity, canonical sparse heap, exact-value limits, pc,
    /// cursor and output bounds. Every other entry point calls this first.
    pub fn validate(&self, s: &State) -> Result<(), Error> {
        let p = self.program.program();
        if s.program_digest != self.program.digest()
            || s.tape_digest != self.tape_digest
            || s.registers.len() != p.registers.len()
            || s.registers
                .iter()
                .zip(&p.registers)
                .any(|(v, t)| v.ty() != *t || !v.within_guest_limits())
            || s.heap.iter().any(|(k, v)| {
                *k >= p.heap.capacity
                    || v.ty() != p.heap.ty
                    || *v == p.heap.default
                    || !v.within_guest_limits()
            })
            || s.pc as usize >= p.instructions.len()
            || s.cursor > self.tape.len() as u64
            || s.output.len() > MAX_OUTPUT
            || s.output.iter().any(|o| {
                p.channels.get(o.channel as usize).map(|c| c.ty) != Some(o.value.ty())
                    || !o.value.within_guest_limits()
            })
            || s.fuel > MAX_FUEL
            || s.step.checked_add(s.fuel).is_none()
            || (s.status == Status::Running && s.fuel == 0)
            || (s.status == Status::FuelExhausted && s.fuel != 0)
            || s.step + s.fuel > MAX_FUEL
        {
            return Err(Error::Invariant);
        }
        if s.dynamic_bytes() > 32 * 1024 * 1024 {
            return Err(Error::Limit);
        }
        Ok(())
    }
    /// Typed intervention: never changes metadata or mutates a retained state.
    pub fn intervene(&self, s: &State, edits: &[(Location, Value)]) -> Result<State, Error> {
        self.validate(s)?;
        if s.status != Status::Running {
            return Err(Error::Terminal);
        }
        if edits.is_empty() || edits.len() > 65536 {
            return Err(Error::InvalidInitial);
        }
        let p = self.program.program();
        let mut seen = std::collections::BTreeSet::new();
        for (l, v) in edits {
            let l = *l;
            if !seen.insert(l) {
                return Err(Error::InvalidInitial);
            }
            let valid = match l {
                Location::Register(i) => p.registers.get(i as usize).copied() == Some(v.ty()),
                Location::Heap(i) => i < p.heap.capacity && v.ty() == p.heap.ty,
                Location::Cursor => false,
            };
            if !valid || !v.within_guest_limits() {
                return Err(Error::InvalidInitial);
            }
        }
        let mut n = s.clone();
        for (l, v) in edits {
            let l = *l;
            match l {
                Location::Register(i) => n.registers[i as usize] = v.clone(),
                Location::Heap(i) => {
                    if v == &p.heap.default {
                        n.heap.remove(&i);
                    } else {
                        n.heap.insert(i, v.clone());
                    }
                }
                Location::Cursor => return Err(Error::InvalidInitial),
            }
        }
        self.validate(&n)?;
        Ok(n)
    }
    /// Structural import, not a proof that a state is reachable. History/archive verification
    /// must independently check ancestry and transitions.
    pub fn decode_state(&self, bytes: &[u8]) -> Result<State, DecodeError> {
        let mut r = Reader::new(bytes)?;
        r.prefix(b"janus:state:v1\0")?;
        let program_digest = r.array()?;
        let tape_digest = r.array()?;
        let pc = r.u32()?;
        let p = self.program.program();
        let n = r.count64(p.registers.len(), 2)?;
        if n != p.registers.len() {
            return Err(DecodeError("register count"));
        }
        let mut registers = Vec::with_capacity(n);
        for _ in 0..n {
            registers.push(r.value()?);
        }
        let n = r.count64(p.heap.capacity as usize, 6)?;
        let mut heap = BTreeMap::new();
        let mut prev = None;
        for _ in 0..n {
            let k = r.u32()?;
            if prev.is_some_and(|x| x >= k) {
                return Err(DecodeError("unordered heap"));
            }
            prev = Some(k);
            heap.insert(k, r.value()?);
        }
        let cursor = r.u64()?;
        let n = r.count64(MAX_OUTPUT, 6)?;
        let mut output = Vec::with_capacity(n);
        for _ in 0..n {
            output.push(decode_item(&mut r)?);
        }
        let step = r.u64()?;
        let fuel = r.u64()?;
        let status = match r.tag()? {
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
                _ => return Err(DecodeError("fault tag")),
            }),
            _ => return Err(DecodeError("status tag")),
        };
        r.finish()?;
        let s = State {
            program_digest,
            tape_digest,
            pc,
            registers,
            heap,
            cursor,
            output,
            step,
            fuel,
            status,
        };
        self.validate(&s)
            .map_err(|_| DecodeError("invalid state"))?;
        if s.canonical_bytes() != bytes {
            return Err(DecodeError("noncanonical state"));
        }
        Ok(s)
    }
    /// One guest transition. Guest faults are returned as a state whose
    /// `status` records the fault; `Err` means the host rejected the request.
    pub fn step(&self, s: &State) -> Result<(State, Event), Error> {
        self.validate(s)?;
        if s.status != Status::Running {
            return Err(Error::Terminal);
        }
        let p = self.program.program();
        let i = &p.instructions[s.pc as usize];
        let mut n = s.clone();
        let mut e = Event {
            pc: s.pc,
            reads: vec![],
            writes: vec![],
            emitted: None,
            status: Status::Running,
        };
        let mut next_pc = s.pc + 1;
        let mut status = Status::Running;
        macro_rules! read {
            ($r:expr) => {{
                let r = $r;
                let v = s.registers[r as usize].clone();
                e.reads.push((Location::Register(r), v.clone()));
                v
            }};
        }
        macro_rules! write {
            ($r:expr,$v:expr) => {{
                let v = $v;
                n.registers[$r as usize] = v.clone();
                e.writes.push((Location::Register($r), v));
            }};
        }
        use Instr::*;
        match i.clone() {
            Nop { .. } => {}
            Const { dst, value } => write!(dst, value),
            Mov { dst, src } => {
                let v = read!(src);
                write!(dst, v);
            }
            Add { dst, lhs, rhs }
            | Sub { dst, lhs, rhs }
            | Mul { dst, lhs, rhs }
            | Div { dst, lhs, rhs }
            | Rem { dst, lhs, rhs } => {
                let a = read!(lhs);
                let b = read!(rhs);
                match arithmetic(i, a, b)? {
                    Ok(v) => write!(dst, v),
                    Err(f) => status = Status::Fault(f),
                }
            }
            Neg { dst, src } => match read!(src) {
                Value::I64(v) => match v.checked_neg() {
                    Some(x) => write!(dst, Value::I64(x)),
                    None => status = Status::Fault(Fault::Overflow),
                },
                Value::Bigint(v) => write!(
                    dst,
                    Value::Bigint(v.neg(EXACT_LIMITS).map_err(exact_error)?)
                ),
                Value::Rational(v) => write!(
                    dst,
                    Value::Rational(v.neg(EXACT_LIMITS).map_err(exact_error)?)
                ),
                _ => return Err(Error::Invariant),
            },
            And { dst, lhs, rhs } | Or { dst, lhs, rhs } | Xor { dst, lhs, rhs } => {
                let a = read!(lhs);
                let b = read!(rhs);
                macro_rules! bit {
                    ($a:expr,$b:expr) => {
                        match i {
                            And { .. } => $a & $b,
                            Or { .. } => $a | $b,
                            _ => $a ^ $b,
                        }
                    };
                }
                let v = match (a, b) {
                    (Value::Bool(a), Value::Bool(b)) => Value::Bool(bit!(a, b)),
                    (Value::I64(a), Value::I64(b)) => Value::I64(bit!(a, b)),
                    (Value::U64(a), Value::U64(b)) => Value::U64(bit!(a, b)),
                    _ => return Err(Error::Invariant),
                };
                write!(dst, v);
            }
            Not { dst, src } => {
                let v = match read!(src) {
                    Value::Bool(x) => Value::Bool(!x),
                    Value::I64(x) => Value::I64(!x),
                    Value::U64(x) => Value::U64(!x),
                    _ => return Err(Error::Invariant),
                };
                write!(dst, v);
            }
            Shl { dst, value, count } | Shr { dst, value, count } => {
                let v = read!(value);
                let Value::U64(c) = read!(count) else {
                    return Err(Error::Invariant);
                };
                if c >= 64 {
                    status = Status::Fault(Fault::InvalidShift);
                } else {
                    let left = matches!(i, Shl { .. });
                    let v = match v {
                        Value::I64(x) => Value::I64(if left { x << c } else { x >> c }),
                        Value::U64(x) => Value::U64(if left { x << c } else { x >> c }),
                        _ => return Err(Error::Invariant),
                    };
                    write!(dst, v);
                }
            }
            Eq { dst, lhs, rhs }
            | Ne { dst, lhs, rhs }
            | Lt { dst, lhs, rhs }
            | Le { dst, lhs, rhs }
            | Gt { dst, lhs, rhs }
            | Ge { dst, lhs, rhs } => {
                let a = read!(lhs);
                let b = read!(rhs);
                let cmp = a.compare(&b).map_err(exact_error)?;
                let v = match i {
                    Eq { .. } => cmp.is_eq(),
                    Ne { .. } => !cmp.is_eq(),
                    Lt { .. } => cmp.is_lt(),
                    Le { .. } => !cmp.is_gt(),
                    Gt { .. } => cmp.is_gt(),
                    _ => !cmp.is_lt(),
                };
                write!(dst, Value::Bool(v));
            }
            Select { dst, cond, yes, no } => {
                let Value::Bool(c) = read!(cond) else {
                    return Err(Error::Invariant);
                };
                let a = read!(yes);
                let b = read!(no);
                write!(dst, if c { a } else { b });
            }
            Load { dst, index } => {
                let Value::U64(a) = read!(index) else {
                    return Err(Error::Invariant);
                };
                if a >= u64::from(p.heap.capacity) {
                    status = Status::Fault(Fault::Address);
                } else {
                    let a = a as u32;
                    let v = s
                        .heap
                        .get(&a)
                        .cloned()
                        .unwrap_or_else(|| p.heap.default.clone());
                    e.reads.push((Location::Heap(a), v.clone()));
                    write!(dst, v);
                }
            }
            Store { index, src } => {
                let Value::U64(a) = read!(index) else {
                    return Err(Error::Invariant);
                };
                let v = read!(src);
                if a >= u64::from(p.heap.capacity) {
                    status = Status::Fault(Fault::Address);
                } else {
                    let a = a as u32;
                    if v == p.heap.default {
                        n.heap.remove(&a);
                    } else {
                        n.heap.insert(a, v.clone());
                    }
                    e.writes.push((Location::Heap(a), v));
                }
            }
            Read { dst, channel } => {
                e.reads.push((Location::Cursor, Value::U64(s.cursor)));
                match self.tape.get(s.cursor as usize) {
                    None => status = Status::Fault(Fault::TapeExhausted),
                    Some(t)
                        if t.channel != channel
                            || t.value.ty() != p.channels[channel as usize].ty =>
                    {
                        status = Status::Fault(Fault::TapeMismatch)
                    }
                    Some(t) => {
                        write!(dst, t.value.clone());
                        n.cursor += 1;
                        e.writes.push((Location::Cursor, Value::U64(n.cursor)));
                    }
                }
            }
            Emit { channel, src } => {
                let v = read!(src);
                if n.output.len() >= MAX_OUTPUT {
                    return Err(Error::Limit);
                }
                let t = Item { channel, value: v };
                n.output.push(t.clone());
                e.emitted = Some(t);
            }
            Jmp { target } => next_pc = target,
            Br { cond, yes, no } => {
                let Value::Bool(c) = read!(cond) else {
                    return Err(Error::Invariant);
                };
                next_pc = if c { yes } else { no };
            }
            Assert { cond } => {
                let Value::Bool(c) = read!(cond) else {
                    return Err(Error::Invariant);
                };
                if !c {
                    status = Status::AssertFailed;
                }
            }
            Halt { .. } => status = Status::Halted,
        }
        n.step = s.step.checked_add(1).ok_or(Error::Limit)?;
        n.fuel = s.fuel - 1;
        n.pc = if status == Status::Running {
            next_pc
        } else {
            s.pc
        };
        n.status = if status == Status::Running && n.fuel == 0 {
            Status::FuelExhausted
        } else {
            status
        };
        e.status = n.status;
        if n.dynamic_bytes() > 32 * 1024 * 1024 {
            return Err(Error::Limit);
        }
        Ok((n, e))
    }
    /// Steps until the status is no longer `Running` and returns every state,
    /// starting with `initial`, within the `HISTORY_BYTES` trace budget.
    pub fn run(&self, initial: State) -> Result<Trace, Error> {
        let (trace, error) = self.run_recoverable(initial)?;
        match error {
            Some(e) => Err(e),
            None => Ok(trace),
        }
    }
    /// A valid prefix is preserved when a host limit interrupts execution.
    pub fn run_recoverable(&self, initial: State) -> Result<(Trace, Option<Error>), Error> {
        self.run_with_history_budget(initial, HISTORY_BYTES)
    }
    pub fn run_with_history_budget(
        &self,
        initial: State,
        budget: usize,
    ) -> Result<(Trace, Option<Error>), Error> {
        self.validate(&initial)?;
        fn size(s: &State) -> usize {
            128 + s.registers.len() * 32
                + s.heap.len() * 64
                + s.output.len() * 32
                + s.dynamic_bytes()
        }
        let mut used = size(&initial);
        if used > budget {
            return Err(Error::Limit);
        }
        let mut t = Trace {
            states: vec![initial],
            events: vec![],
        };
        while t.states.last().ok_or(Error::Invariant)?.status == Status::Running {
            let (n, e) = match self.step(t.states.last().ok_or(Error::Invariant)?) {
                Ok(x) => x,
                Err(e) => return Ok((t, Some(e))),
            };
            used = match used.checked_add(
                size(&n)
                    + 128
                    + (e.reads.len() + e.writes.len()) * 32
                    + e.reads
                        .iter()
                        .chain(&e.writes)
                        .map(|(_, v)| v.dynamic_bytes())
                        .sum::<usize>()
                    + e.emitted.as_ref().map_or(0, |i| i.value.dynamic_bytes()),
            ) {
                Some(x) if x <= budget => x,
                _ => return Ok((t, Some(Error::Limit))),
            };
            t.states.push(n);
            t.events.push(e);
        }
        Ok((t, None))
    }
}
fn exact_error(e: exact::Error) -> Error {
    if e == exact::Error::Limit {
        Error::Limit
    } else {
        Error::Invariant
    }
}
fn exact_op(i: &Instr) -> Result<exact::Op, Error> {
    Ok(match i {
        Instr::Add { .. } => exact::Op::Add,
        Instr::Sub { .. } => exact::Op::Sub,
        Instr::Mul { .. } => exact::Op::Mul,
        Instr::Div { .. } => exact::Op::Div,
        Instr::Rem { .. } => exact::Op::Rem,
        _ => return Err(Error::Invariant),
    })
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
fn arithmetic(i: &Instr, a: Value, b: Value) -> Result<Result<Value, Fault>, Error> {
    macro_rules! checked {
        ($a:expr,$b:expr,$variant:path) => {{
            if matches!(i, Instr::Div { .. } | Instr::Rem { .. }) && $b == 0 {
                Err(Fault::DivideByZero)
            } else {
                let x = match i {
                    Instr::Add { .. } => $a.checked_add($b),
                    Instr::Sub { .. } => $a.checked_sub($b),
                    Instr::Mul { .. } => $a.checked_mul($b),
                    Instr::Div { .. } => $a.checked_div($b),
                    Instr::Rem { .. } => $a.checked_rem($b),
                    _ => return Err(Error::Invariant),
                };
                x.map($variant).ok_or(Fault::Overflow)
            }
        }};
    }
    Ok(match (a, b) {
        (Value::I64(a), Value::I64(b)) => checked!(a, b, Value::I64),
        (Value::U64(a), Value::U64(b)) => checked!(a, b, Value::U64),
        (Value::Bigint(a), Value::Bigint(b)) => {
            return exact_result(a.binary(&b, exact_op(i)?, EXACT_LIMITS), Value::Bigint)
        }
        (Value::Rational(a), Value::Rational(b)) => {
            return exact_result(
                a.binary(&b, exact_op(i)?, exact::Path::Reference, EXACT_LIMITS),
                Value::Rational,
            )
        }
        _ => return Err(Error::Invariant),
    })
}

impl Item {
    fn encode(&self, b: &mut Vec<u8>) {
        b.extend(self.channel.to_be_bytes());
        self.value.encode(b);
    }
}
impl State {
    pub fn dynamic_bytes(&self) -> usize {
        self.registers
            .iter()
            .chain(self.heap.values())
            .chain(self.output.iter().map(|i| &i.value))
            .map(Value::dynamic_bytes)
            .sum()
    }
    pub fn context(&self) -> ([u8; 32], [u8; 32]) {
        (self.program_digest, self.tape_digest)
    }
    pub fn canonical_bytes(&self) -> Vec<u8> {
        let mut b = b"janus:state:v1\0".to_vec();
        b.extend(self.program_digest);
        b.extend(self.tape_digest);
        b.extend(self.pc.to_be_bytes());
        b.extend((self.registers.len() as u64).to_be_bytes());
        for v in &self.registers {
            v.encode(&mut b);
        }
        b.extend((self.heap.len() as u64).to_be_bytes());
        for (k, v) in &self.heap {
            b.extend(k.to_be_bytes());
            v.encode(&mut b);
        }
        b.extend(self.cursor.to_be_bytes());
        b.extend((self.output.len() as u64).to_be_bytes());
        for o in &self.output {
            o.encode(&mut b);
        }
        b.extend(self.step.to_be_bytes());
        b.extend(self.fuel.to_be_bytes());
        match self.status {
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
        b
    }
    pub fn digest(&self) -> [u8; 32] {
        sha256(&self.canonical_bytes())
    }
}

pub fn encode_tape(tape: &[Item]) -> Vec<u8> {
    let mut b = b"janus:tape:v1\0".to_vec();
    b.extend((tape.len() as u64).to_be_bytes());
    for item in tape {
        item.encode(&mut b);
    }
    b
}
fn decode_item(r: &mut Reader<'_>) -> Result<Item, DecodeError> {
    Ok(Item {
        channel: r.u32()?,
        value: r.value()?,
    })
}
/// Tape channel/type mismatches are legal tape inputs; READ reports guest faults.
pub fn decode_tape(bytes: &[u8]) -> Result<Vec<Item>, DecodeError> {
    let mut r = Reader::new(bytes)?;
    r.prefix(b"janus:tape:v1\0")?;
    let n = r.count64(MAX_TAPE, 6)?;
    let mut tape = Vec::with_capacity(n);
    for _ in 0..n {
        tape.push(decode_item(&mut r)?);
    }
    r.finish()?;
    if encode_tape(&tape) != bytes {
        return Err(DecodeError("noncanonical tape"));
    }
    Ok(tape)
}

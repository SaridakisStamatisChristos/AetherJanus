#![forbid(unsafe_code)]
mod fixed_width;
mod guest_ops;
mod metadata;
use fixed_width::Arithmetic;
use guest_ops::{
    binary_value, decode_binary, decode_unary, effect, unary_value, BinaryOp, UnaryOp,
};
use janus_ir::decode::{DecodeError, Reader};
use janus_ir::{exact, sha256, Instr, Value, VerifiedProgram, EXACT_LIMITS, EXACT_VERSION};
use metadata::finish;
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

fn apply_register_write<T>(
    registers: &mut [T],
    writes: &mut Vec<(Location, T)>,
    reg: u32,
    value: T,
    logged: T,
) {
    registers[reg as usize] = value;
    ordered_push(writes, (Location::Register(reg), logged));
}

fn apply_step_metadata(
    pc: &mut u32,
    step: &mut u64,
    fuel: &mut u64,
    status: &mut Status,
    event_status: &mut Status,
    result: Result<(u32, u64, u64, Status), Error>,
) -> Result<(), Error> {
    match result {
        Ok((p, s, f, t)) => {
            *pc = p;
            *step = s;
            *fuel = f;
            *status = t;
            *event_status = t;
            Ok(())
        }
        Err(e) => Err(e),
    }
}

fn consume_tape_cursor(cursor: &mut u64, writes: &mut Vec<(Location, Value)>) {
    *cursor += 1;
    ordered_push(writes, (Location::Cursor, Value::U64(*cursor)));
}

fn read_control_bool(
    registers: &[Value],
    reads: &mut Vec<(Location, Value)>,
    reg: u32,
) -> Result<bool, Error> {
    if reg as usize >= registers.len() {
        return Err(Error::Invariant);
    }
    let Value::Bool(c) = &registers[reg as usize] else {
        return Err(Error::Invariant);
    };
    let c = *c;
    ordered_push(reads, (Location::Register(reg), Value::Bool(c)));
    Ok(c)
}

fn execute_control(
    instr: &Instr,
    registers: &[Value],
    reads: &mut Vec<(Location, Value)>,
    origin: (u32, u64, u64),
) -> Result<(u32, u64, u64, Status), Error> {
    let (pc, step, fuel) = origin;
    let next = pc.checked_add(1).ok_or(Error::Limit)?;
    let (proposed, intrinsic) = match instr {
        Instr::Nop { .. } => (next, Status::Running),
        Instr::Jmp { target } => (*target, Status::Running),
        Instr::Br { cond, yes, no } => {
            let c = read_control_bool(registers, reads, *cond)?;
            (select_operand(c, *yes, *no), Status::Running)
        }
        Instr::Assert { cond } => {
            let c = read_control_bool(registers, reads, *cond)?;
            (next, assertion_status(c))
        }
        Instr::Halt { .. } => (next, Status::Halted),
        _ => return Err(Error::Invariant),
    };
    finish(pc, proposed, step, fuel, intrinsic)
}

type FixedPlan<V> = (u32, (u32, V), Option<(u32, V)>, Result<V, Fault>);

fn scalar_copy(value: &Value) -> Option<Value> {
    match value {
        Value::Bool(v) => Some(Value::Bool(*v)),
        Value::I64(v) => Some(Value::I64(*v)),
        Value::U64(v) => Some(Value::U64(*v)),
        _ => None,
    }
}

fn scalar_plan(instr: &Instr, source: &[Value]) -> Result<Option<FixedPlan<Value>>, Error> {
    if let Ok((op, dst, lhs, rhs)) = decode_binary(instr) {
        if lhs as usize >= source.len() || rhs as usize >= source.len() {
            return Err(Error::Invariant);
        }
        let Some(a) = scalar_copy(&source[lhs as usize]) else {
            return Ok(None);
        };
        let Some(b) = scalar_copy(&source[rhs as usize]) else {
            return Ok(None);
        };
        match binary_value(op, &a, &b) {
            Some(result) => Ok(Some((dst, (lhs, a), Some((rhs, b)), result))),
            None => Ok(None),
        }
    } else {
        let (op, dst, src) = decode_unary(instr)?;
        if src as usize >= source.len() {
            return Err(Error::Invariant);
        }
        let Some(a) = scalar_copy(&source[src as usize]) else {
            return Ok(None);
        };
        match unary_value(op, &a) {
            Some(result) => Ok(Some((dst, (src, a), None, result))),
            None => Ok(None),
        }
    }
}

fn execute_fixed(
    instr: &Instr,
    source: &[Value],
    target: &mut [Value],
    reads: &mut Vec<(Location, Value)>,
    writes: &mut Vec<(Location, Value)>,
) -> Result<Option<Status>, Error> {
    let Some((dst, first, second, result)) = scalar_plan(instr, source)? else {
        return Ok(None);
    };
    let (write, status) = effect(dst, result);
    let pair = match write {
        Some((r, v)) => {
            if r as usize >= target.len() {
                return Err(Error::Invariant);
            }
            let Some(logged) = scalar_copy(&v) else {
                return Ok(None);
            };
            Some((r, v, logged))
        }
        None => None,
    };
    ordered_push(reads, (Location::Register(first.0), first.1));
    if let Some((r, v)) = second {
        ordered_push(reads, (Location::Register(r), v));
    }
    if let Some((r, v, logged)) = pair {
        apply_register_write(target, writes, r, v, logged);
    }
    Ok(Some(status))
}

pub struct Machine {
    program: VerifiedProgram,
    tape: Vec<Item>,
    tape_digest: [u8; 32],
}
impl Machine {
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
        let next_pc = s.pc + 1;
        let mut status = Status::Running;
        let mut control = None;
        macro_rules! read {
            ($r:expr) => {{
                let r = $r;
                let v = s.registers[r as usize].clone();
                ordered_push(&mut e.reads, (Location::Register(r), v.clone()));
                v
            }};
        }
        macro_rules! write {
            ($r:expr,$v:expr) => {{
                let v = $v;
                apply_register_write(&mut n.registers, &mut e.writes, $r, v.clone(), v);
            }};
        }
        use Instr::*;
        match i.clone() {
            Nop { .. } | Jmp { .. } | Br { .. } | Assert { .. } | Halt { .. } => {
                control = Some(execute_control(
                    i,
                    &s.registers,
                    &mut e.reads,
                    (s.pc, s.step, s.fuel),
                ));
            }
            Const { dst, value } => write!(dst, value),
            Mov { dst, src } => {
                let v = read!(src);
                write!(dst, v);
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
                if let Some(next_status) = execute_fixed(
                    i,
                    &s.registers,
                    &mut n.registers,
                    &mut e.reads,
                    &mut e.writes,
                )? {
                    status = next_status;
                } else {
                    let (op, dst, lhs, rhs) = guest_ops::decode_binary(i)?;
                    let x = read!(lhs);
                    let y = read!(rhs);
                    let (write, next_status) = guest_ops::effect(dst, binary(op, x, y)?);
                    if let Some((r, v)) = write {
                        write!(r, v);
                    }
                    status = next_status;
                }
            }
            Neg { .. } | Not { .. } => {
                if let Some(next_status) = execute_fixed(
                    i,
                    &s.registers,
                    &mut n.registers,
                    &mut e.reads,
                    &mut e.writes,
                )? {
                    status = next_status;
                } else {
                    let (op, dst, src) = guest_ops::decode_unary(i)?;
                    let value = read!(src);
                    let (write, next_status) = guest_ops::effect(dst, unary(op, value)?);
                    if let Some((r, v)) = write {
                        write!(r, v);
                    }
                    status = next_status;
                }
            }
            Select { dst, cond, yes, no } => {
                let Value::Bool(c) = read!(cond) else {
                    return Err(Error::Invariant);
                };
                let a = read!(yes);
                let b = read!(no);
                write!(dst, select_operand(c, a, b));
            }
            Load { dst, index } => {
                let Value::U64(a) = read!(index) else {
                    return Err(Error::Invariant);
                };
                if let Some(a) = checked_address(a, p.heap.capacity) {
                    let v = heap_value(s.heap.get(&a).cloned(), &p.heap.default);
                    ordered_push(&mut e.reads, (Location::Heap(a), v.clone()));
                    write!(dst, v);
                } else {
                    status = Status::Fault(Fault::Address);
                }
            }
            Store { index, src } => {
                let Value::U64(a) = read!(index) else {
                    return Err(Error::Invariant);
                };
                let v = read!(src);
                if let Some(a) = checked_address(a, p.heap.capacity) {
                    if v == p.heap.default {
                        n.heap.remove(&a);
                    } else {
                        n.heap.insert(a, v.clone());
                    }
                    ordered_push(&mut e.writes, (Location::Heap(a), v));
                } else {
                    status = Status::Fault(Fault::Address);
                }
            }
            Read { dst, channel } => {
                ordered_push(&mut e.reads, (Location::Cursor, Value::U64(s.cursor)));
                let item = self.tape.get(s.cursor as usize);
                match tape_selection(
                    item.map(|t| (t.channel, t.value.ty())),
                    (channel, p.channels[channel as usize].ty),
                ) {
                    Err(fault) => status = Status::Fault(fault),
                    Ok(()) => {
                        let t = item.ok_or(Error::Invariant)?;
                        write!(dst, t.value.clone());
                        consume_tape_cursor(&mut n.cursor, &mut e.writes);
                    }
                }
            }
            Emit { channel, src } => {
                let v = read!(src);
                if n.output.len() >= MAX_OUTPUT {
                    return Err(Error::Limit);
                }
                let t = Item { channel, value: v };
                ordered_push(&mut n.output, t.clone());
                e.emitted = Some(t);
            }
        }
        apply_step_metadata(
            &mut n.pc,
            &mut n.step,
            &mut n.fuel,
            &mut n.status,
            &mut e.status,
            match control {
                Some(result) => result,
                None => metadata::finish(s.pc, next_pc, s.step, s.fuel, status),
            },
        )?;
        if n.dynamic_bytes() > 32 * 1024 * 1024 {
            return Err(Error::Limit);
        }
        Ok((n, e))
    }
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
            a.binary(&b, exact_op(op), exact::Path::Reference, EXACT_LIMITS),
            Value::Rational,
        ),
        (BinaryOp::Compare(op), a, b) => {
            let cmp = a.compare(&b).map_err(exact_error)?;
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

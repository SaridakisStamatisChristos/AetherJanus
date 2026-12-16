//! Optional untrusted symbolic accelerator. No solver result proves infeasibility.
use crate::inverse::{self, Choice, Cmp, Expr, Outcome, Problem, Witness};
use janus_ir::{Instr, Ty, Value, VERSION};
use janus_ref::{Fault, Location, Status};
use std::fmt::Write;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    Unsupported,
    Limit,
    InvalidCandidate,
}

#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub max_fuel: u64,
    pub max_bytes: usize,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            max_fuel: 128,
            max_bytes: 16 * 1024 * 1024,
        }
    }
}
fn bv(v: u64) -> String {
    format!("(_ bv{v} 64)")
}
fn val(v: &Value) -> Result<String, Error> {
    Ok(bv(match v {
        Value::Bool(x) => u64::from(*x),
        Value::I64(x) => *x as u64,
        Value::U64(x) => *x,
        _ => return Err(Error::Unsupported),
    }))
}
fn status(s: Status) -> u8 {
    match s {
        Status::Running => 0,
        Status::Halted => 1,
        Status::AssertFailed => 2,
        Status::FuelExhausted => 3,
        Status::Fault(Fault::Overflow) => 4,
        Status::Fault(Fault::DivideByZero) => 5,
        Status::Fault(Fault::InvalidShift) => 6,
        Status::Fault(Fault::Address) => 7,
        Status::Fault(Fault::TapeExhausted) => 8,
        Status::Fault(Fault::TapeMismatch) => 9,
    }
}
fn ite(c: &str, a: &str, b: &str) -> String {
    format!("(ite {c} {a} {b})")
}
fn eq(a: &str, b: &str) -> String {
    format!("(= {a} {b})")
}
fn cmp(c: Cmp, a: &str, b: &str, ty: Option<Ty>) -> String {
    if c == Cmp::Eq {
        return eq(a, b);
    }
    if c == Cmp::Ne {
        return format!("(not (= {a} {b}))");
    }
    let op = match (c, ty) {
        (Cmp::Lt, None) => "<",
        (Cmp::Le, None) => "<=",
        (Cmp::Gt, None) => ">",
        (Cmp::Ge, None) => ">=",
        (Cmp::Lt, Some(Ty::I64)) => "bvslt",
        (Cmp::Le, Some(Ty::I64)) => "bvsle",
        (Cmp::Gt, Some(Ty::I64)) => "bvsgt",
        (Cmp::Ge, Some(Ty::I64)) => "bvsge",
        (Cmp::Lt, _) => "bvult",
        (Cmp::Le, _) => "bvule",
        (Cmp::Gt, _) => "bvugt",
        (Cmp::Ge, _) => "bvuge",
        _ => unreachable!(),
    };
    format!("({op} {a} {b})")
}
fn define(s: &mut String, name: &str, sort: &str, expr: &str) {
    writeln!(
        s,
        "(declare-const {name} {sort})\n(assert (= {name} {expr}))"
    )
    .unwrap();
}
const BV: &str = "(_ BitVec 64)";
const HEAP: &str = "(Array (_ BitVec 64) (_ BitVec 64))";
const OUT: &str = "(Array Int (_ BitVec 64))";
const TAGS: &str = "(Array Int Int)";
fn constant_array(sort: &str, value: &str) -> String {
    format!("((as const {sort}) {value})")
}
fn store(a: &str, i: &str, v: &str) -> String {
    format!("(store {a} {i} {v})")
}
fn select(a: &str, i: &str) -> String {
    format!("(select {a} {i})")
}
fn tag(t: Ty) -> u8 {
    match t {
        Ty::Bool => 0,
        Ty::I64 => 1,
        Ty::U64 => 2,
        Ty::Bigint => 3,
        Ty::Rational => 4,
    }
}
/// Bounded unrolling for the fixed-width v1 core.
/// Exact-number v2 programs and excessive resources fail closed.
pub fn encode(p: &Problem, limits: Limits, upper: Option<inverse::Key>) -> Result<String, Error> {
    encode_inner(p, limits, upper, true)
}
/// Diagnostic transition constraints, including unsuccessful and unreachable candidates.
pub fn encode_execution(p: &Problem, limits: Limits) -> Result<String, Error> {
    encode_inner(p, limits, None, false)
}
fn encode_inner(
    p: &Problem,
    limits: Limits,
    upper: Option<inverse::Key>,
    require_goal: bool,
) -> Result<String, Error> {
    let code = p.program().program();
    let root = p.root();
    if code.format != VERSION
        || code.registers.iter().any(|t| t.is_exact())
        || code.heap.ty.is_exact()
        || code.channels.iter().any(|c| c.ty.is_exact())
        || p.tape().iter().any(|i| i.value.ty().is_exact())
    {
        return Err(Error::Unsupported);
    }
    if root.fuel > limits.max_fuel.min(256)
        || code.instructions.len() > 256
        || code.registers.len() > 128
        || root.heap.len() > 4096
        || p.tape().len() > 256
        || root.output.len() > 256
        || root.output.len() as u64 + root.fuel > janus_ref::MAX_OUTPUT as u64
        || p.manifest().domains.len() > 128
        || p.manifest().domains.iter().any(|d| d.choices.len() > 32)
        || root.step.checked_add(root.fuel).is_none()
        || limits.max_bytes > 64 * 1024 * 1024
    {
        return Err(Error::Limit);
    }
    let mut s = String::from("(set-logic ALL)\n");
    let mut costs = vec!["0".to_string(), "0".to_string()];
    let mut rank = "0".to_string();
    let mut reached = vec!["true".to_string()];
    for (i, d) in p.manifest().domains.iter().enumerate() {
        let c = format!("c{i}");
        writeln!(
            s,
            "(declare-const {c} Int)\n(assert (and (<= 0 {c}) (< {c} {})))",
            d.choices.len()
        )
        .unwrap();
        let mut cost = "0".to_string();
        for (j, ch) in d.choices.iter().enumerate().skip(1) {
            cost = ite(&eq(&c, &j.to_string()), &ch.cost().to_string(), &cost);
        }
        costs.push(cost);
        rank = format!("(+ (* {rank} {}) {c})", d.choices.len());
        // A selected edit is required to occur on a running boundary; no-change is exempt.
        if d.step - root.step >= root.fuel {
            reached.push(eq(&c, "0"));
        }
    }
    define(&mut s, "cost", "Int", &format!("(+ {})", costs.join(" ")));
    define(&mut s, "rank", "Int", &rank);
    if let Some(k) = upper {
        writeln!(
            s,
            "(assert (or (< cost {}) (and (= cost {}) (< rank {}))))",
            k.cost, k.cost, k.rank
        )
        .unwrap();
    }
    define(&mut s, "pc0", "Int", &root.pc.to_string());
    define(&mut s, "st0", "Int", &status(root.status).to_string());
    define(&mut s, "n0", "Int", "0");
    for (r, v) in root.registers.iter().enumerate() {
        define(&mut s, &format!("r0_{r}"), BV, &val(v)?);
    }
    let mut heap = constant_array(HEAP, &val(&code.heap.default)?);
    for (i, v) in &root.heap {
        heap = store(&heap, &bv(u64::from(*i)), &val(v)?);
    }
    define(&mut s, "h0", HEAP, &heap);
    define(&mut s, "cur0", BV, &bv(root.cursor));
    define(&mut s, "len0", "Int", &root.output.len().to_string());
    let mut out = constant_array(OUT, &bv(0));
    let mut channels = constant_array(TAGS, "0");
    for (i, v) in root.output.iter().enumerate() {
        out = store(&out, &i.to_string(), &val(&v.value)?);
        channels = store(&channels, &i.to_string(), &v.channel.to_string());
    }
    define(&mut s, "o0", OUT, &out);
    define(&mut s, "ch0", TAGS, &channels);
    let mut tape = constant_array(HEAP, &bv(0));
    let mut tape_ch = constant_array(HEAP, &bv(0));
    let mut tape_ty = constant_array(HEAP, &bv(0));
    for (i, v) in p.tape().iter().enumerate() {
        let idx = bv(i as u64);
        tape = store(&tape, &idx, &val(&v.value)?);
        tape_ch = store(&tape_ch, &idx, &bv(u64::from(v.channel)));
        tape_ty = store(&tape_ty, &idx, &bv(u64::from(tag(v.value.ty()))));
    }
    define(&mut s, "tape", HEAP, &tape);
    define(&mut s, "tape_ch", HEAP, &tape_ch);
    define(&mut s, "tape_ty", HEAP, &tape_ty);
    for t in 0..root.fuel {
        let running = eq(&format!("st{t}"), "0");
        for (r, _) in code.registers.iter().enumerate() {
            let mut value = format!("r{t}_{r}");
            for (i, d) in p.manifest().domains.iter().enumerate() {
                if d.step == root.step + t && d.target == Location::Register(r as u32) {
                    reached.push(format!("(or (= c{i} 0) {running})"));
                    for (j, ch) in d.choices.iter().enumerate().skip(1) {
                        if let Choice::Set { value: v, .. } = ch {
                            value = ite(
                                &format!("(and {running} (= c{i} {j}))"),
                                &val(v)?,
                                &value,
                            );
                        }
                    }
                }
            }
            define(&mut s, &format!("e{t}_{r}"), BV, &value);
        }
        let mut edited_heap = format!("h{t}");
        for (i, d) in p.manifest().domains.iter().enumerate() {
            if d.step == root.step + t {
                if let Location::Heap(idx) = d.target {
                    reached.push(format!("(or (= c{i} 0) {running})"));
                    let addr = bv(u64::from(idx));
                    let mut value = select(&edited_heap, &addr);
                    for (j, ch) in d.choices.iter().enumerate().skip(1) {
                        if let Choice::Set { value: v, .. } = ch {
                            value = ite(
                                &format!("(and {running} (= c{i} {j}))"),
                                &val(v)?,
                                &value,
                            );
                        }
                    }
                    edited_heap = store(&edited_heap, &addr, &value);
                    // Share each edited heap in SSA rather than duplicate nested terms.
                    let name = format!("eh{t}_{i}");
                    define(&mut s, &name, HEAP, &edited_heap);
                    edited_heap = name;
                }
            }
        }
        let read = |r: u32| format!("e{t}_{r}");
        let mut heap = edited_heap.clone();
        let mut cursor = format!("cur{t}");
        let mut olen = format!("len{t}");
        let mut output = format!("o{t}");
        let mut och = format!("ch{t}");
        let mut pc = format!("pc{t}");
        let mut st = format!("st{t}");
        let mut regs: Vec<_> = (0..code.registers.len())
            .map(|r| format!("e{t}_{r}"))
            .collect();
        for (i, instr) in code.instructions.iter().enumerate() {
            use Instr::*;
            let active = format!("(and {running} (= pc{t} {i}))");
            let mut next = (i + 1).to_string();
            let mut fault = "0".to_string();
            let mut write = None;
            let mut heap_write = None;
            let mut next_cursor = None;
            let mut emit = None;
            match instr {
                Nop {} => {}
                Const { dst, value } => write = Some((*dst, val(value)?)),
                Mov { dst, src } => write = Some((*dst, read(*src))),
                Add { dst, lhs, rhs } | Sub { dst, lhs, rhs } | Mul { dst, lhs, rhs } => {
                    let a = read(*lhs);
                    let b = read(*rhs);
                    let op = match instr {
                        Add { .. } => "bvadd",
                        Sub { .. } => "bvsub",
                        _ => "bvmul",
                    };
                    let ext = if code.registers[*dst as usize] == Ty::I64 {
                        "sign_extend"
                    } else {
                        "zero_extend"
                    };
                    let v = format!("({op} {a} {b})");
                    let wide = format!("({op} ((_ {ext} 64) {a}) ((_ {ext} 64) {b}))");
                    fault = ite(&eq(&wide, &format!("((_ {ext} 64) {v})")), "0", "4");
                    write = Some((*dst, v));
                }
                Div { dst, lhs, rhs } | Rem { dst, lhs, rhs } => {
                    let a = read(*lhs);
                    let b = read(*rhs);
                    let signed = code.registers[*dst as usize] == Ty::I64;
                    let op = match (signed, instr) {
                        (true, Div { .. }) => "bvsdiv",
                        (true, _) => "bvsrem",
                        (false, Div { .. }) => "bvudiv",
                        _ => "bvurem",
                    };
                    if signed {
                        fault = ite(
                            &format!("(and (= {a} {}) (= {b} {}))", bv(1 << 63), bv(u64::MAX)),
                            "4",
                            "0",
                        );
                    }
                    fault = ite(&eq(&b, &bv(0)), "5", &fault);
                    write = Some((*dst, format!("({op} {a} {b})")));
                }
                Neg { dst, src } => {
                    let a = read(*src);
                    fault = ite(&eq(&a, &bv(1 << 63)), "4", "0");
                    write = Some((*dst, format!("(bvneg {a})")));
                }
                And { dst, lhs, rhs } | Or { dst, lhs, rhs } | Xor { dst, lhs, rhs } => {
                    let op = match instr {
                        And { .. } => "bvand",
                        Or { .. } => "bvor",
                        _ => "bvxor",
                    };
                    write = Some((*dst, format!("({op} {} {})", read(*lhs), read(*rhs))));
                }
                Not { dst, src } => {
                    let a = read(*src);
                    write = Some((
                        *dst,
                        if code.registers[*dst as usize] == Ty::Bool {
                            format!("(bvxor {a} {})", bv(1))
                        } else {
                            format!("(bvnot {a})")
                        },
                    ));
                }
                Shl { dst, value, count } | Shr { dst, value, count } => {
                    let a = read(*value);
                    let b = read(*count);
                    let op = if matches!(instr, Shl { .. }) {
                        "bvshl"
                    } else if code.registers[*dst as usize] == Ty::I64 {
                        "bvashr"
                    } else {
                        "bvlshr"
                    };
                    fault = ite(&format!("(bvult {b} {})", bv(64)), "0", "6");
                    write = Some((*dst, format!("({op} {a} {b})")));
                }
                Eq { dst, lhs, rhs }
                | Ne { dst, lhs, rhs }
                | Lt { dst, lhs, rhs }
                | Le { dst, lhs, rhs }
                | Gt { dst, lhs, rhs }
                | Ge { dst, lhs, rhs } => {
                    let c = match instr {
                        Eq { .. } => Cmp::Eq,
                        Ne { .. } => Cmp::Ne,
                        Lt { .. } => Cmp::Lt,
                        Le { .. } => Cmp::Le,
                        Gt { .. } => Cmp::Gt,
                        _ => Cmp::Ge,
                    };
                    write = Some((
                        *dst,
                        ite(
                            &cmp(
                                c,
                                &read(*lhs),
                                &read(*rhs),
                                Some(code.registers[*lhs as usize]),
                            ),
                            &bv(1),
                            &bv(0),
                        ),
                    ));
                }
                Select { dst, cond, yes, no } => {
                    write = Some((
                        *dst,
                        ite(&eq(&read(*cond), &bv(1)), &read(*yes), &read(*no)),
                    ))
                }
                Jmp { target } => next = target.to_string(),
                Br { cond, yes, no } => {
                    next = ite(&eq(&read(*cond), &bv(1)), &yes.to_string(), &no.to_string())
                }
                Assert { cond } => fault = ite(&eq(&read(*cond), &bv(1)), "0", "2"),
                Halt {} => fault = "1".to_string(),
                Load { dst, index } => {
                    let addr = read(*index);
                    fault = ite(
                        &format!("(bvult {addr} {})", bv(u64::from(code.heap.capacity))),
                        "0",
                        "7",
                    );
                    write = Some((*dst, select(&edited_heap, &addr)));
                }
                Store { index, src } => {
                    let addr = read(*index);
                    fault = ite(
                        &format!("(bvult {addr} {})", bv(u64::from(code.heap.capacity))),
                        "0",
                        "7",
                    );
                    heap_write = Some(store(&edited_heap, &addr, &read(*src)));
                }
                Read { dst, channel } => {
                    let cur = format!("cur{t}");
                    let valid = format!(
                        "(and (= {} {}) (= {} {}))",
                        select("tape_ch", &cur),
                        bv(u64::from(*channel)),
                        select("tape_ty", &cur),
                        bv(u64::from(tag(code.channels[*channel as usize].ty)))
                    );
                    fault = ite(
                        &format!("(bvult {cur} {})", bv(p.tape().len() as u64)),
                        &ite(&valid, "0", "9"),
                        "8",
                    );
                    write = Some((*dst, select("tape", &cur)));
                    next_cursor = Some(format!("(bvadd {cur} {})", bv(1)));
                }
                Emit { channel, src } => emit = Some((*channel, read(*src))),
            }
            // Named terms prevent repeated expression expansion. Every operation reads the pre-step registers.
            let f = format!("f{t}_{i}");
            define(&mut s, &f, "Int", &fault);
            let success = format!("(and {active} (= {f} 0))");
            if let Some((dst, v)) = write {
                let r = dst as usize;
                regs[r] = ite(&success, &v, &regs[r]);
            }
            if let Some(v) = heap_write {
                heap = ite(&success, &v, &heap);
            }
            if let Some(v) = next_cursor {
                cursor = ite(&success, &v, &cursor);
            }
            if let Some((channel, v)) = emit {
                let len = format!("len{t}");
                output = ite(&success, &store(&format!("o{t}"), &len, &v), &output);
                och = ite(
                    &success,
                    &store(&format!("ch{t}"), &len, &channel.to_string()),
                    &och,
                );
                olen = ite(&success, &format!("(+ {len} 1)"), &olen);
            }
            pc = ite(&format!("(and {active} (= {f} 0))"), &next, &pc);
            let final_status = if t + 1 == root.fuel {
                ite(&eq(&f, "0"), "3", &f)
            } else {
                f
            };
            st = ite(&active, &final_status, &st);
        }
        let n = t + 1;
        define(&mut s, &format!("pc{n}"), "Int", &pc);
        define(&mut s, &format!("st{n}"), "Int", &st);
        define(
            &mut s,
            &format!("n{n}"),
            "Int",
            &format!("(+ n{t} (ite {running} 1 0))"),
        );
        for (r, v) in regs.iter().enumerate() {
            define(&mut s, &format!("r{n}_{r}"), BV, v);
        }
        define(&mut s, &format!("h{n}"), HEAP, &heap);
        define(&mut s, &format!("cur{n}"), BV, &cursor);
        define(&mut s, &format!("len{n}"), "Int", &olen);
        define(&mut s, &format!("o{n}"), OUT, &output);
        define(&mut s, &format!("ch{n}"), TAGS, &och);
        if s.len() > limits.max_bytes {
            return Err(Error::Limit);
        }
    }
    let t = root.fuel;
    let mut stack: Vec<String> = Vec::new();
    for e in &p.manifest().goal {
        let v = match e {
            Expr::Bool(x) => x.to_string(),
            Expr::Status(x) => eq(&format!("st{t}"), &status(*x).to_string()),
            Expr::Step(c, x) => cmp(*c, &format!("(+ {} n{t})", root.step), &x.to_string(), None),
            Expr::Fuel(c, x) => cmp(*c, &format!("(- {} n{t})", root.fuel), &x.to_string(), None),
            Expr::Pc(c, x) => cmp(*c, &format!("pc{t}"), &x.to_string(), None),
            Expr::OutputLen(c, x) => cmp(*c, &format!("len{t}"), &x.to_string(), None),
            Expr::Output { index, item } => {
                let idx = index.to_string();
                let present = format!("(< {idx} len{t})");
                if let Some(item) = item {
                    format!(
                        "(and {present} (= {} {}) (= {} {}))",
                        select(&format!("o{t}"), &idx),
                        val(&item.value)?,
                        select(&format!("ch{t}"), &idx),
                        item.channel
                    )
                } else {
                    format!("(not {present})")
                }
            }
            Expr::Cell {
                location,
                cmp: c,
                value,
            } => {
                let a = match location {
                    Location::Register(r) => format!("r{t}_{r}"),
                    Location::Cursor => format!("cur{t}"),
                    Location::Heap(r) => select(&format!("h{t}"), &bv(u64::from(*r))),
                };
                cmp(*c, &a, &val(value)?, Some(value.ty()))
            }
            Expr::Not => format!("(not {})", stack.pop().ok_or(Error::Unsupported)?),
            Expr::And | Expr::Or => {
                let b = stack.pop().ok_or(Error::Unsupported)?;
                let a = stack.pop().ok_or(Error::Unsupported)?;
                format!(
                    "({} {a} {b})",
                    if matches!(e, Expr::And) { "and" } else { "or" }
                )
            }
        };
        stack.push(v);
    }
    let allowed = p
        .manifest()
        .allowed_status
        .iter()
        .map(|x| eq(&format!("st{t}"), &status(*x).to_string()))
        .collect::<Vec<_>>()
        .join(" ");
    define(&mut s, "eligible", "Bool", &format!("(and true {})", reached.join(" ")));
    define(
        &mut s,
        "accepted",
        "Bool",
        &format!("(and eligible (or {allowed}) {})", stack.pop().ok_or(Error::Unsupported)?),
    );
    if require_goal {
        writeln!(s, "(assert accepted)").unwrap();
    }
    if s.len() > limits.max_bytes {
        return Err(Error::Limit);
    }
    Ok(s)
}
/// Solver-provided choices are never trusted; independently replay and bind the actual key.
pub fn check_candidate(
    p: &Problem,
    choices: &[usize],
    max_steps: u64,
) -> Result<Option<Witness>, Error> {
    if choices.len() != p.manifest().domains.len() {
        return Err(Error::InvalidCandidate);
    }
    let key = p.bound(choices).map_err(|_| Error::InvalidCandidate)?;
    let e =
        inverse::evaluate_reference(p, choices, max_steps).map_err(|_| Error::InvalidCandidate)?;
    Ok(match e.outcome {
        Outcome::Goal { digest } => Some(Witness {
            choices: choices.to_vec(),
            key,
            digest,
            reached: e.reached,
        }),
        _ => None,
    })
}

/// Diagnostic reference snapshot; does not authorize or certify a solver model.
/// Selected edits after a terminal state remain pending, exactly as in inverse search.
pub fn reference_snapshot(
    p: &Problem,
    choices: &[usize],
    max_steps: u64,
) -> Result<(janus_ref::State, bool, bool), Error> {
    let schedule = p.schedule(choices).map_err(|_| Error::InvalidCandidate)?;
    let m = janus_ref::Machine::new(p.program().clone(), p.tape().to_vec())
        .map_err(|_| Error::InvalidCandidate)?;
    let mut s = p.root().clone();
    let mut pending = schedule.iter().peekable();
    while s.status == Status::Running {
        if let Some((&step, edits)) = pending.peek().copied() {
            if step == s.step {
                s = m.intervene(&s, edits).map_err(|_| Error::Limit)?;
                pending.next();
            }
        }
        if s.step - p.root().step >= max_steps {
            return Err(Error::Limit);
        }
        s = m.step(&s).map_err(|_| Error::Limit)?.0;
    }
    let eligible = pending.peek().is_none();
    let accepted = eligible && p.satisfies(&s);
    Ok((s, eligible, accepted))
}

//! Independent fixed-width bit-blast. Retains the original Boolean CNF path
//! for existing certificate reproducibility. No dependency on SMT or the VM.
use super::{
    bad, constant, status_index, Cmp, Cnf, Expr, Key, Lit, Model, Result, VerifyError, FALSE, TRUE,
};
use janus_ir::{Instr, Ty, Value, VERSION};
use janus_ref::Location;

type Bits = Vec<Lit>;
fn word(x: u128, n: usize) -> Bits {
    (0..n).map(|i| constant((x >> i) & 1 != 0)).collect()
}
fn bits(v: &Value) -> Result<Bits> {
    Ok(match v {
        Value::Bool(x) => word(u128::from(*x), 1),
        Value::I64(x) => word(*x as u64 as u128, 64),
        Value::U64(x) => word(u128::from(*x), 64),
        _ => return Err(bad("exact types not bit-blasted")),
    })
}
fn mux(c: &mut Cnf, g: Lit, a: &[Lit], b: &[Lit]) -> Bits {
    a.iter().zip(b).map(|(&x, &y)| c.mux(g, x, y)).collect()
}
fn equal(c: &mut Cnf, a: &[Lit], b: &[Lit]) -> Lit {
    let mut same = TRUE;
    for (&x, &y) in a.iter().zip(b) {
        let diff = c.xor(x, y);
        same = c.and(same, -diff);
    }
    same
}
fn less(c: &mut Cnf, a: &[Lit], b: &[Lit], signed: bool) -> Lit {
    let mut lt = FALSE;
    for (i, (&x, &y)) in a.iter().zip(b).enumerate() {
        let (x, y) = if signed && i + 1 == a.len() {
            (-x, -y)
        } else {
            (x, y)
        };
        let d = c.xor(x, y);
        let xlt = c.and(-x, y);
        lt = c.mux(d, xlt, lt);
    }
    lt
}
fn compare(c: &mut Cnf, op: Cmp, a: &[Lit], b: &[Lit], signed: bool) -> Lit {
    match op {
        Cmp::Eq => equal(c, a, b),
        Cmp::Ne => -equal(c, a, b),
        Cmp::Lt => less(c, a, b, signed),
        Cmp::Le => -less(c, b, a, signed),
        Cmp::Gt => less(c, b, a, signed),
        Cmp::Ge => -less(c, a, b, signed),
    }
}
fn add(c: &mut Cnf, a: &[Lit], b: &[Lit], mut carry: Lit) -> (Bits, Lit) {
    let mut out = Vec::with_capacity(a.len());
    for (&x, &y) in a.iter().zip(b) {
        let diff = c.xor(x, y);
        out.push(c.xor(diff, carry));
        let p = c.and(x, y);
        let q = c.and(diff, carry);
        carry = c.or(p, q);
    }
    (out, carry)
}
fn sub(c: &mut Cnf, a: &[Lit], b: &[Lit]) -> (Bits, Lit) {
    let inv: Bits = b.iter().map(|x| -x).collect();
    add(c, a, &inv, TRUE)
}
fn neg(c: &mut Cnf, a: &[Lit]) -> Bits {
    sub(c, &word(0, a.len()), a).0
}
fn abs(c: &mut Cnf, a: &[Lit]) -> Bits {
    let n = neg(c, a);
    mux(c, a[a.len() - 1], &n, a)
}
fn check_add(c: &mut Cnf, a: &[Lit], b: &[Lit], signed: bool, subtract: bool) -> (Bits, Lit) {
    let (out, carry) = if subtract {
        sub(c, a, b)
    } else {
        add(c, a, b, FALSE)
    };
    let fault = if signed {
        let i = a.len() - 1;
        let diff = c.xor(a[i], b[i]);
        let changed = c.xor(a[i], out[i]);
        c.and(if subtract { diff } else { -diff }, changed)
    } else if subtract {
        -carry
    } else {
        carry
    };
    (out, fault)
}
// Exact finite-support synthesis: evaluate the existing gate DAG for all
// assignments of its actual input support, not merely the legal domain rows.
// Thus the resulting circuit is equivalent even before one-hot constraints.
// Expensive operations on larger supports fall back to the bitwise circuit.
fn finite_arithmetic(
    c: &mut Cnf,
    a: &[Lit],
    b: &[Lit],
    signed: bool,
    op: u8,
) -> Result<Option<(Bits, Lit, Lit)>> {
    use std::collections::BTreeSet;
    let Some(sharing) = &c.sharing else {
        return Ok(None);
    };
    let mut pending: Vec<_> = a.iter().chain(b).map(|x| x.abs()).collect();
    let mut reachable = BTreeSet::new();
    let mut inputs = BTreeSet::new();
    while let Some(v) = pending.pop() {
        if v == TRUE || !reachable.insert(v) {
            continue;
        }
        if let Some(&(_, x, y)) = sharing.nodes.get(&v) {
            pending.extend([x.abs(), y.abs()]);
        } else {
            inputs.insert(v);
            if inputs.len() > 10 {
                return Ok(None);
            }
        }
    }
    let inputs: Vec<_> = inputs.into_iter().collect();
    let n = 1usize << inputs.len();
    if reachable.len().saturating_mul(n) > 4_000_000 {
        return Ok(None);
    }
    let mut rows = Vec::with_capacity(n);
    let mut values = vec![false; c.vars as usize + 1];
    values[TRUE as usize] = true;
    fn read(values: &[bool], l: Lit) -> bool {
        values[l.unsigned_abs() as usize] == (l > 0)
    }
    fn number(values: &[bool], bits: &[Lit]) -> u64 {
        bits.iter()
            .enumerate()
            .fold(0, |v, (i, &l)| v | (u64::from(read(values, l)) << i))
    }
    for mask in 0..n {
        for (i, &v) in inputs.iter().enumerate() {
            values[v as usize] = (mask >> i) & 1 != 0;
        }
        for &v in &reachable {
            if let Some(&(kind, x, y)) = sharing.nodes.get(&v) {
                let a = read(&values, x);
                let b = read(&values, y);
                values[v as usize] = if kind == 0 { a && b } else { a ^ b };
            }
        }
        let x = number(&values, a);
        let y = number(&values, b);
        let zero = op != 0 && y == 0;
        let result = if signed {
            let (x, y) = (x as i64, y as i64);
            match op {
                0 => x.checked_mul(y),
                1 => x.checked_div(y),
                _ => x.checked_rem(y),
            }
            .map(|v| v as u64)
        } else {
            match op {
                0 => x.checked_mul(y),
                1 => x.checked_div(y),
                _ => x.checked_rem(y),
            }
        };
        rows.push((result.unwrap_or(0), zero, !zero && result.is_none()));
    }
    fn table(c: &mut Cnf, inputs: &[Lit], values: &[bool]) -> Lit {
        if values.iter().all(|&x| x == values[0]) {
            return constant(values[0]);
        }
        let (last, rest) = inputs.split_last().expect("nonconstant table has support");
        let half = values.len() / 2;
        let low = table(c, rest, &values[..half]);
        let high = table(c, rest, &values[half..]);
        c.mux(*last, high, low)
    }
    let mut out = Vec::with_capacity(a.len());
    for i in 0..a.len() {
        out.push(table(
            c,
            &inputs,
            &rows
                .iter()
                .map(|row| (row.0 >> i) & 1 != 0)
                .collect::<Vec<_>>(),
        ));
    }
    let zero = table(c, &inputs, &rows.iter().map(|r| r.1).collect::<Vec<_>>());
    let overflow = table(c, &inputs, &rows.iter().map(|r| r.2).collect::<Vec<_>>());
    c.bounded()?;
    Ok(Some((out, zero, overflow)))
}
fn multiply(c: &mut Cnf, a: &[Lit], b: &[Lit], signed: bool) -> Result<(Bits, Lit)> {
    if let Some((v, _, overflow)) = finite_arithmetic(c, a, b, signed, 0)? {
        return Ok((v, overflow));
    }
    let n = a.len();
    let (x, y) = if signed {
        (abs(c, a), abs(c, b))
    } else {
        (a.to_vec(), b.to_vec())
    };
    let mut out = word(0, n * 2);
    for (i, &digit) in y.iter().enumerate() {
        if digit == FALSE {
            continue;
        }
        let mut row = word(0, n * 2);
        for (j, &v) in x.iter().enumerate() {
            row[i + j] = c.and(digit, v);
        }
        out = add(c, &out, &row, FALSE).0;
        c.bounded()?;
    }
    let high = c.any(out[n..].iter().copied());
    let low = out[..n].to_vec();
    if !signed {
        return Ok((low, high));
    }
    let sign = c.xor(a[n - 1], b[n - 1]);
    let lower_nonzero = c.any(low[..n - 1].iter().copied());
    let forbidden = c.or(-sign, lower_nonzero);
    let excess = c.and(low[n - 1], forbidden);
    let fault = c.or(high, excess);
    let negative = neg(c, &low);
    Ok((mux(c, sign, &negative, &low), fault))
}
fn divide(c: &mut Cnf, a: &[Lit], b: &[Lit], signed: bool, rem: bool) -> Result<(Bits, Lit, Lit)> {
    if let Some(result) = finite_arithmetic(c, a, b, signed, if rem { 2 } else { 1 })? {
        return Ok(result);
    }
    let n = a.len();
    let zero = -c.any(b.iter().copied());
    let overflow = if signed {
        let amin = equal(c, a, &word(1u128 << (n - 1), n));
        let bneg = equal(c, b, &word((1u128 << n) - 1, n));
        c.and(amin, bneg)
    } else {
        FALSE
    };
    if zero == TRUE {
        return Ok((word(0, n), TRUE, FALSE));
    }
    let (x, mut y) = if signed {
        (abs(c, a), abs(c, b))
    } else {
        (a.to_vec(), b.to_vec())
    };
    y.push(FALSE);
    let mut r = word(0, n + 1);
    let mut q = word(0, n);
    for i in (0..n).rev() {
        r.rotate_right(1);
        r[0] = x[i];
        let (diff, ge) = sub(c, &r, &y);
        q[i] = ge;
        r = mux(c, ge, &diff, &r);
        c.bounded()?;
    }
    let mut v = if rem { r[..n].to_vec() } else { q };
    if signed {
        let sign = if rem {
            a[n - 1]
        } else {
            c.xor(a[n - 1], b[n - 1])
        };
        let negative = neg(c, &v);
        v = mux(c, sign, &negative, &v);
    }
    Ok((v, zero, overflow))
}
fn shift(c: &mut Cnf, a: &[Lit], count: &[Lit], left: bool, signed: bool) -> (Bits, Lit) {
    let fault = c.any(count[6..].iter().copied());
    let mut out = a.to_vec();
    for (i, &selector) in count.iter().take(6).enumerate() {
        let k = 1usize << i;
        let fill = if !left && signed { a[63] } else { FALSE };
        let shifted: Bits = (0..64)
            .map(|j| {
                if left {
                    if j >= k {
                        out[j - k]
                    } else {
                        FALSE
                    }
                } else if j + k < 64 {
                    out[j + k]
                } else {
                    fill
                }
            })
            .collect();
        out = mux(c, selector, &shifted, &out);
    }
    (out, fault)
}
fn payload(v: &Value) -> Result<Bits> {
    let mut b = bits(v)?;
    b.resize(64, FALSE);
    Ok(b)
}
#[derive(Clone)]
struct Out {
    channel: Bits,
    value: Bits,
}
fn choose_out(c: &mut Cnf, g: Lit, a: &Out, b: &Out) -> Out {
    Out {
        channel: mux(c, g, &a.channel, &b.channel),
        value: mux(c, g, &a.value, &b.value),
    }
}
fn is_exact_value(v: &Value) -> bool {
    v.ty().is_exact()
}

pub(super) fn compile(m: &Model, prefix: &[u32], upper: Option<Key>) -> Result<Cnf> {
    let p = m.machine.program().program();
    let s = &m.root;
    if p.format != VERSION
        || p.registers.iter().any(|t| t.is_exact())
        || p.heap.ty.is_exact()
        || p.channels.iter().any(|x| x.ty.is_exact())
        || m.machine.tape().iter().any(|i| is_exact_value(&i.value))
    {
        return Err(bad("symbolic exact-number fragment unsupported"));
    }
    let heap_live = p
        .instructions
        .iter()
        .any(|i| matches!(i, Instr::Load { .. } | Instr::Store { .. }))
        || m.manifest
            .domains
            .iter()
            .any(|d| matches!(d.target, Location::Heap(_)));
    let tape_live = p
        .instructions
        .iter()
        .any(|i| matches!(i, Instr::Read { .. }));
    let emit_live = p
        .instructions
        .iter()
        .any(|i| matches!(i, Instr::Emit { .. }));
    if s.fuel > 128
        || p.instructions.len() > 128
        || p.registers.len() > 128
        || m.manifest.domains.len() > 128
        || m.manifest.domains.iter().any(|d| d.choices.len() > 32)
        || m.manifest.goal.len() > 4096
        || s.step.checked_add(s.fuel).is_none()
        || (heap_live && p.heap.capacity > 64)
        || (tape_live && m.machine.tape().len() > 64)
        || s.output.len() > 128
        || (emit_live && s.output.len() + s.fuel as usize > 128)
    {
        return Err(VerifyError::Limit);
    }
    m.bound(prefix)?;
    let mut c = Cnf::with_sharing();
    let mut choices = Vec::new();
    for (i, d) in m.manifest.domains.iter().enumerate() {
        let row: Vec<_> = (0..d.choices.len()).map(|_| c.var()).collect();
        c.clauses.push(row.clone());
        for a in 0..row.len() {
            for b in a + 1..row.len() {
                c.clauses.push(vec![-row[a], -row[b]]);
            }
        }
        if let Some(&j) = prefix.get(i) {
            c.assert(row[j as usize]);
        }
        if d.step - s.step >= s.fuel {
            c.assert(row[0]);
        }
        choices.push(row);
        c.bounded()?;
    }
    if let Some(w) = upper {
        let mut cost = [FALSE; 128];
        let mut rank_less = FALSE;
        let mut rank_equal = TRUE;
        for (i, d) in m.manifest.domains.iter().enumerate() {
            for (j, v) in d.choices.iter().enumerate() {
                c.add_cost(&mut cost, choices[i][j], v.cost());
            }
            let digit = ((w.rank / m.suffix[i + 1]) % (d.choices.len() as u128)) as usize;
            let lo = c.any(choices[i][..digit].iter().copied());
            let below = c.and(rank_equal, lo);
            rank_less = c.or(rank_less, below);
            rank_equal = c.and(rank_equal, choices[i][digit]);
            c.bounded()?;
        }
        let (lo, eq) = c.compare_constant(&cost, w.cost);
        let tie = c.and(eq, rank_less);
        let better = c.or(lo, tie);
        c.assert(better);
    }
    let mut regs = s.registers.iter().map(bits).collect::<Result<Vec<_>>>()?;
    let mut heap = if heap_live {
        (0..p.heap.capacity)
            .map(|i| bits(s.heap.get(&i).unwrap_or(&p.heap.default)))
            .collect::<Result<Vec<_>>>()?
    } else {
        Vec::new()
    };
    let mut cursor = word(u128::from(s.cursor), 64);
    let slots = s.output.len() + if emit_live { s.fuel as usize } else { 0 };
    let mut output = vec![
        Out {
            channel: word(0, 32),
            value: word(0, 64)
        };
        slots
    ];
    for (i, v) in s.output.iter().enumerate() {
        output[i] = Out {
            channel: word(u128::from(v.channel), 32),
            value: payload(&v.value)?,
        };
    }
    let mut length: Vec<_> = (0..=slots).map(|i| constant(i == s.output.len())).collect();
    let mut pc: Vec<_> = (0..p.instructions.len())
        .map(|i| constant(i == s.pc as usize))
        .collect();
    let mut states = [FALSE; 10];
    states[status_index(s.status)] = TRUE;
    let mut running_history = vec![states[0]];
    for t in 0..s.fuel {
        let running = states[0];
        for (i, d) in m.manifest.domains.iter().enumerate() {
            if d.step != s.step + t {
                continue;
            }
            c.clauses.push(vec![choices[i][0], running]);
            let old = match d.target {
                Location::Register(r) => &mut regs[r as usize],
                Location::Heap(h) => &mut heap[h as usize],
                Location::Cursor => return Err(bad("symbolic cursor edit")),
            };
            for (j, ch) in d.choices.iter().enumerate().skip(1) {
                if let super::super::Choice::Set { value, .. } = ch {
                    let edit = c.and(running, choices[i][j]);
                    *old = mux(&mut c, edit, &bits(value)?, old);
                }
            }
        }
        let mut nr = regs.clone();
        let mut nh = heap.clone();
        let mut nc = cursor.clone();
        let mut no = output.clone();
        let mut nl = length.clone();
        let mut np: Vec<_> = pc.iter().map(|&x| c.and(-running, x)).collect();
        let mut alive = FALSE;
        for (i, op) in p.instructions.iter().enumerate() {
            use Instr::*;
            let a = c.and(running, pc[i]);
            if a == FALSE {
                continue;
            }
            let r = |n: u32| regs[n as usize].as_slice();
            let signed = |n: u32| p.registers[n as usize] == Ty::I64;
            let mut write = None;
            let mut heap_write = None;
            let mut read_advance = false;
            let mut emit = None;
            let mut faults: Vec<(usize, Lit)> = Vec::new();
            let mut successors = Vec::new();
            match op {
                Nop {} => {}
                Const { dst, value } => write = Some((*dst, bits(value)?)),
                Mov { dst, src } => write = Some((*dst, r(*src).to_vec())),
                Add { dst, lhs, rhs } | Sub { dst, lhs, rhs } => {
                    let (v, f) = check_add(
                        &mut c,
                        r(*lhs),
                        r(*rhs),
                        signed(*dst),
                        matches!(op, Sub { .. }),
                    );
                    write = Some((*dst, v));
                    faults.push((4, f));
                }
                Mul { dst, lhs, rhs } => {
                    let (v, f) = multiply(&mut c, r(*lhs), r(*rhs), signed(*dst))?;
                    write = Some((*dst, v));
                    faults.push((4, f));
                }
                Div { dst, lhs, rhs } | Rem { dst, lhs, rhs } => {
                    let (v, z, o) = divide(
                        &mut c,
                        r(*lhs),
                        r(*rhs),
                        signed(*dst),
                        matches!(op, Rem { .. }),
                    )?;
                    write = Some((*dst, v));
                    faults.push((5, z));
                    faults.push((4, o));
                }
                Neg { dst, src } => {
                    write = Some((*dst, neg(&mut c, r(*src))));
                    faults.push((4, equal(&mut c, r(*src), &word(1u128 << 63, 64))));
                }
                And { dst, lhs, rhs } | Or { dst, lhs, rhs } | Xor { dst, lhs, rhs } => {
                    let v = r(*lhs)
                        .iter()
                        .zip(r(*rhs))
                        .map(|(&x, &y)| match op {
                            And { .. } => c.and(x, y),
                            Or { .. } => c.or(x, y),
                            _ => c.xor(x, y),
                        })
                        .collect();
                    write = Some((*dst, v));
                }
                Not { dst, src } => write = Some((*dst, r(*src).iter().map(|x| -x).collect())),
                Shl { dst, value, count } | Shr { dst, value, count } => {
                    let (v, f) = shift(
                        &mut c,
                        r(*value),
                        r(*count),
                        matches!(op, Shl { .. }),
                        signed(*dst),
                    );
                    write = Some((*dst, v));
                    faults.push((6, f));
                }
                Eq { dst, lhs, rhs }
                | Ne { dst, lhs, rhs }
                | Lt { dst, lhs, rhs }
                | Le { dst, lhs, rhs }
                | Gt { dst, lhs, rhs }
                | Ge { dst, lhs, rhs } => {
                    let cmp = match op {
                        Eq { .. } => Cmp::Eq,
                        Ne { .. } => Cmp::Ne,
                        Lt { .. } => Cmp::Lt,
                        Le { .. } => Cmp::Le,
                        Gt { .. } => Cmp::Gt,
                        _ => Cmp::Ge,
                    };
                    write = Some((
                        *dst,
                        vec![compare(&mut c, cmp, r(*lhs), r(*rhs), signed(*lhs))],
                    ));
                }
                Select { dst, cond, yes, no } => {
                    write = Some((*dst, mux(&mut c, r(*cond)[0], r(*yes), r(*no))))
                }
                Load { dst, index } | Store { index, src: dst } => {
                    let guards: Vec<_> = (0..p.heap.capacity)
                        .map(|j| equal(&mut c, r(*index), &word(u128::from(j), 64)))
                        .collect();
                    let valid = c.any(guards.iter().copied());
                    faults.push((7, -valid));
                    if matches!(op, Load { .. }) {
                        let mut v = bits(&p.heap.default)?;
                        for (g, x) in guards.iter().zip(&heap) {
                            v = mux(&mut c, *g, x, &v);
                        }
                        write = Some((*dst, v));
                    } else {
                        heap_write = Some((guards, r(*dst).to_vec()));
                    }
                }
                Read { dst, channel } => {
                    let mut present = FALSE;
                    let mut matched = FALSE;
                    let mut v = word(0, r(*dst).len());
                    for (j, item) in m.machine.tape().iter().enumerate() {
                        let g = equal(&mut c, &cursor, &word(j as u128, 64));
                        present = c.or(present, g);
                        if item.channel == *channel
                            && item.value.ty() == p.channels[*channel as usize].ty
                        {
                            matched = c.or(matched, g);
                            v = mux(&mut c, g, &bits(&item.value)?, &v);
                        }
                    }
                    faults.push((8, -present));
                    faults.push((9, c.and(present, -matched)));
                    write = Some((*dst, v));
                    read_advance = true;
                }
                Emit { channel, src } => {
                    let mut value = r(*src).to_vec();
                    value.resize(64, FALSE);
                    emit = Some(Out {
                        channel: word(u128::from(*channel), 32),
                        value,
                    });
                }
                Br { cond, yes, no } => {
                    successors.push((*yes as usize, c.and(a, r(*cond)[0])));
                    successors.push((*no as usize, c.and(a, -r(*cond)[0])));
                }
                Jmp { target } => successors.push((*target as usize, a)),
                Assert { cond } => faults.push((2, -r(*cond)[0])),
                Halt {} => faults.push((1, TRUE)),
            }
            let mut good = a;
            for (status, fault) in faults {
                // First fault wins; operations with two possible faults use reference order.
                let f = c.and(good, fault);
                states[status] = c.or(states[status], f);
                np[i] = c.or(np[i], f);
                good = c.and(good, -fault);
            }
            if let Some((dst, v)) = write {
                let dst = dst as usize;
                nr[dst] = mux(&mut c, good, &v, &nr[dst]);
            }
            if let Some((guards, v)) = heap_write {
                for (j, g) in guards.into_iter().enumerate() {
                    let write = c.and(good, g);
                    nh[j] = mux(&mut c, write, &v, &nh[j]);
                }
            }
            if read_advance {
                let next = add(&mut c, &cursor, &word(1, 64), FALSE).0;
                nc = mux(&mut c, good, &next, &nc);
            }
            if let Some(v) = emit {
                for j in 0..slots {
                    let g = c.and(good, length[j]);
                    no[j] = choose_out(&mut c, g, &v, &no[j]);
                }
                for j in 0..=slots {
                    nl[j] = c.mux(good, if j == 0 { FALSE } else { length[j - 1] }, nl[j]);
                }
            }
            if successors.is_empty() {
                if good != FALSE {
                    np[i + 1] = c.or(np[i + 1], good);
                }
            } else {
                for (j, g) in successors {
                    np[j] = c.or(np[j], g);
                }
            }
            alive = c.or(alive, good);
            c.bounded()?;
        }
        if t + 1 == s.fuel {
            states[3] = c.or(states[3], alive);
            states[0] = FALSE;
        } else {
            states[0] = alive;
        }
        running_history.push(states[0]);
        regs = nr;
        heap = nh;
        cursor = nc;
        output = no;
        length = nl;
        pc = np;
        c.bounded()?;
    }
    let allowed = c.any(m.manifest.allowed.iter().map(|v| states[status_index(*v)]));
    c.assert(allowed);
    let mut stop = vec![-running_history[0]];
    for k in 1..running_history.len() {
        stop.push(c.and(running_history[k - 1], -running_history[k]));
    }
    let mut stack: Vec<Lit> = Vec::new();
    for e in &m.manifest.goal {
        let v = match e {
            Expr::Bool(x) => constant(*x),
            Expr::Status(x) => states[status_index(*x)],
            Expr::Step(op, x) => c.any(
                stop.iter()
                    .enumerate()
                    .filter(|(k, _)| op.test(s.step + *k as u64, *x))
                    .map(|(_, x)| *x),
            ),
            Expr::Fuel(op, x) => c.any(
                stop.iter()
                    .enumerate()
                    .filter(|(k, _)| op.test(s.fuel - *k as u64, *x))
                    .map(|(_, x)| *x),
            ),
            Expr::Pc(op, x) => c.any(
                pc.iter()
                    .enumerate()
                    .filter(|(k, _)| op.test(*k as u32, *x))
                    .map(|(_, x)| *x),
            ),
            Expr::OutputLen(op, x) => c.any(
                length
                    .iter()
                    .enumerate()
                    .filter(|(k, _)| op.test(*k as u64, *x))
                    .map(|(_, x)| *x),
            ),
            Expr::Output { index, item } => {
                if let Ok(j) = usize::try_from(*index) {
                    if j < slots {
                        let present = c.any(length[j + 1..].iter().copied());
                        if let Some(item) = item {
                            let ch = equal(
                                &mut c,
                                &output[j].channel,
                                &word(u128::from(item.channel), 32),
                            );
                            let v = equal(&mut c, &output[j].value, &payload(&item.value)?);
                            let both = c.and(ch, v);
                            c.and(present, both)
                        } else {
                            -present
                        }
                    } else {
                        constant(item.is_none())
                    }
                } else {
                    constant(item.is_none())
                }
            }
            Expr::Cell {
                location,
                cmp,
                value,
            } => {
                let actual = match location {
                    Location::Register(r) => regs[*r as usize].clone(),
                    Location::Heap(h) if heap_live => heap[*h as usize].clone(),
                    Location::Heap(h) => bits(s.heap.get(h).unwrap_or(&p.heap.default))?,
                    Location::Cursor => cursor.clone(),
                };
                compare(&mut c, *cmp, &actual, &bits(value)?, value.ty() == Ty::I64)
            }
            Expr::Not => -stack.pop().ok_or(bad("symbolic goal stack"))?,
            Expr::And | Expr::Or => {
                let b = stack.pop().ok_or(bad("symbolic goal stack"))?;
                let a = stack.pop().ok_or(bad("symbolic goal stack"))?;
                if matches!(e, Expr::And) {
                    c.and(a, b)
                } else {
                    c.or(a, b)
                }
            }
        };
        stack.push(v);
        c.bounded()?;
    }
    c.assert(stack.pop().ok_or(bad("symbolic goal stack"))?);
    c.bounded()?;
    Ok(c)
}

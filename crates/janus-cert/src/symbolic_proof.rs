//! Checked propositional UNSAT leaves. The verifier regenerates CNF from the validated
//! binding, not from solver-provided clauses. Bounded fixed-width v1 guest semantics.
mod bitvector;
use super::{
    bad, Binding, Claim, Cmp, Expr, Header, Key, Leaf, Limits, Model, Record, Result, Verdict,
    VerifyError, Witness, Writer,
};
use janus_ir::{Instr, Ty, Value, VERSION};
use janus_ref::{Location, Status};
use std::collections::BTreeMap;
const TRUE: i32 = 1;
const FALSE: i32 = -TRUE;
const MAX_VARIABLES: i32 = 65_536;
const MAX_CLAUSES: usize = 262_144;
const MAX_ADDITIONS: usize = 65_536;
const MAX_PROOF_LITERALS: usize = 1_048_576;
pub(crate) const WORK: u64 = 100_000_000;
type Lit = i32;

#[derive(Clone, Debug, Default)]
struct GateSharing {
    memo: BTreeMap<(u8, Lit, Lit), Lit>,
    nodes: BTreeMap<Lit, (u8, Lit, Lit)>,
}
#[derive(Clone, Debug)]
struct Cnf {
    vars: i32,
    clauses: Vec<Vec<Lit>>,
    sharing: Option<GateSharing>,
}
impl Cnf {
    fn new() -> Self {
        Self {
            vars: 1,
            clauses: vec![vec![TRUE]],
            sharing: None,
        }
    }
    fn with_sharing() -> Self {
        let mut c = Self::new();
        c.sharing = Some(GateSharing::default());
        c
    }
    fn var(&mut self) -> Lit {
        self.vars += 1;
        self.vars
    }
    fn assert(&mut self, a: Lit) {
        self.clauses.push(vec![a]);
    }
    fn and(&mut self, a: Lit, b: Lit) -> Lit {
        if a == FALSE || b == FALSE || a == -b {
            return FALSE;
        }
        if a == TRUE || a == b {
            return b;
        }
        if b == TRUE {
            return a;
        }
        let key = (0, a.min(b), a.max(b));
        if let Some(v) = self.sharing.as_ref().and_then(|s| s.memo.get(&key)) {
            return *v;
        }
        let v = self.var();
        if let Some(s) = &mut self.sharing {
            s.memo.insert(key, v);
            s.nodes.insert(v, key);
        }
        self.clauses
            .extend([vec![-v, a], vec![-v, b], vec![v, -a, -b]]);
        v
    }
    fn or(&mut self, a: Lit, b: Lit) -> Lit {
        -self.and(-a, -b)
    }
    fn xor(&mut self, a: Lit, b: Lit) -> Lit {
        if a == b {
            return FALSE;
        }
        if a == -b {
            return TRUE;
        }
        if a == FALSE {
            return b;
        }
        if b == FALSE {
            return a;
        }
        if a == TRUE {
            return -b;
        }
        if b == TRUE {
            return -a;
        }
        let key = (1, a.min(b), a.max(b));
        if let Some(v) = self.sharing.as_ref().and_then(|s| s.memo.get(&key)) {
            return *v;
        }
        let v = self.var();
        if let Some(s) = &mut self.sharing {
            s.memo.insert(key, v);
            s.nodes.insert(v, key);
        }
        self.clauses.extend([
            vec![-a, -b, -v],
            vec![a, b, -v],
            vec![-a, b, v],
            vec![a, -b, v],
        ]);
        v
    }
    fn mux(&mut self, c: Lit, a: Lit, b: Lit) -> Lit {
        if a == b {
            return a;
        }
        if c == TRUE {
            return a;
        }
        if c == FALSE {
            return b;
        }
        let x = self.and(c, a);
        let y = self.and(-c, b);
        self.or(x, y)
    }
    fn any(&mut self, xs: impl IntoIterator<Item = Lit>) -> Lit {
        xs.into_iter().fold(FALSE, |a, b| self.or(a, b))
    }
    fn bounded(&self) -> Result<()> {
        if self.vars > MAX_VARIABLES || self.clauses.len() > MAX_CLAUSES {
            Err(VerifyError::Limit)
        } else {
            Ok(())
        }
    }
    // Add a conditionally selected unsigned 128-bit constant. Domain validation
    // guarantees that the sum of all maximum costs fits u128.
    fn add_cost(&mut self, bits: &mut [Lit; 128], selected: Lit, cost: u128) {
        if cost == 0 {
            return;
        }
        let mut carry = FALSE;
        for (i, bit) in bits.iter_mut().enumerate() {
            let b = if (cost >> i) & 1 == 1 {
                selected
            } else {
                FALSE
            };
            let ab = self.xor(*bit, b);
            let sum = self.xor(ab, carry);
            let x = self.and(*bit, b);
            let y = self.and(ab, carry);
            carry = self.or(x, y);
            *bit = sum;
        }
        // Validated maximum cost excludes overflow. Constrain it as defense in depth.
        self.assert(-carry);
    }
    fn compare_constant(&mut self, bits: &[Lit; 128], value: u128) -> (Lit, Lit) {
        let mut less = FALSE;
        let mut equal = TRUE;
        for (i, &bit) in bits.iter().enumerate().rev() {
            if (value >> i) & 1 == 1 {
                let x = self.and(equal, -bit);
                less = self.or(less, x);
                equal = self.and(equal, bit);
            } else {
                equal = self.and(equal, -bit);
            }
        }
        (less, equal)
    }
}
fn constant(v: bool) -> Lit {
    if v {
        TRUE
    } else {
        FALSE
    }
}
fn boolean(v: &Value) -> Result<Lit> {
    match v {
        Value::Bool(b) => Ok(constant(*b)),
        _ => Err(bad("symbolic non-Boolean register")),
    }
}
fn status_index(s: Status) -> usize {
    use janus_ref::Fault;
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
fn supported(m: &Model) -> bool {
    let code = m.machine.program().program();
    code.format == VERSION
        && code.registers.iter().all(|t| *t == Ty::Bool)
        && code.instructions.iter().all(|i| {
            matches!(
                i,
                Instr::Nop {}
                    | Instr::Const { .. }
                    | Instr::Mov { .. }
                    | Instr::And { .. }
                    | Instr::Or { .. }
                    | Instr::Xor { .. }
                    | Instr::Not { .. }
                    | Instr::Eq { .. }
                    | Instr::Ne { .. }
                    | Instr::Select { .. }
                    | Instr::Br { .. }
                    | Instr::Jmp { .. }
                    | Instr::Assert { .. }
                    | Instr::Halt {}
            )
        })
        && m.manifest
            .domains
            .iter()
            .all(|d| matches!(d.target, Location::Register(_)))
}
// Independent finite Boolean transition compiler. Prefix selects a contiguous
// mixed-radix subtree. An upper key means strictly better than the replayed witness.
fn compile(m: &Model, prefix: &[u32], upper: Option<Key>) -> Result<Cnf> {
    if !supported(m) {
        return bitvector::compile(m, prefix, upper);
    }
    let code = m.machine.program().program();
    let root = &m.root;
    if root.fuel > 128
        || code.instructions.len() > 128
        || code.registers.len() > 128
        || m.manifest.domains.len() > 128
        || m.manifest.goal.len() > 4096
        || root.step.checked_add(root.fuel).is_none()
    {
        return Err(VerifyError::Limit);
    }
    m.bound(prefix)?;
    let mut cnf = Cnf::new();
    let mut choices = Vec::new();
    for (i, d) in m.manifest.domains.iter().enumerate() {
        let row: Vec<_> = (0..d.choices.len()).map(|_| cnf.var()).collect();
        cnf.clauses.push(row.clone());
        for a in 0..row.len() {
            for b in a + 1..row.len() {
                cnf.clauses.push(vec![-row[a], -row[b]]);
            }
        }
        if let Some(&j) = prefix.get(i) {
            cnf.assert(row[j as usize]);
        }
        if d.step - root.step >= root.fuel {
            cnf.assert(row[0]);
        }
        choices.push(row);
    }
    if let Some(w) = upper {
        let mut bits = [FALSE; 128];
        let mut rank_less = FALSE;
        let mut rank_equal = TRUE;
        for (i, d) in m.manifest.domains.iter().enumerate() {
            for (j, c) in d.choices.iter().enumerate() {
                cnf.add_cost(&mut bits, choices[i][j], c.cost());
            }
            let digit = ((w.rank / m.suffix[i + 1]) % (d.choices.len() as u128)) as usize;
            let lo = cnf.any(choices[i][..digit].iter().copied());
            let below = cnf.and(rank_equal, lo);
            rank_less = cnf.or(rank_less, below);
            rank_equal = cnf.and(rank_equal, choices[i][digit]);
            cnf.bounded()?;
        }
        let (lo, eq) = cnf.compare_constant(&bits, w.cost);
        let tie = cnf.and(eq, rank_less);
        let better = cnf.or(lo, tie);
        cnf.assert(better);
    }
    let mut regs = root
        .registers
        .iter()
        .map(boolean)
        .collect::<Result<Vec<_>>>()?;
    let mut pc: Vec<_> = (0..code.instructions.len())
        .map(|i| constant(i == root.pc as usize))
        .collect();
    let mut states = [FALSE; 10];
    states[status_index(root.status)] = TRUE;
    let mut running_history = vec![states[0]];
    for t in 0..root.fuel {
        let running = states[0];
        for (i, d) in m.manifest.domains.iter().enumerate() {
            if d.step != root.step + t {
                continue;
            }
            let Location::Register(r) = d.target else {
                return Err(bad("symbolic target"));
            };
            let r = r as usize;
            cnf.clauses.push(vec![choices[i][0], running]);
            for (j, ch) in d.choices.iter().enumerate().skip(1) {
                if let super::Choice::Set { value, .. } = ch {
                    let edit = cnf.and(running, choices[i][j]);
                    regs[r] = cnf.mux(edit, boolean(value)?, regs[r]);
                }
            }
        }
        // Every operation sees the same edited pre-step register bank.
        let mut next_regs = regs.clone();
        let mut next_pc: Vec<_> = pc.iter().map(|&x| cnf.and(-running, x)).collect();
        let mut alive = FALSE;
        let mut halt = FALSE;
        let mut fail = FALSE;
        for (i, op) in code.instructions.iter().enumerate() {
            use Instr::*;
            let a = cnf.and(running, pc[i]);
            let r = |n: u32| regs[n as usize];
            let mut write = None;
            let mut successors = Vec::new();
            let mut success = a;
            match op {
                Nop {} => {}
                Const { dst, value } => write = Some((*dst, boolean(value)?)),
                Mov { dst, src } => write = Some((*dst, r(*src))),
                And { dst, lhs, rhs } => write = Some((*dst, cnf.and(r(*lhs), r(*rhs)))),
                Or { dst, lhs, rhs } => write = Some((*dst, cnf.or(r(*lhs), r(*rhs)))),
                Xor { dst, lhs, rhs } | Ne { dst, lhs, rhs } => {
                    write = Some((*dst, cnf.xor(r(*lhs), r(*rhs))))
                }
                Eq { dst, lhs, rhs } => write = Some((*dst, -cnf.xor(r(*lhs), r(*rhs)))),
                Not { dst, src } => write = Some((*dst, -r(*src))),
                Select { dst, cond, yes, no } => {
                    write = Some((*dst, cnf.mux(r(*cond), r(*yes), r(*no))))
                }
                Br { cond, yes, no } => {
                    successors.push((*yes as usize, cnf.and(a, r(*cond))));
                    successors.push((*no as usize, cnf.and(a, -r(*cond))));
                }
                Jmp { target } => successors.push((*target as usize, a)),
                Assert { cond } => {
                    let f = cnf.and(a, -r(*cond));
                    fail = cnf.or(fail, f);
                    success = cnf.and(a, r(*cond));
                    successors.push((i, f));
                    successors.push((i + 1, success));
                }
                Halt {} => {
                    halt = cnf.or(halt, a);
                    success = FALSE;
                    successors.push((i, a));
                }
                _ => return Err(bad("symbolic instruction")),
            }
            if let Some((dst, v)) = write {
                let dst = dst as usize;
                next_regs[dst] = cnf.mux(a, v, next_regs[dst]);
            }
            if successors.is_empty() {
                successors.push((i + 1, a));
            }
            for (target, guard) in successors {
                next_pc[target] = cnf.or(next_pc[target], guard);
            }
            alive = cnf.or(alive, success);
        }
        states[1] = cnf.or(states[1], halt);
        states[2] = cnf.or(states[2], fail);
        if t + 1 == root.fuel {
            states[3] = cnf.or(states[3], alive);
            states[0] = FALSE;
        } else {
            states[0] = alive;
        }
        running_history.push(states[0]);
        regs = next_regs;
        pc = next_pc;
        cnf.bounded()?;
    }
    let allowed = cnf.any(m.manifest.allowed.iter().map(|s| states[status_index(*s)]));
    cnf.assert(allowed);
    // Stop time k means running at k-1 and not running at k. At k=0 the
    // anchor was already terminal. Guest step/fuel count even a failed ASSERT/HALT.
    let mut stop = vec![-running_history[0]];
    for k in 1..running_history.len() {
        stop.push(cnf.and(running_history[k - 1], -running_history[k]));
    }
    let mut stack: Vec<Lit> = Vec::new();
    for e in &m.manifest.goal {
        let a = match e {
            Expr::Bool(v) => constant(*v),
            Expr::Status(v) => states[status_index(*v)],
            Expr::Step(c, v) => cnf.any(
                stop.iter()
                    .enumerate()
                    .filter(|(k, _)| c.test(root.step + *k as u64, *v))
                    .map(|(_, x)| *x),
            ),
            Expr::Fuel(c, v) => cnf.any(
                stop.iter()
                    .enumerate()
                    .filter(|(k, _)| c.test(root.fuel - *k as u64, *v))
                    .map(|(_, x)| *x),
            ),
            Expr::Pc(c, v) => cnf.any(
                pc.iter()
                    .enumerate()
                    .filter(|(k, _)| c.test(*k as u32, *v))
                    .map(|(_, x)| *x),
            ),
            Expr::OutputLen(c, v) => constant(c.test(root.output.len() as u64, *v)),
            Expr::Output { index, item } => constant(
                usize::try_from(*index)
                    .ok()
                    .and_then(|i| root.output.get(i))
                    == item.as_ref(),
            ),
            Expr::Cell {
                location,
                cmp,
                value,
            } => match location {
                Location::Register(i) => {
                    let same = if boolean(value)? == TRUE {
                        regs[*i as usize]
                    } else {
                        -regs[*i as usize]
                    };
                    match cmp {
                        Cmp::Eq => same,
                        Cmp::Ne => -same,
                        _ => return Err(bad("symbolic bool compare")),
                    }
                }
                Location::Cursor => constant(cmp.value(Value::U64(root.cursor), value.clone())),
                Location::Heap(i) => constant(cmp.value(
                    root.heap.get(i).unwrap_or(&code.heap.default).clone(),
                    value.clone(),
                )),
            },
            Expr::Not => -stack.pop().ok_or(bad("symbolic goal stack"))?,
            Expr::And | Expr::Or => {
                let b = stack.pop().ok_or(bad("symbolic goal stack"))?;
                let a = stack.pop().ok_or(bad("symbolic goal stack"))?;
                if matches!(e, Expr::And) {
                    cnf.and(a, b)
                } else {
                    cnf.or(a, b)
                }
            }
        };
        stack.push(a);
    }
    cnf.assert(stack.pop().ok_or(bad("symbolic goal stack"))?);
    cnf.bounded()?;
    Ok(cnf)
}
fn spend(work: &mut u64, n: u64) -> Result<()> {
    *work = work.checked_sub(n).ok_or(VerifyError::Limit)?;
    Ok(())
}
fn index(l: Lit, vars: i32) -> Result<usize> {
    let n = l.checked_abs().ok_or(bad("RUP literal overflow"))?;
    if n == 0 || n > vars {
        return Err(bad("RUP literal range"));
    }
    Ok(n as usize)
}
fn assign(values: &mut [i8], l: Lit) -> bool {
    let idx = l.unsigned_abs() as usize;
    let v = if l > 0 { 1 } else { -1 };
    if values[idx] == -v {
        return false;
    }
    values[idx] = v;
    true
}
fn truth(values: &[i8], l: Lit) -> i8 {
    values[l.unsigned_abs() as usize] * if l > 0 { 1 } else { -1 }
}
enum Propagation {
    Conflict,
    Stable(Vec<i8>),
}
// A deliberately small trusted RUP engine; no external solver, no unchecked
// deletion, no guessed implication. Every literal inspection is budgeted.
fn propagate(cnf: &Cnf, assumptions: &[Lit], work: &mut u64) -> Result<Propagation> {
    let mut values = vec![0; cnf.vars as usize + 1];
    spend(work, values.len() as u64)?;
    for &l in assumptions {
        index(l, cnf.vars)?;
        if !assign(&mut values, l) {
            return Ok(Propagation::Conflict);
        }
    }
    loop {
        let mut changed = false;
        for clause in &cnf.clauses {
            spend(work, 1 + clause.len() as u64)?;
            let mut unit = 0;
            let mut unassigned = 0;
            let mut sat = false;
            for &l in clause {
                match truth(&values, l) {
                    1 => {
                        sat = true;
                        break;
                    }
                    0 => {
                        unit = l;
                        unassigned += 1;
                    }
                    _ => {}
                }
            }
            if sat {
                continue;
            }
            if unassigned == 0 {
                return Ok(Propagation::Conflict);
            }
            if unassigned == 1 {
                if !assign(&mut values, unit) {
                    return Ok(Propagation::Conflict);
                }
                changed = true;
            }
        }
        if !changed {
            return Ok(Propagation::Stable(values));
        }
    }
}
fn validate_addition(cnf: &Cnf, clause: &[Lit], work: &mut u64) -> Result<()> {
    if clause.len() > 256 || clause.windows(2).any(|p| p[0] >= p[1]) {
        return Err(bad("RUP clause order/size"));
    }
    for &l in clause {
        index(l, cnf.vars)?;
        if clause.binary_search(&-l).is_ok() {
            return Err(bad("RUP tautology"));
        }
    }
    let neg: Vec<_> = clause.iter().map(|x| -x).collect();
    if !matches!(propagate(cnf, &neg, work)?, Propagation::Conflict) {
        return Err(bad("RUP implication"));
    }
    Ok(())
}
pub(crate) fn check(
    m: &Model,
    prefix: &[u32],
    upper: Option<Key>,
    additions: &[Vec<Lit>],
    work: &mut u64,
) -> Result<()> {
    if additions.is_empty()
        || additions.len() > MAX_ADDITIONS
        || additions.last().is_none_or(|c| !c.is_empty())
    {
        return Err(bad("RUP proof shape"));
    }
    let mut cnf = compile(m, prefix, upper)?;
    let mut total = 0usize;
    for (i, clause) in additions.iter().enumerate() {
        if clause.is_empty() && i + 1 != additions.len() {
            return Err(bad("RUP premature empty"));
        }
        total = total.checked_add(clause.len()).ok_or(VerifyError::Limit)?;
        if total > MAX_PROOF_LITERALS {
            return Err(VerifyError::Limit);
        }
        validate_addition(&cnf, clause, work)?;
        cnf.clauses.push(clause.clone());
    }
    Ok(())
}
// Untrusted proof producer. DPLL branches and conflict clauses produce a RUP
// derivation: negated decisions are RUP at a propagation conflict, and a
// parent clause is RUP once both child clauses have been learned.
fn prove_dpll(
    cnf: &mut Cnf,
    decisions: &mut Vec<Lit>,
    proof: &mut Vec<Vec<Lit>>,
    work: &mut u64,
) -> Result<bool> {
    if decisions.len() > 256 || proof.len() >= MAX_ADDITIONS {
        return Err(VerifyError::Limit);
    }
    let result = propagate(cnf, decisions, work)?;
    if let Propagation::Stable(values) = result {
        let mut choice = None;
        for clause in &cnf.clauses {
            spend(work, 1 + clause.len() as u64)?;
            if clause.iter().any(|&l| truth(&values, l) == 1) {
                continue;
            }
            choice = clause.iter().copied().find(|&l| truth(&values, l) == 0);
            if choice.is_some() {
                break;
            }
        }
        let Some(l) = choice else {
            return Ok(false);
        };
        for branch in [l, -l] {
            decisions.push(branch);
            let unsat = prove_dpll(cnf, decisions, proof, work)?;
            decisions.pop();
            if !unsat {
                return Ok(false);
            }
        }
    }
    let mut clause: Vec<_> = decisions.iter().map(|x| -x).collect();
    clause.sort_unstable();
    validate_addition(cnf, &clause, work)?;
    if proof.len() >= MAX_ADDITIONS {
        return Err(VerifyError::Limit);
    }
    proof.push(clause.clone());
    cnf.clauses.push(clause);
    Ok(true)
}
/// Diagnostic export of the exact formula the verifier regenerates.
pub fn export_cnf(binding: &Binding, limits: Limits) -> Result<(i32, Vec<Vec<i32>>)> {
    let mut guest = limits.max_guest_steps;
    let m = Model::new(binding.clone(), limits, &mut guest)?;
    let c = compile(&m, &[], None)?;
    Ok((c.vars, c.clauses))
}

/// Produces a portable, independently checked certificate for the supported
/// fragment, or None when a counterexample/SAT model exists. Resource limits
/// and unsupported programs return errors, never a proof.
pub fn prove(
    binding: &Binding,
    witness: Option<Witness>,
    limits: Limits,
) -> Result<Option<Vec<u8>>> {
    let mut guest = limits.max_guest_steps;
    let m = Model::new(binding.clone(), limits, &mut guest)?;
    let upper = if let Some(w) = &witness {
        let (key, _) = m.bound(&w.choices)?;
        if key != w.key
            || m.schedule(&w.choices)? != w.edits
            || m.replay(&w.choices, &mut guest)? != super::Outcome::Goal(w.outcome_digest)
        {
            return Err(bad("symbolic witness"));
        }
        Some(key)
    } else {
        None
    };
    let mut cnf = compile(&m, &[], upper)?;
    let mut additions = Vec::new();
    let mut work = WORK;
    if !prove_dpll(&mut cnf, &mut Vec::new(), &mut additions, &mut work)? {
        return Ok(None);
    }
    let claim = if witness.is_some() {
        Claim::Optimal
    } else {
        Claim::Infeasible
    };
    let mut writer = Writer::new(Vec::new(), binding, &Header { claim, witness })
        .map_err(|_| VerifyError::Io)?;
    writer
        .record(&Record {
            prefix: vec![],
            bound: Key { cost: 0, rank: 0 },
            leaf: Leaf::SymbolicUnsat { additions },
        })
        .map_err(|_| VerifyError::Io)?;
    let bytes = writer.finish().map_err(|_| VerifyError::Io)?;
    match super::verify(bytes.as_slice(), limits, Some(binding)) {
        Verdict::Verified(v) if v.claim == claim => Ok(Some(bytes)),
        Verdict::Unknown => Err(VerifyError::Limit),
        _ => Err(bad("generated symbolic proof did not verify")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn rup_conflict_and_invalid_addition() {
        let cnf = Cnf {
            vars: 3,
            clauses: vec![vec![1], vec![2, 3], vec![2, -3], vec![-2, 3], vec![-2, -3]],
            sharing: None,
        };
        let mut work = WORK;
        assert!(validate_addition(&cnf, &[], &mut work).is_err());
        let mut c = cnf.clone();
        let mut proof = vec![];
        assert!(prove_dpll(&mut c, &mut vec![], &mut proof, &mut work).unwrap());
        assert_eq!(proof.last(), Some(&vec![]));
        let mut c = cnf;
        for x in proof {
            validate_addition(&c, &x, &mut work).unwrap();
            c.clauses.push(x);
        }
        let sat = Cnf {
            vars: 2,
            clauses: vec![vec![1], vec![2]],
            sharing: None,
        };
        assert!(validate_addition(&sat, &[], &mut work).is_err());
        assert!(validate_addition(&sat, &[i32::MIN], &mut work).is_err());
    }
}

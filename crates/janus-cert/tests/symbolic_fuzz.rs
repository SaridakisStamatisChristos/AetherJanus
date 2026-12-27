//! Seeded differential fuzzing of symbolic certificates.
//!
//! Random small problems are solved by brute force on the reference
//! interpreter, with a goal evaluator written here rather than shared with the
//! crate. `prove` must then certify exactly the true statements: infeasibility
//! when nothing reaches the goal, and optimality for the best witness only.
//!
//! `JANUS_FUZZ_CASES` scales the ignored long run; failures print their seed.
use janus_cert::{symbolic_proof::prove, *};
use janus_ir::{Channel, Heap, Instr, Program, Ty, Value as V, VerifiedProgram, VERSION};
use janus_ref::{encode_tape, Fault, Item, Location as L, Machine, State, Status};
use std::{cmp::Ordering, collections::BTreeMap};

#[derive(Clone, Copy, Debug, PartialEq)]
enum Mode {
    /// All fixed-width types and instructions (bit-vector compiler).
    Mixed,
    /// Boolean registers only (the separate Boolean compiler).
    Boolean,
    /// Operands with more than ten free inputs, so MUL/DIV/REM use the bitwise
    /// circuit instead of exact finite-support synthesis.
    WideArithmetic,
}
struct Rng(u64);
impl Rng {
    fn new(mode: Mode, case: u64) -> Self {
        Self((case + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ ((mode as u64 + 1) << 56))
    }
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 20) % n
    }
    fn one_in(&mut self, n: u64) -> bool {
        self.below(n) == 0
    }
    fn pick<T: Clone>(&mut self, v: &[T]) -> T {
        v[self.below(v.len() as u64) as usize].clone()
    }
}
const MIXED: [Ty; 7] = [
    Ty::I64,
    Ty::I64,
    Ty::I64,
    Ty::U64,
    Ty::U64,
    Ty::Bool,
    Ty::Bool,
];
const STOPPED: [Status; 9] = [
    Status::Halted,
    Status::AssertFailed,
    Status::FuelExhausted,
    Status::Fault(Fault::Overflow),
    Status::Fault(Fault::DivideByZero),
    Status::Fault(Fault::InvalidShift),
    Status::Fault(Fault::Address),
    Status::Fault(Fault::TapeExhausted),
    Status::Fault(Fault::TapeMismatch),
];
const COMPARISONS: [Cmp; 6] = [Cmp::Eq, Cmp::Ne, Cmp::Lt, Cmp::Le, Cmp::Gt, Cmp::Ge];

struct Gen {
    r: Rng,
    mode: Mode,
    types: [Ty; 7],
}
impl Gen {
    fn value(&mut self, t: Ty) -> V {
        const I: [i64; 12] = [
            i64::MIN,
            -1,
            0,
            1,
            2,
            -2,
            3,
            7,
            -7,
            i64::MAX,
            i64::MIN + 1,
            1 << 32,
        ];
        const U: [u64; 11] = [
            0,
            1,
            2,
            3,
            5,
            63,
            64,
            1 << 32,
            1 << 63,
            u64::MAX - 1,
            u64::MAX,
        ];
        match t {
            Ty::Bool => V::Bool(self.r.one_in(2)),
            Ty::I64 => V::I64(self.r.pick(&I)),
            _ => V::U64(self.r.pick(&U)),
        }
    }
    fn reg(&mut self, t: Ty) -> u32 {
        loop {
            let i = self.r.below(7) as u32;
            if self.types[i as usize] == t {
                return i;
            }
        }
    }
    fn regs(&mut self, t: Ty) -> (u32, u32, u32) {
        (self.reg(t), self.reg(t), self.reg(t))
    }
    fn number(&mut self) -> Ty {
        self.r.pick(&[Ty::I64, Ty::U64])
    }
    fn any(&mut self) -> Ty {
        if self.mode == Mode::Boolean {
            Ty::Bool
        } else {
            self.r.pick(&[Ty::I64, Ty::U64, Ty::Bool])
        }
    }
    fn instr(&mut self, len: u64) -> Instr {
        use Instr::*;
        let kind = if self.mode == Mode::Boolean {
            self.r.below(11)
        } else {
            self.r.below(27)
        };
        let t = if kind <= 7 || self.mode == Mode::Boolean {
            self.any()
        } else {
            self.number()
        };
        let (dst, lhs, rhs) = self.regs(t);
        let flag = self.reg(Ty::Bool);
        let target = self.r.below(len) as u32;
        match kind {
            0 => Const {
                dst,
                value: self.value(t),
            },
            1 => Mov { dst, src: lhs },
            2 => And { dst, lhs, rhs },
            3 => Or { dst, lhs, rhs },
            4 => Xor { dst, lhs, rhs },
            5 => Not { dst, src: lhs },
            6 => {
                if self.r.one_in(2) {
                    Eq {
                        dst: flag,
                        lhs,
                        rhs,
                    }
                } else {
                    Ne {
                        dst: flag,
                        lhs,
                        rhs,
                    }
                }
            }
            7 => Select {
                dst,
                cond: flag,
                yes: lhs,
                no: rhs,
            },
            8 => Assert { cond: flag },
            9 => Jmp { target },
            10 => Br {
                cond: flag,
                yes: target,
                no: self.r.below(len) as u32,
            },
            11 => Add { dst, lhs, rhs },
            12 => Sub { dst, lhs, rhs },
            13 => Mul { dst, lhs, rhs },
            14 => Div { dst, lhs, rhs },
            15 => Rem { dst, lhs, rhs },
            16 => Neg {
                dst: self.reg(Ty::I64),
                src: self.reg(Ty::I64),
            },
            17 => Shl {
                dst,
                value: lhs,
                count: self.reg(Ty::U64),
            },
            18 => Shr {
                dst,
                value: lhs,
                count: self.reg(Ty::U64),
            },
            19 => Lt {
                dst: flag,
                lhs,
                rhs,
            },
            20 => Le {
                dst: flag,
                lhs,
                rhs,
            },
            21 => Gt {
                dst: flag,
                lhs,
                rhs,
            },
            22 => Ge {
                dst: flag,
                lhs,
                rhs,
            },
            23 => Load {
                dst: self.reg(Ty::I64),
                index: self.reg(Ty::U64),
            },
            24 => Store {
                index: self.reg(Ty::U64),
                src: self.reg(Ty::I64),
            },
            25 => {
                let (channel, t) = self.r.pick(&[(0, Ty::I64), (0, Ty::I64), (1, Ty::Bool)]);
                Read {
                    dst: self.reg(t),
                    channel,
                }
            }
            _ => {
                let (channel, t) = self.r.pick(&[(0, Ty::I64), (0, Ty::I64), (1, Ty::Bool)]);
                Emit {
                    channel,
                    src: self.reg(t),
                }
            }
        }
    }
    fn domains(&mut self, code: &[Instr], fuel: u64, capacity: u32) -> Vec<Domain> {
        if self.mode == Mode::WideArithmetic {
            // Six edits per operand give twelve free inputs; the exact
            // synthesis stops at ten. They always include MIN, -1 and zero.
            let first = match code[0] {
                Instr::Mul { lhs, .. } | Instr::Div { lhs, .. } | Instr::Rem { lhs, .. } => lhs,
                _ => unreachable!("wide programs start with arithmetic"),
            };
            return (first..first + 2)
                .map(|i| {
                    let t = self.types[i as usize];
                    let mut values = match t {
                        Ty::I64 => vec![V::I64(i64::MIN), V::I64(-1), V::I64(0)],
                        _ => vec![V::U64(u64::MAX), V::U64(1), V::U64(0)],
                    };
                    while values.len() < 6 {
                        let v = self.value(t);
                        if !values.contains(&v) {
                            values.push(v);
                        }
                    }
                    self.domain(0, L::Register(i), values)
                })
                .collect();
        }
        let mut out: Vec<Domain> = Vec::new();
        for _ in 0..self.r.below(4) {
            let (target, t) = if self.mode == Mode::Mixed && self.r.one_in(4) {
                (L::Heap(self.r.below(u64::from(capacity)) as u32), Ty::I64)
            } else {
                let i = self.r.below(7) as u32;
                (L::Register(i), self.types[i as usize])
            };
            // Includes steps the run can never reach.
            let step = self.r.below(fuel.min(5) + 1);
            if out.iter().any(|d| d.step == step && d.target == target) {
                continue;
            }
            let mut values = Vec::new();
            for _ in 0..=self.r.below(3) {
                let v = self.value(t);
                if !values.contains(&v) {
                    values.push(v);
                }
            }
            let d = self.domain(step, target, values);
            out.push(d);
        }
        out
    }
    /// Costs repeat often, so ties must be broken by rank.
    fn domain(&mut self, step: u64, target: L, values: Vec<V>) -> Domain {
        let mut choices = vec![Choice::NoChange];
        for value in values {
            let cost = u128::from(self.r.below(4));
            choices.push(Choice::Set { value, cost });
        }
        Domain {
            step,
            target,
            choices,
        }
    }
    /// Goals mostly refer to values an unedited run produced, to stay near the
    /// boundary between feasible and infeasible.
    fn goal(&mut self, probe: &State, fuel: u64, len: u64, capacity: u32) -> Vec<Expr> {
        let mut goal = Vec::new();
        for i in 0..=self.r.below(3) {
            let cmp = self.r.pick(&COMPARISONS);
            goal.push(match self.r.below(10) {
                0 => Expr::Status(self.r.pick(&STOPPED)),
                1 => Expr::Step(cmp, self.r.below(fuel + 1)),
                2 => Expr::Fuel(cmp, self.r.below(fuel + 1)),
                3 => Expr::Pc(cmp, self.r.below(len) as u32),
                4 => Expr::OutputLen(cmp, self.r.below(3)),
                5 => Expr::Output {
                    index: self.r.below(2),
                    item: probe.output.first().cloned(),
                },
                6 => Expr::Cell {
                    location: L::Heap(self.r.below(u64::from(capacity)) as u32),
                    cmp,
                    value: self.value(Ty::I64),
                },
                7 => Expr::Cell {
                    location: L::Cursor,
                    cmp,
                    value: V::U64(self.r.below(3)),
                },
                _ => {
                    let k = self.r.below(7) as usize;
                    let t = self.types[k];
                    Expr::Cell {
                        location: L::Register(k as u32),
                        cmp: if t == Ty::Bool {
                            self.r.pick(&COMPARISONS[..2])
                        } else {
                            cmp
                        },
                        value: if self.r.one_in(2) {
                            probe.registers[k].clone()
                        } else {
                            self.value(t)
                        },
                    }
                }
            });
            if self.r.one_in(4) {
                goal.push(Expr::Not);
            }
            if i > 0 {
                goal.push(if self.r.one_in(3) {
                    Expr::Or
                } else {
                    Expr::And
                });
            }
        }
        goal
    }
}
fn compare(c: Cmp, a: &V, b: &V) -> bool {
    let o = match (a, b) {
        (V::I64(x), V::I64(y)) => x.cmp(y),
        (V::U64(x), V::U64(y)) => x.cmp(y),
        (V::Bool(x), V::Bool(y)) => x.cmp(y),
        _ => panic!("ill-typed comparison"),
    };
    match c {
        Cmp::Eq => o == Ordering::Equal,
        Cmp::Ne => o != Ordering::Equal,
        Cmp::Lt => o == Ordering::Less,
        Cmp::Le => o != Ordering::Greater,
        Cmp::Gt => o == Ordering::Greater,
        Cmp::Ge => o != Ordering::Less,
    }
}
fn reaches(f: &Manifest, s: &State, heap_default: &V) -> bool {
    let num = |c: Cmp, a: u64, b: u64| compare(c, &V::U64(a), &V::U64(b));
    let mut stack: Vec<bool> = Vec::new();
    for e in &f.goal {
        let v = match e {
            Expr::Bool(v) => *v,
            Expr::Status(x) => s.status == *x,
            Expr::Step(c, v) => num(*c, s.step, *v),
            Expr::Fuel(c, v) => num(*c, s.fuel, *v),
            Expr::Pc(c, v) => num(*c, u64::from(s.pc), u64::from(*v)),
            Expr::OutputLen(c, v) => num(*c, s.output.len() as u64, *v),
            Expr::Output { index, item } => s.output.get(*index as usize) == item.as_ref(),
            Expr::Cell {
                location,
                cmp,
                value,
            } => {
                let actual = match location {
                    L::Register(i) => s.registers[*i as usize].clone(),
                    L::Heap(i) => s.heap.get(i).unwrap_or(heap_default).clone(),
                    L::Cursor => V::U64(s.cursor),
                };
                compare(*cmp, &actual, value)
            }
            Expr::Not => !stack.pop().unwrap(),
            Expr::And | Expr::Or => {
                let (b, a) = (stack.pop().unwrap(), stack.pop().unwrap());
                if matches!(e, Expr::And) {
                    a && b
                } else {
                    a || b
                }
            }
        };
        stack.push(v);
    }
    f.allowed.contains(&s.status) && stack == [true]
}
/// Every feasible assignment, cheapest (cost, rank) first.
fn enumerate(m: &Machine, root: &State, f: &Manifest) -> Vec<Witness> {
    let radix: Vec<usize> = f.domains.iter().map(|d| d.choices.len()).collect();
    let mut found = Vec::new();
    for rank in 0..radix.iter().product::<usize>() {
        let mut rest = rank;
        let mut choices = vec![0u32; radix.len()];
        for (c, n) in choices.iter_mut().zip(&radix).rev() {
            *c = (rest % n) as u32;
            rest /= n;
        }
        let mut cost = 0;
        let mut schedule: BTreeMap<u64, Vec<(L, V)>> = BTreeMap::new();
        for (d, &c) in f.domains.iter().zip(&choices) {
            if let Choice::Set { value, cost: x } = &d.choices[c as usize] {
                cost += x;
                let edits = schedule.entry(d.step).or_default();
                edits.push((d.target, value.clone()));
            }
        }
        for edits in schedule.values_mut() {
            edits.sort_by_key(|e| e.0);
        }
        let mut s = root.clone();
        let mut applied = 0;
        while s.status == Status::Running {
            if let Some(edits) = schedule.get(&s.step) {
                s = m.intervene(&s, edits).unwrap();
                applied += 1;
            }
            s = m.step(&s).unwrap().0;
        }
        if applied == schedule.len() && reaches(f, &s, &m.program().program().heap.default) {
            found.push(Witness {
                choices,
                key: Key {
                    cost,
                    rank: rank as u128,
                },
                edits: schedule
                    .into_iter()
                    .map(|(step, assignments)| Edit { step, assignments })
                    .collect(),
                outcome_digest: s.digest(),
            });
        }
    }
    found.sort_by_key(|w| w.key);
    found
}
/// Statements decided, by kind, and proof attempts that hit a resource limit.
#[derive(Debug, Default)]
struct Tally {
    infeasible: u64,
    feasible: u64,
    optimal: u64,
    suboptimal: u64,
    limited: u64,
}
fn run_case(mode: Mode, case: u64, tally: &mut Tally) {
    let mut g = Gen {
        r: Rng::new(mode, case),
        mode,
        types: if mode == Mode::Boolean {
            [Ty::Bool; 7]
        } else {
            MIXED
        },
    };
    let wide = mode == Mode::WideArithmetic;
    let len = if wide { 2 } else { 3 + g.r.below(6) };
    let mut code: Vec<Instr> = (1..len).map(|_| g.instr(len)).collect();
    if wide {
        let (t, lhs) = g.r.pick(&[(Ty::I64, 0), (Ty::U64, 3)]);
        let (dst, rhs) = (g.reg(t), lhs + 1);
        code[0] = match g.r.below(5) {
            0 | 1 => Instr::Div { dst, lhs, rhs },
            2 | 3 => Instr::Rem { dst, lhs, rhs },
            _ => Instr::Mul { dst, lhs, rhs },
        };
    }
    code.push(Instr::Halt {});
    let capacity = 1 + g.r.below(4) as u32;
    let program = VerifiedProgram::verify(Program {
        format: VERSION.into(),
        registers: g.types.to_vec(),
        heap: Heap {
            ty: Ty::I64,
            capacity,
            default: g.value(Ty::I64),
        },
        channels: [("a", Ty::I64), ("b", Ty::Bool)]
            .map(|(name, ty)| Channel {
                name: name.into(),
                ty,
            })
            .to_vec(),
        instructions: code,
    })
    .expect("generator emits well-typed programs");
    let tape: Vec<Item> = (0..g.r.below(4))
        .map(|_| {
            let (channel, t) = g.r.pick(&[(0, Ty::I64), (0, Ty::I64), (1, Ty::Bool)]);
            Item {
                channel,
                value: g.value(t),
            }
        })
        .collect();
    let m = Machine::new(program.clone(), tape.clone()).unwrap();
    let registers = g.types.map(|t| g.value(t)).to_vec();
    let mut heap = BTreeMap::new();
    for i in 0..capacity {
        if g.r.one_in(2) {
            heap.insert(i, g.value(Ty::I64));
        }
    }
    let fuel = 1 + g.r.below(9);
    let root = m.initial(Some(registers), heap, fuel).unwrap();
    let domains = g.domains(&program.program().instructions, fuel, capacity);
    let mut allowed = STOPPED.to_vec();
    if !wide {
        allowed.retain(|_| !g.r.one_in(3));
        if allowed.is_empty() {
            allowed.push(Status::Halted);
        }
    }
    let probe = m.run(root.clone()).unwrap().states.pop().unwrap();
    let goal = if wide && g.r.one_in(2) {
        vec![Expr::Status(g.r.pick(&STOPPED[3..5]))]
    } else {
        g.goal(&probe, fuel, len, capacity)
    };
    let manifest = Manifest {
        prefix: vec![],
        domains,
        allowed,
        goal,
    };
    let feasible = enumerate(&m, &root, &manifest);
    let binding = Binding {
        program: program.canonical_bytes(),
        tape: encode_tape(&tape),
        initial: root.canonical_bytes(),
        anchor: root.canonical_bytes(),
        manifest,
    };
    let decided = |witness: Option<Witness>, truth: bool, kind: &mut u64, limited: &mut u64| {
        // `prove` checks its own output with `verify` before returning it.
        match prove(&binding, witness, Limits::default()) {
            Ok(proof) => {
                assert_eq!(
                    proof.is_some(),
                    truth,
                    "{mode:?} case {case}: certified={}, truth={truth}\n{binding:?}",
                    proof.is_some()
                );
                *kind += 1;
            }
            Err(VerifyError::Limit) => *limited += 1,
            Err(e) => panic!("{mode:?} case {case}: {e:?}\n{binding:?}"),
        }
    };
    let t = tally;
    let Some(best) = feasible.first() else {
        decided(None, true, &mut t.infeasible, &mut t.limited);
        return;
    };
    decided(None, false, &mut t.feasible, &mut t.limited);
    decided(Some(best.clone()), true, &mut t.optimal, &mut t.limited);
    // The runner-up is the hardest witness to tell apart from the best.
    if let Some(second) = feasible.get(1) {
        let second = Some(second.clone());
        decided(second, false, &mut t.suboptimal, &mut t.limited);
    }
}
fn run(mode: Mode, cases: u64) {
    let mut t = Tally::default();
    for case in 0..cases {
        run_case(mode, case, &mut t);
    }
    println!("SYMBOLIC_FUZZ mode={mode:?} cases={cases} {t:?} mismatches=0");
    // Guard against a generator that stops exercising one of the claims.
    for decided in [t.infeasible, t.feasible, t.optimal, t.suboptimal] {
        assert!(decided * 20 > cases, "{t:?}");
    }
}
#[test]
fn mixed_programs_match_enumeration() {
    run(Mode::Mixed, 4000);
}
#[test]
fn boolean_programs_match_enumeration() {
    run(Mode::Boolean, 2000);
}
#[test]
fn wide_arithmetic_matches_enumeration() {
    run(Mode::WideArithmetic, 30);
}
#[test]
#[ignore = "long release-mode run; set JANUS_FUZZ_CASES"]
fn extended() {
    let cases: u64 =
        std::env::var("JANUS_FUZZ_CASES").map_or(500_000, |v| v.parse().expect("JANUS_FUZZ_CASES"));
    run(Mode::Mixed, cases);
    run(Mode::Boolean, cases / 2);
    run(Mode::WideArithmetic, cases / 500);
}

use janus_ir::{assembly, Channel, Heap, Instr, Program, Ty, Value, VerifiedProgram, VERSION};
use janus_ref::{Error, Item, Location, Machine, Status, MAX_OUTPUT};
use janus_vm::Vm;
use std::collections::BTreeMap;
use Instr::*;
use Value as V;
fn pair(src: &str, tape: Vec<Item>) -> (Machine, Vm) {
    let p = assembly::compile(src).unwrap();
    (
        Machine::new(p.clone(), tape.clone()).unwrap(),
        Vm::new(p, tape).unwrap(),
    )
}
fn check_run(reference: &Machine, vm: &Vm, s: janus_ref::State, cap: usize) -> usize {
    let t = reference.run(s.clone()).unwrap();
    let mut root = vm.import(&s).unwrap();
    let mut at = 0;
    assert_eq!(root.snapshot(), t.states[0]);
    while root.status() == Status::Running {
        let (end, seg) = vm.record(&root, cap).unwrap();
        let expanded = vm.expand(&root, &seg, cap).unwrap();
        assert_eq!(
            vm.apply_final(&root, &seg, cap).unwrap().snapshot(),
            end.snapshot()
        );
        for (next, event) in expanded {
            let (direct, actual) = vm.step(&root).unwrap();
            assert_eq!(actual, t.events[at]);
            assert_eq!(event, actual);
            at += 1;
            assert_eq!(next.snapshot(), t.states[at]);
            assert_eq!(direct.snapshot(), next.snapshot());
            root = next;
        }
        assert_eq!(root.snapshot(), end.snapshot());
    }
    assert_eq!(at, t.events.len());
    at
}
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 ^ (self.0 >> 27)
    }
    fn index(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}
fn program(op: Instr) -> VerifiedProgram {
    VerifiedProgram::verify(Program {
        format: VERSION.into(),
        registers: vec![
            Ty::I64,
            Ty::I64,
            Ty::I64,
            Ty::U64,
            Ty::U64,
            Ty::U64,
            Ty::Bool,
            Ty::Bool,
            Ty::Bool,
        ],
        heap: Heap {
            ty: Ty::I64,
            capacity: 8,
            default: V::I64(0),
        },
        channels: vec![Channel {
            name: "x".into(),
            ty: Ty::I64,
        }],
        instructions: vec![op, Halt {}, Halt {}],
    })
    .unwrap()
}
#[test]
fn all_opcodes_seeded_differential() {
    let mut ops = vec![
        Nop {},
        Const {
            dst: 0,
            value: V::I64(7),
        },
        Mov { dst: 0, src: 1 },
        Neg { dst: 0, src: 1 },
        Not { dst: 0, src: 1 },
        Not { dst: 3, src: 4 },
        Not { dst: 6, src: 7 },
        Select {
            dst: 0,
            cond: 6,
            yes: 0,
            no: 1,
        },
        Load { dst: 0, index: 3 },
        Store { index: 3, src: 0 },
        Read { dst: 0, channel: 0 },
        Emit { channel: 0, src: 1 },
        Jmp { target: 2 },
        Br {
            cond: 6,
            yes: 1,
            no: 2,
        },
        Assert { cond: 6 },
        Halt {},
    ];
    for (d, a, b) in [(0, 0, 1), (3, 3, 4)] {
        ops.extend([
            Add {
                dst: d,
                lhs: a,
                rhs: b,
            },
            Sub {
                dst: d,
                lhs: a,
                rhs: b,
            },
            Mul {
                dst: d,
                lhs: a,
                rhs: b,
            },
            Div {
                dst: d,
                lhs: a,
                rhs: b,
            },
            Rem {
                dst: d,
                lhs: a,
                rhs: b,
            },
            And {
                dst: d,
                lhs: a,
                rhs: b,
            },
            Or {
                dst: d,
                lhs: a,
                rhs: b,
            },
            Xor {
                dst: d,
                lhs: a,
                rhs: b,
            },
            Shl {
                dst: d,
                value: a,
                count: 4,
            },
            Shr {
                dst: d,
                value: a,
                count: 4,
            },
            Eq {
                dst: 6,
                lhs: a,
                rhs: b,
            },
            Ne {
                dst: 6,
                lhs: a,
                rhs: b,
            },
            Lt {
                dst: 6,
                lhs: a,
                rhs: b,
            },
            Le {
                dst: 6,
                lhs: a,
                rhs: b,
            },
            Gt {
                dst: 6,
                lhs: a,
                rhs: b,
            },
            Ge {
                dst: 6,
                lhs: a,
                rhs: b,
            },
        ]);
    }
    ops.extend([
        And {
            dst: 6,
            lhs: 6,
            rhs: 7,
        },
        Or {
            dst: 6,
            lhs: 6,
            rhs: 7,
        },
        Xor {
            dst: 6,
            lhs: 6,
            rhs: 7,
        },
        Eq {
            dst: 6,
            lhs: 6,
            rhs: 7,
        },
        Ne {
            dst: 6,
            lhs: 6,
            rhs: 7,
        },
    ]);
    let mut rng = Rng(0x5eed1234);
    let ints = [i64::MIN, i64::MAX, -100, -1, 0, 1, 7, 100];
    let uints = [0, 1, 3, 7, 8, 63, 64, u64::MAX, 1 << 63];
    let mut runs = 0;
    for op in ops {
        let p = program(op);
        for k in 0..192 {
            let tape = match k % 3 {
                0 => vec![],
                1 => vec![Item {
                    channel: 0,
                    value: V::I64(-8),
                }],
                _ => vec![Item {
                    channel: 1,
                    value: V::Bool(true),
                }],
            };
            let reference = Machine::new(p.clone(), tape.clone()).unwrap();
            let vm = Vm::new(p.clone(), tape).unwrap();
            let a = if k % 2 == 0 {
                ints[rng.index(ints.len())]
            } else {
                rng.next() as i64
            };
            let b = ints[rng.index(ints.len())];
            let u = uints[rng.index(uints.len())];
            let v = if k % 2 == 0 {
                uints[rng.index(uints.len())]
            } else {
                rng.next()
            };
            let regs = vec![
                V::I64(a),
                V::I64(b),
                V::I64(13),
                V::U64(u),
                V::U64(v),
                V::U64(9),
                V::Bool(k % 2 == 0),
                V::Bool(k % 4 < 2),
                V::Bool(false),
            ];
            let fuel = (k % 3) as u64;
            let s = reference
                .initial(Some(regs), BTreeMap::from([(3, V::I64(9))]), fuel)
                .unwrap();
            check_run(&reference, &vm, s, 1 + k % 3);
            runs += 1;
        }
    }
    println!("E5 opcode differential runs={runs}");
    assert_eq!(runs, 53 * 192);
}
#[test]
fn mixed_loop_and_interventions() {
    let src=".reg a i64\n.reg b i64\n.reg addr u64\n.reg ok bool\n.heap i64 8 0\n.channel x i64\nread a, x\nconst b, 2\nconst addr, 3\nloop:\nstore addr, a\nsub a, a, b\nemit x, a\nlt ok, a, b\nbr ok, end, loop\nend:\nload b, addr\nhalt";
    let (reference, vm) = pair(
        src,
        vec![Item {
            channel: 0,
            value: V::I64(10),
        }],
    );
    let base = reference
        .run(reference.initial(None, BTreeMap::new(), 50).unwrap())
        .unwrap();
    let mut rng = Rng(9);
    for k in 0..512 {
        let i = rng.index(base.states.len() - 1);
        let mut s = base.states[i].clone();
        let v = V::I64((rng.next() % 21) as i64 - 10);
        let root = vm.import(&s).unwrap();
        let root = vm
            .intervene(&root, &[(Location::Register(1), v.clone())])
            .unwrap();
        s.registers[1] = v;
        assert_eq!(root.snapshot(), s);
        check_run(&reference, &vm, s, 1 + k % 16);
    }
}
#[test]
fn footprint_write_only_and_address() {
    let (r, v) = pair(".reg a i64\n.heap i64 0 0\nconst a, 7\nhalt", vec![]);
    let s = r
        .initial(Some(vec![V::I64(7)]), BTreeMap::new(), 2)
        .unwrap();
    let a = v.import(&s).unwrap();
    let (_, seg) = v.record(&a, 2).unwrap();
    assert!(seg.footprint().is_empty());
    assert_eq!(seg.writes().get(&Location::Register(0)), Some(&V::I64(7)));
    let b = v
        .intervene(&a, &[(Location::Register(0), V::I64(99))])
        .unwrap();
    let expanded = v.expand(&b, &seg, 2).unwrap();
    assert_eq!(
        expanded.last().unwrap().0.snapshot().registers[0],
        V::I64(7)
    );
    assert_eq!(b.snapshot().registers[0], V::I64(99));
    assert!(!v.matches(&b, &seg, 1).unwrap());
    let (_, v) = pair(
        ".reg addr u64\n.reg a i64\n.heap i64 8 0\nload a, addr\nhalt",
        vec![],
    );
    let a = v
        .initial(
            Some(vec![V::U64(3), V::I64(0)]),
            BTreeMap::from([(3, V::I64(9)), (4, V::I64(17))]),
            2,
        )
        .unwrap();
    let (_, seg) = v.record(&a, 2).unwrap();
    let b = v
        .intervene(&a, &[(Location::Register(0), V::U64(4))])
        .unwrap();
    assert!(!v.matches(&b, &seg, 2).unwrap());
    assert_eq!(v.step(&b).unwrap().0.snapshot().registers[1], V::I64(17));
    let b = v
        .intervene(&a, &[(Location::Register(1), V::I64(55))])
        .unwrap();
    assert!(v.matches(&b, &seg, 2).unwrap());
}
#[test]
fn relative_fuel_and_output() {
    let (r, v) = pair(
        ".reg a i64\n.heap i64 0 0\n.channel x i64\nread a, x\nemit x, a\nhalt",
        vec![Item {
            channel: 0,
            value: V::I64(8),
        }],
    );
    let a = v.initial(None, BTreeMap::new(), 2).unwrap();
    let (end, seg) = v.record(&a, 2).unwrap();
    assert_eq!(end.status(), Status::FuelExhausted);
    let mut s = r.initial(None, BTreeMap::new(), 3).unwrap();
    s.output.push(Item {
        channel: 0,
        value: V::I64(17),
    });
    let b = v.import(&s).unwrap();
    let exp = v.expand(&b, &seg, 2).unwrap();
    let e = &exp.last().unwrap().0;
    assert_eq!(e.status(), Status::Running);
    assert_eq!(e.snapshot(), r.run(s.clone()).unwrap().states[2]);
    assert_eq!(e.output_len(), 2);
    s.cursor = 1;
    let b = v.import(&s).unwrap();
    assert!(!v.matches(&b, &seg, 2).unwrap());
    let (_, other) = pair(
        ".reg a i64\n.heap i64 0 0\n.channel x i64\nread a, x\nemit x, a\nhalt",
        vec![Item {
            channel: 0,
            value: V::I64(8),
        }],
    );
    let q = other.initial(None, BTreeMap::new(), 3).unwrap();
    assert!(!other.matches(&q, &seg, 2).unwrap());
}
#[test]
fn host_output_limit_and_atomic_faults() {
    let (r, v) = pair(
        ".reg a i64\n.heap i64 0 0\n.channel x i64\nemit x, a\nhalt",
        vec![],
    );
    let a = v.initial(None, BTreeMap::new(), 2).unwrap();
    let (_, seg) = v.record(&a, 2).unwrap();
    let mut s = r.initial(None, BTreeMap::new(), 2).unwrap();
    s.output = vec![
        Item {
            channel: 0,
            value: V::I64(0)
        };
        MAX_OUTPUT
    ];
    let b = v.import(&s).unwrap();
    assert!(!v.matches(&b, &seg, 2).unwrap());
    assert!(matches!(v.step(&b), Err(Error::Limit)));
    assert_eq!(b.snapshot(), s);
    let (r, v) = pair(
        ".reg a i64\n.reg b i64\n.heap i64 0 0\ndiv a, a, b\nhalt",
        vec![],
    );
    let s = r
        .initial(Some(vec![V::I64(i64::MIN), V::I64(-1)]), BTreeMap::new(), 1)
        .unwrap();
    check_run(&r, &v, s, 1);
}

#[test]
fn writes_before_reads_and_divergent_entries() {
    let (r,v)=pair(".reg a i64\n.reg b i64\n.reg addr u64\n.heap i64 8 0\nconst a, 7\nstore addr, a\nload b, addr\nadd a, a, b\nhalt",vec![]);
    let s = r
        .initial(
            Some(vec![V::I64(9), V::I64(8), V::U64(3)]),
            BTreeMap::from([(3, V::I64(100))]),
            10,
        )
        .unwrap();
    let a = v.import(&s).unwrap();
    let (_, seg) = v.record(&a, 4).unwrap();
    assert_eq!(
        seg.footprint(),
        &BTreeMap::from([(Location::Register(2), V::U64(3))])
    );
    let b = v
        .intervene(
            &a,
            &[
                (Location::Register(0), V::I64(-8)),
                (Location::Register(1), V::I64(77)),
                (Location::Heap(3), V::I64(9)),
                (Location::Heap(4), V::I64(12)),
            ],
        )
        .unwrap();
    assert!(v.matches(&b, &seg, 4).unwrap());
    let t = r.run(b.snapshot()).unwrap();
    let expanded = v.expand(&b, &seg, 4).unwrap();
    for (i, (root, event)) in expanded.iter().enumerate() {
        assert_eq!(root.snapshot(), t.states[i + 1]);
        assert_eq!(*event, t.events[i]);
    }
    assert_eq!(
        expanded.last().unwrap().0.snapshot().heap.get(&4),
        Some(&V::I64(12))
    );
}
#[test]
fn fuel_guard_n_minus_one_n_and_n_plus_one() {
    let (r, v) = pair(
        ".reg a i64\n.heap i64 0 0\nconst a, 1\nadd a, a, a\nhalt",
        vec![],
    );
    let a = v.initial(None, BTreeMap::new(), 3).unwrap();
    let (_, seg) = v.record(&a, 2).unwrap();
    for f in [1, 2, 3] {
        let b = v.initial(None, BTreeMap::new(), f).unwrap();
        assert_eq!(v.matches(&b, &seg, 2).unwrap(), f >= 2);
        if f >= 2 {
            let e = v.expand(&b, &seg, 2).unwrap();
            assert_eq!(
                e.last().unwrap().0.snapshot(),
                r.run(b.snapshot()).unwrap().states[2]
            );
        }
    }
    let (_, seg) = v.record(&a, 3).unwrap();
    assert_eq!(seg.templates().last().unwrap().intrinsic(), Status::Halted);
    let b = v.initial(None, BTreeMap::new(), 3).unwrap();
    assert_eq!(
        v.expand(&b, &seg, 3).unwrap().last().unwrap().0.status(),
        Status::Halted
    );
}

#[test]
fn generated_well_typed_mixed_programs() {
    generated_suite(1024, false);
}

#[test]
#[ignore = "full scientific qualification: 100000 seeded roots and all four policies"]
fn full_seeded_differential() {
    generated_suite(25_000, true);
}

fn generated_suite(program_count: usize, all_policies: bool) {
    let mut rng = Rng(0xd1ffec7);
    let mut instructions_checked = 0usize;
    for program_index in 0..program_count {
        let mut code = Vec::new();
        for _ in 0..12 {
            let d = rng.index(3) as u32;
            let x = rng.index(3) as u32;
            let y = rng.index(3) as u32;
            let u = 3 + rng.index(3) as u32;
            let c = 6 + rng.index(3) as u32;
            let yes = rng.index(13) as u32;
            let no = rng.index(13) as u32;
            code.push(match rng.index(19) {
                0 => Const {
                    dst: d,
                    value: V::I64((rng.next() % 21) as i64 - 10),
                },
                1 => Add {
                    dst: d,
                    lhs: x,
                    rhs: y,
                },
                2 => Sub {
                    dst: d,
                    lhs: x,
                    rhs: y,
                },
                3 => Mul {
                    dst: d,
                    lhs: x,
                    rhs: y,
                },
                4 => Div {
                    dst: d,
                    lhs: x,
                    rhs: y,
                },
                5 => Rem {
                    dst: d,
                    lhs: x,
                    rhs: y,
                },
                6 => Lt {
                    dst: c,
                    lhs: x,
                    rhs: y,
                },
                7 => Select {
                    dst: d,
                    cond: c,
                    yes: x,
                    no: y,
                },
                8 => Const {
                    dst: u,
                    value: V::U64(rng.next() % 11),
                },
                9 => Load { dst: d, index: u },
                10 => Store { index: u, src: x },
                11 => Read { dst: d, channel: 0 },
                12 => Emit { channel: 0, src: x },
                13 => Br { cond: c, yes, no },
                14 => Jmp { target: yes },
                15 => Assert { cond: c },
                16 => Shl {
                    dst: d,
                    value: x,
                    count: u,
                },
                17 => Xor {
                    dst: d,
                    lhs: x,
                    rhs: y,
                },
                _ => Nop {},
            });
        }
        code.push(Halt {});
        let p = VerifiedProgram::verify(Program {
            format: VERSION.into(),
            registers: vec![
                Ty::I64,
                Ty::I64,
                Ty::I64,
                Ty::U64,
                Ty::U64,
                Ty::U64,
                Ty::Bool,
                Ty::Bool,
                Ty::Bool,
            ],
            heap: Heap {
                ty: Ty::I64,
                capacity: 8,
                default: V::I64(0),
            },
            channels: vec![Channel {
                name: "x".into(),
                ty: Ty::I64,
            }],
            instructions: code,
        })
        .unwrap();
        let tape = (0..rng.index(5))
            .map(|_| Item {
                channel: 0,
                value: V::I64((rng.next() % 41) as i64 - 20),
            })
            .collect::<Vec<_>>();
        let reference = Machine::new(p.clone(), tape.clone()).unwrap();
        let vm = Vm::new(p.clone(), tape.clone()).unwrap();
        let mut engines = Vec::new();
        if all_policies {
            for policy in [
                janus_vm::reuse::Policy::Off,
                janus_vm::reuse::Policy::Exact,
                janus_vm::reuse::Policy::Footprint,
                janus_vm::reuse::Policy::Adaptive,
                janus_vm::reuse::Policy::AdaptiveStable,
            ] {
                engines.push(
                    janus_vm::reuse::Engine::new(
                        Vm::new(p.clone(), tape.clone()).unwrap(),
                        janus_vm::reuse::Config {
                            policy,
                            segment_cap: 16,
                            ..Default::default()
                        },
                    )
                    .unwrap(),
                );
            }
        }
        for root_index in 0..4 {
            let regs = vec![
                V::I64(rng.next() as i64),
                V::I64((rng.next() % 17) as i64 - 8),
                V::I64(0),
                V::U64(rng.next() % 10),
                V::U64(rng.next() % 65),
                V::U64(0),
                V::Bool(rng.next().is_multiple_of(2)),
                V::Bool(rng.next().is_multiple_of(2)),
                V::Bool(false),
            ];
            let fuel = 1 + rng.next() % 32;
            let cap = 1 + rng.index(16);
            let s = reference
                .initial(
                    Some(regs),
                    BTreeMap::from([(1, V::I64(6)), (3, V::I64(-8))]),
                    fuel,
                )
                .unwrap();
            if all_policies {
                let t = reference.run(s.clone()).unwrap();
                for e in &mut engines {
                    let mut r = e.vm().import(&s).unwrap();
                    let mut at = 0;
                    while r.status() == Status::Running {
                        let span = e.advance(&r, cap).unwrap();
                        for (next, event) in span.expand(e.vm()).unwrap() {
                            assert_eq!(event,t.events[at], "seed=0xd1ffec7 program={program_index} root={root_index} event={at}");
                            at += 1;
                            assert_eq!(next.snapshot(),t.states[at], "seed=0xd1ffec7 program={program_index} root={root_index} boundary={at}");
                        }
                        r = span.end().clone();
                        assert_eq!(r.snapshot(), t.states[at]);
                    }
                    assert_eq!(at, t.events.len());
                }
            }
            instructions_checked += check_run(&reference, &vm, s, cap);
        }
    }
    println!("L2 generated_programs={program_count} runs={} logical_boundaries={instructions_checked} all_policies={all_policies}",program_count*4);
    assert!(instructions_checked >= program_count * 4);
}

#[test]
fn exhaustive_small_boolean_machines() {
    let instructions = [
        Nop {},
        Not { dst: 0, src: 0 },
        Not { dst: 1, src: 0 },
        And {
            dst: 0,
            lhs: 0,
            rhs: 1,
        },
        Or {
            dst: 1,
            lhs: 0,
            rhs: 1,
        },
        Xor {
            dst: 0,
            lhs: 0,
            rhs: 1,
        },
        Br {
            cond: 0,
            yes: 0,
            no: 2,
        },
        Assert { cond: 1 },
        Halt {},
    ];
    let mut cases = 0;
    for a in &instructions {
        for b in &instructions {
            let p = VerifiedProgram::verify(Program {
                format: VERSION.into(),
                registers: vec![Ty::Bool; 2],
                heap: Heap {
                    ty: Ty::Bool,
                    capacity: 0,
                    default: V::Bool(false),
                },
                channels: vec![],
                instructions: vec![a.clone(), b.clone(), Halt {}],
            })
            .unwrap();
            let m = Machine::new(p.clone(), vec![]).unwrap();
            let v = Vm::new(p, vec![]).unwrap();
            for x in [false, true] {
                for y in [false, true] {
                    for fuel in 0..=4 {
                        let root = m
                            .initial(Some(vec![V::Bool(x), V::Bool(y)]), BTreeMap::new(), fuel)
                            .unwrap();
                        check_run(&m, &v, root, 2);
                        cases += 1;
                    }
                }
            }
        }
    }
    assert_eq!(cases, 1620);
    println!("L2 bounded_boolean_programs=81 roots={cases} fuel=0..4");
}

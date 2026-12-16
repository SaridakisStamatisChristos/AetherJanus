use janus_ir::{Channel, Heap, Instr, Program, Ty, Value, VerifiedProgram, VERSION};
use janus_ref::{Fault, Item, Location, Machine, Status};
use std::collections::BTreeMap;
use Instr::*;
use Ty::*;
fn machine(registers: Vec<Ty>, instructions: Vec<Instr>, tape: Vec<Item>) -> Machine {
    Machine::new(
        VerifiedProgram::verify(Program {
            format: VERSION.into(),
            registers,
            heap: Heap {
                ty: I64,
                capacity: 8,
                default: Value::I64(0),
            },
            channels: vec![Channel {
                name: "x".into(),
                ty: I64,
            }],
            instructions,
        })
        .unwrap(),
        tape,
    )
    .unwrap()
}
fn binary(op: Instr, a: Value, b: Value) -> (Value, Status) {
    let m = machine(vec![a.ty(), a.ty(), a.ty()], vec![op, Halt {}], vec![]);
    let s = m
        .initial(Some(vec![a.clone(), b, a.ty().zero()]), BTreeMap::new(), 2)
        .unwrap();
    let (n, _) = m.step(&s).unwrap();
    (n.registers[2].clone(), n.status)
}
#[test]
fn signed_arithmetic_oracle() {
    let ops = [
        Add {
            dst: 2,
            lhs: 0,
            rhs: 1,
        },
        Sub {
            dst: 2,
            lhs: 0,
            rhs: 1,
        },
        Mul {
            dst: 2,
            lhs: 0,
            rhs: 1,
        },
        Div {
            dst: 2,
            lhs: 0,
            rhs: 1,
        },
        Rem {
            dst: 2,
            lhs: 0,
            rhs: 1,
        },
    ];
    let vals = [i64::MIN, -100, -7, -1, 0, 1, 3, 100, i64::MAX];
    for a in vals {
        for b in vals {
            for (k, op) in ops.iter().enumerate() {
                let (actual, status) = binary(op.clone(), Value::I64(a), Value::I64(b));
                let expected = if k >= 3 && b == 0 {
                    Err(Fault::DivideByZero)
                } else if k >= 3 && a == i64::MIN && b == -1 {
                    Err(Fault::Overflow)
                } else {
                    let (a, b) = (i128::from(a), i128::from(b));
                    let x = match k {
                        0 => a + b,
                        1 => a - b,
                        2 => a * b,
                        3 => a / b,
                        _ => a % b,
                    };
                    i64::try_from(x).map_err(|_| Fault::Overflow)
                };
                match expected {
                    Ok(x) => assert_eq!((actual, status), (Value::I64(x), Status::Running)),
                    Err(f) => assert_eq!((actual, status), (Value::I64(0), Status::Fault(f))),
                }
            }
        }
    }
}
#[test]
fn unsigned_arithmetic_oracle() {
    let ops = [
        Add {
            dst: 2,
            lhs: 0,
            rhs: 1,
        },
        Sub {
            dst: 2,
            lhs: 0,
            rhs: 1,
        },
        Mul {
            dst: 2,
            lhs: 0,
            rhs: 1,
        },
        Div {
            dst: 2,
            lhs: 0,
            rhs: 1,
        },
        Rem {
            dst: 2,
            lhs: 0,
            rhs: 1,
        },
    ];
    let vals = [0_u64, 1, 2, 63, 64, 1 << 63, u64::MAX];
    for a in vals {
        for b in vals {
            for (k, op) in ops.iter().enumerate() {
                let (actual, status) = binary(op.clone(), Value::U64(a), Value::U64(b));
                let expected = if k >= 3 && b == 0 {
                    Err(Fault::DivideByZero)
                } else if k == 1 && a < b {
                    Err(Fault::Overflow)
                } else {
                    let (a, b) = (u128::from(a), u128::from(b));
                    let x = match k {
                        0 => a + b,
                        1 => a - b,
                        2 => a * b,
                        3 => a / b,
                        _ => a % b,
                    };
                    u64::try_from(x).map_err(|_| Fault::Overflow)
                };
                match expected {
                    Ok(x) => assert_eq!((actual, status), (Value::U64(x), Status::Running)),
                    Err(f) => assert_eq!((actual, status), (Value::U64(0), Status::Fault(f))),
                }
            }
        }
    }
}
#[test]
fn assertion_and_fuel() {
    let m = machine(
        vec![I64, I64, Bool],
        vec![
            Const {
                dst: 0,
                value: Value::I64(10),
            },
            Const {
                dst: 1,
                value: Value::I64(2),
            },
            Lt {
                dst: 2,
                lhs: 0,
                rhs: 1,
            },
            Assert { cond: 2 },
            Halt {},
        ],
        vec![],
    );
    let s = m.initial(None, BTreeMap::new(), 10).unwrap();
    let t = m.run(s).unwrap();
    let end = t.states.last().unwrap();
    assert_eq!(
        (end.status, end.step, end.pc, end.fuel),
        (Status::AssertFailed, 4, 3, 6)
    );
    let mut branch = t.states[2].clone();
    branch.registers[1] = Value::I64(11);
    let alternative = m.run(branch).unwrap();
    assert_eq!(
        (
            alternative.states.last().unwrap().status,
            alternative.states.last().unwrap().step
        ),
        (Status::Halted, 5)
    );
    assert_eq!(t.states[2].registers[1], Value::I64(2));
    let zero = m.initial(None, BTreeMap::new(), 0).unwrap();
    assert_eq!(m.run(zero).unwrap().events.len(), 0);
    let t = m.run(m.initial(None, BTreeMap::new(), 1).unwrap()).unwrap();
    assert_eq!(
        (
            t.states[1].status,
            t.states[1].pc,
            t.states[1].registers[0].clone()
        ),
        (Status::FuelExhausted, 1, Value::I64(10))
    );
}
#[test]
fn write_only_and_dynamic_address() {
    let m = machine(
        vec![U64, I64, I64],
        vec![
            Const {
                dst: 1,
                value: Value::I64(7),
            },
            Store { index: 0, src: 1 },
            Load { dst: 2, index: 0 },
            Halt {},
        ],
        vec![],
    );
    let t = m
        .run(
            m.initial(
                Some(vec![Value::U64(3), Value::I64(7), Value::I64(0)]),
                BTreeMap::new(),
                4,
            )
            .unwrap(),
        )
        .unwrap();
    assert_eq!(t.events[0].reads, vec![]);
    assert_eq!(
        t.events[0].writes,
        vec![(Location::Register(1), Value::I64(7))]
    );
    assert_eq!(
        t.events[2].reads,
        vec![
            (Location::Register(0), Value::U64(3)),
            (Location::Heap(3), Value::I64(7))
        ]
    );
    assert_eq!(t.states[4].registers[2], Value::I64(7));
    assert_eq!(t.states[4].status, Status::Halted);
    let s = m
        .initial(
            Some(vec![Value::U64(u64::MAX), Value::I64(0), Value::I64(0)]),
            BTreeMap::new(),
            2,
        )
        .unwrap();
    let t = m.run(s).unwrap();
    assert_eq!(t.states[2].status, Status::Fault(Fault::Address));
    assert_eq!(t.states[2].heap, t.states[1].heap);
    assert_eq!(t.states[2].pc, 1);
    assert!(t.events[1].writes.is_empty());
}
#[test]
fn tape_output_and_fault_atomicity() {
    let m = machine(
        vec![I64],
        vec![
            Read { dst: 0, channel: 0 },
            Emit { channel: 0, src: 0 },
            Read { dst: 0, channel: 0 },
            Halt {},
        ],
        vec![
            Item {
                channel: 0,
                value: Value::I64(5),
            },
            Item {
                channel: 0,
                value: Value::Bool(true),
            },
        ],
    );
    let t = m.run(m.initial(None, BTreeMap::new(), 3).unwrap()).unwrap();
    assert_eq!(t.states[3].status, Status::Fault(Fault::TapeMismatch));
    assert_eq!(t.states[3].cursor, 1);
    assert_eq!(
        t.states[3].output,
        vec![Item {
            channel: 0,
            value: Value::I64(5)
        }]
    );
    assert_eq!(t.states[3].registers, vec![Value::I64(5)]);
    assert_eq!(t.events[2].reads, vec![(Location::Cursor, Value::U64(1))]);
    assert!(t.events[2].writes.is_empty());
}
#[test]
fn control_select_shift_and_boolean() {
    let m = machine(
        vec![I64, U64, Bool, I64],
        vec![
            Shr {
                dst: 3,
                value: 0,
                count: 1,
            },
            Neg { dst: 0, src: 0 },
            Not { dst: 2, src: 2 },
            Select {
                dst: 3,
                cond: 2,
                yes: 0,
                no: 3,
            },
            Br {
                cond: 2,
                yes: 6,
                no: 5,
            },
            Jmp { target: 7 },
            Xor {
                dst: 3,
                lhs: 0,
                rhs: 3,
            },
            Halt {},
        ],
        vec![],
    );
    let t = m
        .run(
            m.initial(
                Some(vec![
                    Value::I64(-8),
                    Value::U64(2),
                    Value::Bool(false),
                    Value::I64(0),
                ]),
                BTreeMap::new(),
                8,
            )
            .unwrap(),
        )
        .unwrap();
    assert_eq!(t.states[1].registers[3], Value::I64(-2));
    assert_eq!(t.states[4].registers[3], Value::I64(8));
    assert_eq!(t.states.last().unwrap().registers[3], Value::I64(0));
    assert_eq!(
        t.events.iter().map(|e| e.pc).collect::<Vec<_>>(),
        vec![0, 1, 2, 3, 4, 6, 7]
    );
}

#[test]
fn context_mismatch_rejected() {
    let p = vec![Halt {}];
    let a = machine(vec![I64], p.clone(), vec![]);
    let b = machine(
        vec![I64],
        p,
        vec![Item {
            channel: 0,
            value: Value::I64(0),
        }],
    );
    let c = machine(vec![I64], vec![Nop {}, Halt {}], vec![]);
    let s = a.initial(None, BTreeMap::new(), 1).unwrap();
    assert!(b.step(&s).is_err());
    assert!(c.step(&s).is_err());
    let t = a.initial(None, BTreeMap::new(), 1).unwrap();
    assert_eq!(s.digest(), t.digest());
    let mut t = t;
    t.registers[0] = Value::I64(1);
    assert_ne!(s.digest(), t.digest());
}
#[test]
fn remaining_bitwise_and_comparisons() {
    use Value as V;
    for (op, expected) in [
        (
            And {
                dst: 2,
                lhs: 0,
                rhs: 1,
            },
            0b1000,
        ),
        (
            Or {
                dst: 2,
                lhs: 0,
                rhs: 1,
            },
            0b1110,
        ),
        (
            Xor {
                dst: 2,
                lhs: 0,
                rhs: 1,
            },
            0b0110,
        ),
    ] {
        assert_eq!(
            binary(op, V::U64(0b1010), V::U64(0b1100)),
            (V::U64(expected), Status::Running)
        );
    }
    let ops = [
        (
            Eq {
                dst: 2,
                lhs: 0,
                rhs: 1,
            },
            false,
        ),
        (
            Ne {
                dst: 2,
                lhs: 0,
                rhs: 1,
            },
            true,
        ),
        (
            Lt {
                dst: 2,
                lhs: 0,
                rhs: 1,
            },
            true,
        ),
        (
            Le {
                dst: 2,
                lhs: 0,
                rhs: 1,
            },
            true,
        ),
        (
            Gt {
                dst: 2,
                lhs: 0,
                rhs: 1,
            },
            false,
        ),
        (
            Ge {
                dst: 2,
                lhs: 0,
                rhs: 1,
            },
            false,
        ),
    ];
    for (op, expected) in ops {
        let m = machine(vec![I64, I64, Bool], vec![op, Halt {}], vec![]);
        let s = m
            .initial(
                Some(vec![V::I64(-1), V::I64(1), V::Bool(false)]),
                BTreeMap::new(),
                2,
            )
            .unwrap();
        assert_eq!(m.step(&s).unwrap().0.registers[2], V::Bool(expected));
    }
}
#[test]
fn shift_negate_and_exhaustion_faults() {
    use Value as V;
    let m = machine(
        vec![I64, U64],
        vec![
            Shl {
                dst: 0,
                value: 0,
                count: 1,
            },
            Halt {},
        ],
        vec![],
    );
    for (x, c, expected, status) in [
        (i64::MAX, 1, -2, Status::Running),
        (3, 63, i64::MIN, Status::Running),
        (3, 64, 3, Status::Fault(Fault::InvalidShift)),
    ] {
        let s = m
            .initial(Some(vec![V::I64(x), V::U64(c)]), BTreeMap::new(), 2)
            .unwrap();
        let (n, _) = m.step(&s).unwrap();
        assert_eq!(
            (n.registers[0].clone(), n.status),
            (V::I64(expected), status)
        );
    }
    let m = machine(vec![I64], vec![Neg { dst: 0, src: 0 }, Halt {}], vec![]);
    let s = m
        .initial(Some(vec![V::I64(i64::MIN)]), BTreeMap::new(), 1)
        .unwrap();
    assert_eq!(m.step(&s).unwrap().0.status, Status::Fault(Fault::Overflow));
    let m = machine(
        vec![I64],
        vec![Read { dst: 0, channel: 0 }, Halt {}],
        vec![],
    );
    let s = m.initial(None, BTreeMap::new(), 1).unwrap();
    assert_eq!(
        m.step(&s).unwrap().0.status,
        Status::Fault(Fault::TapeExhausted)
    );
}
#[test]
fn move_noop_jump_and_heap_default() {
    use Value as V;
    let m = machine(
        vec![U64, I64, I64],
        vec![
            Nop {},
            Mov { dst: 2, src: 1 },
            Store { index: 0, src: 2 },
            Jmp { target: 5 },
            Halt {},
            Load { dst: 1, index: 0 },
            Halt {},
        ],
        vec![],
    );
    let t = m
        .run(
            m.initial(
                Some(vec![V::U64(2), V::I64(0), V::I64(9)]),
                BTreeMap::from([(2, V::I64(9))]),
                6,
            )
            .unwrap(),
        )
        .unwrap();
    assert_eq!(t.states.last().unwrap().status, Status::Halted);
    assert_eq!(
        t.events.iter().map(|e| e.pc).collect::<Vec<_>>(),
        vec![0, 1, 2, 3, 5, 6]
    );
    assert!(t.states[3].heap.is_empty());
    assert_eq!(t.events[2].writes, vec![(Location::Heap(2), V::I64(0))]);
}

#[test]
fn independent_state_and_tape_hash_vectors() {
    // Golden vectors calculated independently using Python struct.pack and hashlib.sha256.
    let p = janus_ir::assembly::compile(".reg a i64\n.heap i64 0 0\nhalt").unwrap();
    let m = Machine::new(p, vec![]).unwrap();
    let s = m.initial(None, BTreeMap::new(), 1).unwrap();
    let hex = |a: [u8; 32]| {
        const DIGITS: &[u8; 16] = b"0123456789abcdef";
        let mut out = String::with_capacity(64);
        for b in a {
            out.push(char::from(DIGITS[(b >> 4) as usize]));
            out.push(char::from(DIGITS[(b & 15) as usize]));
        }
        out
    };
    assert_eq!(
        hex(s.context().1),
        "f33ecd2b1df33155e445391ca2fc3146f5937e198810cc5cb2df7c982cffe96a"
    );
    assert_eq!(
        hex(s.digest()),
        "df54c782e233dbd637c4c6c19014daececb1c7c2f52d8a210d554fc32bb53375"
    );
}
#[test]
fn recoverable_snapshot_budget() {
    let m = machine(vec![I64], vec![Nop {}, Nop {}, Halt {}], vec![]);
    let s = m.initial(None, BTreeMap::new(), 3).unwrap();
    let (t, e) = m.run_with_history_budget(s.clone(), 500).unwrap();
    assert_eq!(e, Some(janus_ref::Error::Limit));
    assert_eq!(t.events.len(), 1);
    assert_eq!(t.states.len(), 2);
    assert_eq!(t.states[1], m.step(&s).unwrap().0);
    assert!(m.run_with_history_budget(s, 1).is_err());
}

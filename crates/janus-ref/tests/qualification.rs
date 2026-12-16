use janus_ir::{assembly, Value as V};
use janus_ref::{decode_tape, encode_tape, Error, Fault, Item, Location, Machine, Status};
use std::collections::BTreeMap;
use Location::{Cursor as C, Heap as H, Register as R};
const PREFIX:&str=".reg a i64\n.reg b i64\n.reg d i64\n.reg u u64\n.reg v u64\n.reg w u64\n.reg c bool\n.reg e bool\n.reg f bool\n.heap i64 8 0\n.channel x i64\n";
fn machine(op: &str, tape: Vec<Item>) -> Machine {
    Machine::new(
        assembly::compile(&format!("{PREFIX}{op}\nhalt\nend:\nhalt")).unwrap(),
        tape,
    )
    .unwrap()
}
fn values() -> Vec<V> {
    vec![
        V::I64(-7),
        V::I64(3),
        V::I64(99),
        V::U64(3),
        V::U64(2),
        V::U64(99),
        V::Bool(true),
        V::Bool(false),
        V::Bool(false),
    ]
}
#[test]
fn independent_specification_opcode_table() {
    // Expected values, control targets and access sequences are literal specification witnesses,
    // not computed by either evaluator.
    const A_VALUE: V = V::I64(-7);
    const B_VALUE: V = V::I64(3);
    const U_VALUE: V = V::U64(3);
    const V_VALUE: V = V::U64(2);
    const T_VALUE: V = V::Bool(true);
    const F_VALUE: V = V::Bool(false);
    type Witness = (
        &'static str,
        Vec<(Location, V)>,
        Vec<(Location, V)>,
        u32,
        Status,
    );
    let cases: Vec<Witness> = vec![
        ("nop", vec![], vec![], 1, Status::Running),
        (
            "const d, -12",
            vec![],
            vec![(R(2), V::I64(-12))],
            1,
            Status::Running,
        ),
        (
            "mov d, a",
            vec![(R(0), A_VALUE)],
            vec![(R(2), A_VALUE)],
            1,
            Status::Running,
        ),
        (
            "add d, a, b",
            vec![(R(0), A_VALUE), (R(1), B_VALUE)],
            vec![(R(2), V::I64(-4))],
            1,
            Status::Running,
        ),
        (
            "sub d, a, b",
            vec![(R(0), A_VALUE), (R(1), B_VALUE)],
            vec![(R(2), V::I64(-10))],
            1,
            Status::Running,
        ),
        (
            "mul d, a, b",
            vec![(R(0), A_VALUE), (R(1), B_VALUE)],
            vec![(R(2), V::I64(-21))],
            1,
            Status::Running,
        ),
        (
            "div d, a, b",
            vec![(R(0), A_VALUE), (R(1), B_VALUE)],
            vec![(R(2), V::I64(-2))],
            1,
            Status::Running,
        ),
        (
            "rem d, a, b",
            vec![(R(0), A_VALUE), (R(1), B_VALUE)],
            vec![(R(2), V::I64(-1))],
            1,
            Status::Running,
        ),
        (
            "neg d, a",
            vec![(R(0), A_VALUE)],
            vec![(R(2), V::I64(7))],
            1,
            Status::Running,
        ),
        (
            "and d, a, b",
            vec![(R(0), A_VALUE), (R(1), B_VALUE)],
            vec![(R(2), V::I64(1))],
            1,
            Status::Running,
        ),
        (
            "or d, a, b",
            vec![(R(0), A_VALUE), (R(1), B_VALUE)],
            vec![(R(2), V::I64(-5))],
            1,
            Status::Running,
        ),
        (
            "xor d, a, b",
            vec![(R(0), A_VALUE), (R(1), B_VALUE)],
            vec![(R(2), V::I64(-6))],
            1,
            Status::Running,
        ),
        (
            "not d, a",
            vec![(R(0), A_VALUE)],
            vec![(R(2), V::I64(6))],
            1,
            Status::Running,
        ),
        (
            "shl d, a, v",
            vec![(R(0), A_VALUE), (R(4), V_VALUE)],
            vec![(R(2), V::I64(-28))],
            1,
            Status::Running,
        ),
        (
            "shr d, a, v",
            vec![(R(0), A_VALUE), (R(4), V_VALUE)],
            vec![(R(2), V::I64(-2))],
            1,
            Status::Running,
        ),
        (
            "eq f, a, b",
            vec![(R(0), A_VALUE), (R(1), B_VALUE)],
            vec![(R(8), F_VALUE)],
            1,
            Status::Running,
        ),
        (
            "ne f, a, b",
            vec![(R(0), A_VALUE), (R(1), B_VALUE)],
            vec![(R(8), T_VALUE)],
            1,
            Status::Running,
        ),
        (
            "lt f, a, b",
            vec![(R(0), A_VALUE), (R(1), B_VALUE)],
            vec![(R(8), T_VALUE)],
            1,
            Status::Running,
        ),
        (
            "le f, a, b",
            vec![(R(0), A_VALUE), (R(1), B_VALUE)],
            vec![(R(8), T_VALUE)],
            1,
            Status::Running,
        ),
        (
            "gt f, a, b",
            vec![(R(0), A_VALUE), (R(1), B_VALUE)],
            vec![(R(8), F_VALUE)],
            1,
            Status::Running,
        ),
        (
            "ge f, a, b",
            vec![(R(0), A_VALUE), (R(1), B_VALUE)],
            vec![(R(8), F_VALUE)],
            1,
            Status::Running,
        ),
        (
            "select d, c, a, b",
            vec![(R(6), T_VALUE), (R(0), A_VALUE), (R(1), B_VALUE)],
            vec![(R(2), A_VALUE)],
            1,
            Status::Running,
        ),
        (
            "load d, u",
            vec![(R(3), U_VALUE), (H(3), V::I64(12))],
            vec![(R(2), V::I64(12))],
            1,
            Status::Running,
        ),
        (
            "store u, a",
            vec![(R(3), U_VALUE), (R(0), A_VALUE)],
            vec![(H(3), A_VALUE)],
            1,
            Status::Running,
        ),
        (
            "read d, x",
            vec![(C, V::U64(0))],
            vec![(R(2), V::I64(17)), (C, V::U64(1))],
            1,
            Status::Running,
        ),
        (
            "emit x, a",
            vec![(R(0), A_VALUE)],
            vec![],
            1,
            Status::Running,
        ),
        ("jmp end", vec![], vec![], 2, Status::Running),
        (
            "br c, end, end",
            vec![(R(6), T_VALUE)],
            vec![],
            2,
            Status::Running,
        ),
        (
            "assert c",
            vec![(R(6), T_VALUE)],
            vec![],
            1,
            Status::Running,
        ),
        ("halt", vec![], vec![], 0, Status::Halted),
        (
            "add w, u, v",
            vec![(R(3), U_VALUE), (R(4), V_VALUE)],
            vec![(R(5), V::U64(5))],
            1,
            Status::Running,
        ),
        (
            "sub w, u, v",
            vec![(R(3), U_VALUE), (R(4), V_VALUE)],
            vec![(R(5), V::U64(1))],
            1,
            Status::Running,
        ),
        (
            "mul w, u, v",
            vec![(R(3), U_VALUE), (R(4), V_VALUE)],
            vec![(R(5), V::U64(6))],
            1,
            Status::Running,
        ),
        (
            "div w, u, v",
            vec![(R(3), U_VALUE), (R(4), V_VALUE)],
            vec![(R(5), V::U64(1))],
            1,
            Status::Running,
        ),
        (
            "rem w, u, v",
            vec![(R(3), U_VALUE), (R(4), V_VALUE)],
            vec![(R(5), V::U64(1))],
            1,
            Status::Running,
        ),
        (
            "and w, u, v",
            vec![(R(3), U_VALUE), (R(4), V_VALUE)],
            vec![(R(5), V::U64(2))],
            1,
            Status::Running,
        ),
        (
            "or w, u, v",
            vec![(R(3), U_VALUE), (R(4), V_VALUE)],
            vec![(R(5), V::U64(3))],
            1,
            Status::Running,
        ),
        (
            "xor w, u, v",
            vec![(R(3), U_VALUE), (R(4), V_VALUE)],
            vec![(R(5), V::U64(1))],
            1,
            Status::Running,
        ),
        (
            "not w, u",
            vec![(R(3), U_VALUE)],
            vec![(R(5), V::U64(u64::MAX - 3))],
            1,
            Status::Running,
        ),
        (
            "shl w, u, v",
            vec![(R(3), U_VALUE), (R(4), V_VALUE)],
            vec![(R(5), V::U64(12))],
            1,
            Status::Running,
        ),
        (
            "shr w, u, v",
            vec![(R(3), U_VALUE), (R(4), V_VALUE)],
            vec![(R(5), V::U64(0))],
            1,
            Status::Running,
        ),
        (
            "and f, c, e",
            vec![(R(6), T_VALUE), (R(7), F_VALUE)],
            vec![(R(8), F_VALUE)],
            1,
            Status::Running,
        ),
        (
            "or f, c, e",
            vec![(R(6), T_VALUE), (R(7), F_VALUE)],
            vec![(R(8), T_VALUE)],
            1,
            Status::Running,
        ),
        (
            "xor f, c, e",
            vec![(R(6), T_VALUE), (R(7), F_VALUE)],
            vec![(R(8), T_VALUE)],
            1,
            Status::Running,
        ),
        (
            "not f, c",
            vec![(R(6), T_VALUE)],
            vec![(R(8), F_VALUE)],
            1,
            Status::Running,
        ),
        (
            "eq f, c, e",
            vec![(R(6), T_VALUE), (R(7), F_VALUE)],
            vec![(R(8), F_VALUE)],
            1,
            Status::Running,
        ),
        (
            "ne f, c, e",
            vec![(R(6), T_VALUE), (R(7), F_VALUE)],
            vec![(R(8), T_VALUE)],
            1,
            Status::Running,
        ),
        (
            "select d, e, a, b",
            vec![(R(7), F_VALUE), (R(0), A_VALUE), (R(1), B_VALUE)],
            vec![(R(2), B_VALUE)],
            1,
            Status::Running,
        ),
        (
            "br e, end, end",
            vec![(R(7), F_VALUE)],
            vec![],
            2,
            Status::Running,
        ),
        (
            "assert e",
            vec![(R(7), F_VALUE)],
            vec![],
            0,
            Status::AssertFailed,
        ),
    ];
    let count = cases.len();
    for (op, reads, writes, pc, intrinsic) in cases {
        for fuel in [1, 2, 9] {
            let m = machine(
                op,
                vec![Item {
                    channel: 0,
                    value: V::I64(17),
                }],
            );
            let s = m
                .initial(Some(values()), BTreeMap::from([(3, V::I64(12))]), fuel)
                .unwrap();
            let mut expected = s.clone();
            expected.pc = pc;
            expected.step = 1;
            expected.fuel = fuel - 1;
            expected.status = if fuel == 1 && intrinsic == Status::Running {
                Status::FuelExhausted
            } else {
                intrinsic
            };
            for (loc, val) in &writes {
                let loc = *loc;
                let val = val.clone();
                match loc {
                    R(i) => expected.registers[i as usize] = val,
                    H(i) => {
                        expected.heap.insert(i, val);
                    }
                    C => expected.cursor = 1,
                }
            }
            let emitted = if op == "emit x, a" {
                Some(Item {
                    channel: 0,
                    value: A_VALUE,
                })
            } else {
                None
            };
            if let Some(item) = &emitted {
                expected.output.push(item.clone());
            }
            let (actual, event) = m.step(&s).unwrap();
            assert_eq!(actual, expected, "{op} fuel={fuel}");
            assert_eq!(event.pc, 0);
            assert_eq!(event.reads, reads);
            assert_eq!(event.writes, writes);
            assert_eq!(event.emitted, emitted);
            assert_eq!(event.status, expected.status);
        }
    }
    println!(
        "B5 literal opcode witnesses={} executions={}",
        count,
        count * 3
    );
}
#[test]
fn faults_preserve_every_guest_field() {
    let cases = [
        (
            "div d, a, b",
            vec![(R(1), V::I64(0))],
            Fault::DivideByZero,
            vec![(R(0), V::I64(-7)), (R(1), V::I64(0))],
        ),
        (
            "rem d, a, b",
            vec![(R(0), V::I64(i64::MIN)), (R(1), V::I64(-1))],
            Fault::Overflow,
            vec![(R(0), V::I64(i64::MIN)), (R(1), V::I64(-1))],
        ),
        (
            "shl d, a, v",
            vec![(R(4), V::U64(64))],
            Fault::InvalidShift,
            vec![(R(0), V::I64(-7)), (R(4), V::U64(64))],
        ),
        (
            "store u, a",
            vec![(R(3), V::U64(8))],
            Fault::Address,
            vec![(R(3), V::U64(8)), (R(0), V::I64(-7))],
        ),
        (
            "load d, u",
            vec![(R(3), V::U64(u64::MAX))],
            Fault::Address,
            vec![(R(3), V::U64(u64::MAX))],
        ),
        (
            "read d, x",
            vec![],
            Fault::TapeExhausted,
            vec![(C, V::U64(0))],
        ),
    ];
    for (op, edits, fault, reads) in cases {
        let m = machine(op, vec![]);
        let s = m
            .initial(Some(values()), BTreeMap::from([(3, V::I64(12))]), 1)
            .unwrap();
        let s = if edits.is_empty() {
            s
        } else {
            m.intervene(&s, &edits).unwrap()
        };
        let (actual, event) = m.step(&s).unwrap();
        let mut expected = s.clone();
        expected.status = Status::Fault(fault);
        expected.step = 1;
        expected.fuel = 0;
        assert_eq!(actual, expected);
        assert_eq!(event.reads, reads);
        assert!(event.writes.is_empty());
        assert_eq!(event.emitted, None);
    }
    for item in [
        Item {
            channel: 1,
            value: V::I64(7),
        },
        Item {
            channel: 0,
            value: V::Bool(true),
        },
    ] {
        let m = machine("read d, x", vec![item]);
        let s = m.initial(Some(values()), BTreeMap::new(), 1).unwrap();
        let (n, e) = m.step(&s).unwrap();
        assert_eq!(n.status, Status::Fault(Fault::TapeMismatch));
        assert_eq!(n.cursor, 0);
        assert_eq!(n.registers, s.registers);
        assert!(e.writes.is_empty());
    }
}
#[test]
fn canonical_roundtrip_and_hostile_inputs() {
    let tape = vec![
        Item {
            channel: 0,
            value: V::I64(i64::MIN),
        },
        Item {
            channel: 2,
            value: V::Bool(true),
        },
        Item {
            channel: 1,
            value: V::U64(u64::MAX),
        },
    ];
    let bytes = encode_tape(&tape);
    assert_eq!(decode_tape(&bytes).unwrap(), tape);
    for n in 0..bytes.len() {
        assert!(decode_tape(&bytes[..n]).is_err());
    }
    let mut extra = bytes.clone();
    extra.push(0);
    assert!(decode_tape(&extra).is_err());
    let m = machine("emit x, a", tape);
    let s = m
        .initial(
            Some(values()),
            BTreeMap::from([(1, V::I64(7)), (3, V::I64(9))]),
            2,
        )
        .unwrap();
    let t = m.run(s).unwrap();
    for s in t.states {
        let b = s.canonical_bytes();
        assert_eq!(m.decode_state(&b).unwrap(), s);
        for n in 0..b.len() {
            assert!(m.decode_state(&b[..n]).is_err());
        }
        let mut extra = b.clone();
        extra.push(0);
        assert!(m.decode_state(&extra).is_err());
        let mut bad = b.clone();
        bad[15] ^= 1;
        assert!(m.decode_state(&bad).is_err());
        let mut seed = 17u64;
        for _ in 0..4096 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            let mut x = b.clone();
            let i = (seed as usize) % x.len();
            x[i] ^= (seed >> 32) as u8;
            if let Ok(q) = m.decode_state(&x) {
                assert_eq!(q.canonical_bytes(), x);
            }
        }
    }
}
#[test]
fn controlled_edits_and_recovery() {
    let m = machine("nop", vec![]);
    let s = m
        .initial(Some(values()), BTreeMap::from([(3, V::I64(12))]), 2)
        .unwrap();
    let n = m
        .intervene(&s, &[(R(0), V::I64(88)), (H(3), V::I64(0))])
        .unwrap();
    assert_eq!(n.step, s.step);
    assert_eq!(n.fuel, s.fuel);
    assert_eq!(n.pc, s.pc);
    assert!(n.heap.is_empty());
    assert_eq!(s.heap.get(&3), Some(&V::I64(12)));
    for e in [
        vec![(R(0), V::I64(1)), (R(0), V::I64(1))],
        vec![(R(0), V::Bool(true))],
        vec![(H(8), V::I64(1))],
        vec![(C, V::U64(0))],
    ] {
        assert_eq!(m.intervene(&s, &e), Err(Error::InvalidInitial));
    }
    let mut forged = s.clone();
    forged.status = Status::FuelExhausted;
    assert!(m.validate(&forged).is_err());
    forged = s.clone();
    forged.step = u64::MAX;
    assert!(m.validate(&forged).is_err());
    let (trace, error) = m.run_with_history_budget(s.clone(), 1000).unwrap();
    assert_eq!(error, Some(Error::Limit));
    assert_eq!(trace.states[0], s);
    assert_eq!(trace.states.len(), trace.events.len() + 1);
    let halted = m.run(s).unwrap().states.pop().unwrap();
    assert_eq!(
        m.intervene(&halted, &[(R(0), V::I64(1))]),
        Err(Error::Terminal)
    );
}

#[test]
fn immutable_checked_view_and_explicit_import() {
    let m = machine("nop", vec![]);
    let s = m.start(Some(values()), BTreeMap::new(), 1).unwrap();
    let edited = m.edit_view(&s, &[(R(0), V::I64(12))]).unwrap();
    assert_eq!(s.registers[0], V::I64(-7));
    assert_eq!(edited.registers[0], V::I64(12));
    let (terminal, _) = m.advance(&edited).unwrap();
    assert_eq!(terminal.status, Status::FuelExhausted);
    assert!(matches!(m.advance(&terminal), Err(Error::Terminal)));
    assert!(matches!(
        m.edit_view(&terminal, &[(R(0), V::I64(1))]),
        Err(Error::Terminal)
    ));
    let mut detached = s.snapshot();
    detached.registers[0] = V::I64(99);
    assert_eq!(s.registers[0], V::I64(-7));
    assert_eq!(m.import_view(detached).unwrap().registers[0], V::I64(99));
    let t = m.run(s.snapshot()).unwrap();
    assert_eq!(t.view(0).unwrap().snapshot(), s.snapshot());
}

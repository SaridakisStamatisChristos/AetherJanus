use janus_ir::{assembly, exact, Value, VerifiedProgram, EXACT_LIMITS, EXACT_VERSION};
use janus_ref::{Error, Fault, Item, Location, Machine, Status};
use std::collections::BTreeMap;

fn big(s: &str) -> Value {
    Value::Bigint(exact::Int::parse(s, EXACT_LIMITS).unwrap())
}
fn rat(n: &str, d: &str) -> Value {
    Value::Rational(exact::Rational::parse(n, d, EXACT_LIMITS).unwrap())
}
#[test]
fn exact_integer_guest_with_memory_and_tape() {
    let p = assembly::compile(".reg a bigint\n.reg b bigint\n.reg c bigint\n.reg i u64\n.reg ok bool\n.heap bigint 3 0\n.channel input bigint\n.channel output bigint\nread a, input\nconst b, 340282366920938463463374607431768211456\nmul c, a, b\nstore i, c\nload a, i\neq ok, a, c\nassert ok\nemit output, a\nhalt").unwrap();
    assert_eq!(p.program().format, EXACT_VERSION);
    assert_eq!(
        VerifiedProgram::from_canonical(&p.canonical_bytes()).unwrap(),
        p
    );
    let tape = vec![Item {
        channel: 0,
        value: big("340282366920938463463374607431768211456"),
    }];
    let m = Machine::new(p, tape.clone()).unwrap();
    let root = m.initial(None, BTreeMap::new(), 20).unwrap();
    let trace = m.run(root).unwrap();
    let expected =
        big("115792089237316195423570985008687907853269984665640564039457584007913129639936");
    let end = trace.states.last().unwrap();
    assert_eq!(end.status, Status::Halted);
    assert_eq!(
        end.output,
        vec![Item {
            channel: 1,
            value: expected.clone()
        }]
    );
    assert_eq!(end.heap.get(&0), Some(&expected));
    for s in &trace.states {
        assert_eq!(m.decode_state(&s.canonical_bytes()).unwrap(), *s);
    }
    assert_eq!(
        janus_ref::decode_tape(&janus_ref::encode_tape(&tape)).unwrap(),
        tape
    );
}
#[test]
fn rational_guest_normalized_arithmetic_and_fault_atomicity() {
    let p=assembly::compile(".reg a rational\n.reg b rational\n.reg c rational\n.reg ok bool\n.heap rational 1 0/1\nconst a, 1/3\nconst b, 1/6\nadd c, a, b\nneg a, c\nlt ok, a, b\nassert ok\nconst b, 0/1\ndiv c, a, b\nhalt").unwrap();
    let m = Machine::new(p, vec![]).unwrap();
    let t = m
        .run(m.initial(None, BTreeMap::new(), 20).unwrap())
        .unwrap();
    assert_eq!(t.states[3].registers[2], rat("1", "2"));
    assert_eq!(t.states[4].registers[0], rat("-1", "2"));
    let end = t.states.last().unwrap();
    assert_eq!(end.status, Status::Fault(Fault::DivideByZero));
    assert_eq!(end.registers, t.states[t.states.len() - 2].registers);
    assert!(t.events.last().unwrap().writes.is_empty());
    assert_eq!(end.step, 8);
}
#[test]
fn resource_limit_preserves_prestate_and_is_not_guest_fault() {
    let p = assembly::compile(".reg a bigint\n.reg b bigint\n.heap bigint 1 0\nmul a, a, b\nhalt")
        .unwrap();
    let m = Machine::new(p, vec![]).unwrap();
    // 10^10000 has 33220 bits: the product exceeds the 65536-bit guest cap.
    let x = big(&format!("1{}", "0".repeat(10_000)));
    let s = m
        .initial(Some(vec![x.clone(), x]), BTreeMap::new(), 2)
        .unwrap();
    assert_eq!(m.step(&s), Err(Error::Limit));
    let (t, e) = m.run_recoverable(s.clone()).unwrap();
    assert_eq!(e, Some(Error::Limit));
    assert_eq!(t.states, vec![s]);
    assert!(t.events.is_empty());
}
#[test]
fn exact_edits_are_atomic_and_legacy_schema_cannot_smuggle_exact_types() {
    let p = assembly::compile(".reg a bigint\n.heap bigint 1 0\nhalt").unwrap();
    let m = Machine::new(p.clone(), vec![]).unwrap();
    let s = m.initial(None, BTreeMap::new(), 2).unwrap();
    let x = big("184467440737095516160");
    let n = m
        .intervene(
            &s,
            &[
                (Location::Register(0), x.clone()),
                (Location::Heap(0), x.clone()),
            ],
        )
        .unwrap();
    assert_eq!(n.registers[0], x);
    assert_eq!(s.registers[0], big("0"));
    assert!(m
        .intervene(
            &s,
            &[
                (Location::Register(0), x.clone()),
                (Location::Register(0), x)
            ]
        )
        .is_err());
    let mut legacy = p.program().clone();
    legacy.format = janus_ir::VERSION.into();
    assert!(VerifiedProgram::verify(legacy).is_err());
    assert!(
        assembly::compile(".reg a rational\n.heap rational 1 0/1\nconst a, 2/4\nhalt").is_err()
    );
    assert!(assembly::compile(".reg a rational\n.heap rational 1 0/1\nrem a, a, a\nhalt").is_err());
    assert!(assembly::compile(".reg a bigint\n.heap bigint 1 0\nnot a, a\nhalt").is_err());
}

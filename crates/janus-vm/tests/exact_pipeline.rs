use janus_cert::{self as cert, Claim};
use janus_history::{
    persistent::{
        archive::{Archive, ArchiveLimits},
        PersistentHistory,
    },
    Limits, Schedule,
};
use janus_ir::{assembly, exact, Value, EXACT_LIMITS};
use janus_ref::{Location, Machine, Status};
use janus_vm::{causality, certificates, inverse, reuse, Vm};
use std::collections::BTreeMap;

fn big(s: &str) -> Value {
    Value::Bigint(exact::Int::parse(s, EXACT_LIMITS).unwrap())
}
fn rat(n: &str, d: &str) -> Value {
    Value::Rational(exact::Rational::parse(n, d, EXACT_LIMITS).unwrap())
}

#[test]
fn reference_optimized_reuse_exact_boundaries() {
    let p=assembly::compile(".reg a rational\n.reg b rational\n.reg result rational\n.reg unused rational\n.heap rational 2 0/1\n.channel out rational\nconst a, 1/3\nconst b, 7/12\nmul result, a, b\nadd result, result, a\nemit out, result\nhalt").unwrap();
    let m = Machine::new(p.clone(), vec![]).unwrap();
    let mut engine =
        reuse::Engine::new(Vm::new(p, vec![]).unwrap(), reuse::Config::default()).unwrap();
    for i in 1..=16 {
        let values = vec![
            rat("0", "1"),
            rat("0", "1"),
            rat("0", "1"),
            rat(&i.to_string(), "1"),
        ];
        let initial = m.initial(Some(values), BTreeMap::new(), 20).unwrap();
        let oracle = m.run(initial.clone()).unwrap();
        let root = engine.vm().import(&initial).unwrap();
        let span = engine.advance(&root, 20).unwrap();
        assert_eq!(span.end().snapshot(), *oracle.states.last().unwrap());
        assert_eq!(span.end().snapshot().registers[2], rat("19", "36"));
        let expanded = span.expand(engine.vm()).unwrap();
        for (j, (r, e)) in expanded.into_iter().enumerate() {
            assert_eq!(r.snapshot(), oracle.states[j + 1]);
            assert_eq!(e, oracle.events[j]);
        }
        assert_eq!(span.reused(), i > 1);
    }
    assert_eq!(engine.stats().hits, 15);
}
#[test]
fn exact_inverse_certificate_archive_and_causality() {
    let p=assembly::compile(".reg a bigint\n.reg b bigint\n.reg ok bool\n.heap bigint 1 0\nlt ok, a, b\nassert ok\nhalt").unwrap();
    let m = Machine::new(p.clone(), vec![]).unwrap();
    let init = vec![big("184467440737095516160"), big("0"), Value::Bool(false)];
    let s = m.initial(Some(init.clone()), BTreeMap::new(), 5).unwrap();
    let manifest = inverse::Manifest {
        domains: vec![inverse::Domain {
            step: 0,
            target: Location::Register(1),
            choices: vec![
                inverse::Choice::NoChange,
                inverse::Choice::Set {
                    value: big("184467440737095516161"),
                    cost: 1,
                },
                inverse::Choice::Set {
                    value: big("184467440737095516162"),
                    cost: 1,
                },
            ],
        }],
        goal: vec![inverse::Expr::Cell {
            location: Location::Register(1),
            cmp: inverse::Cmp::Gt,
            value: big("184467440737095516160"),
        }],
        ..inverse::Manifest::default()
    };
    let problem =
        inverse::Problem::new(&m, &s, manifest, inverse::SchemaLimits::default()).unwrap();
    let report = inverse::solve(
        &problem,
        reuse::Config::default(),
        inverse::SearchLimits::default(),
    )
    .unwrap();
    assert_eq!(report.verdict, inverse::Verdict::Optimal);
    assert_eq!(report.witness.as_ref().unwrap().key.rank, 1);
    let binding = certificates::inverse_binding(&problem, &s, vec![]);
    let proof =
        certificates::write_inverse(Vec::new(), &problem, &binding, &report, false).unwrap();
    assert!(
        matches!(cert::verify(proof.as_slice(),cert::Limits::default(),Some(&binding)),cert::Verdict::Verified(v) if v.claim==Claim::Optimal)
    );
    let mut archive = Archive::single(
        PersistentHistory::new(
            Machine::new(p, vec![]).unwrap(),
            Some(init),
            BTreeMap::new(),
            5,
            Limits::default(),
        )
        .unwrap(),
    )
    .unwrap();
    let head = archive
        .history()
        .head(archive.branch("main").unwrap())
        .unwrap();
    archive.fork("main", head, "repair").unwrap();
    archive.run("main", &Schedule::new()).unwrap();
    archive
        .edit(
            "repair",
            &[janus_history::Edit {
                target: janus_history::Target::Register(1),
                value: big("184467440737095516161"),
            }],
        )
        .unwrap();
    archive.run("repair", &Schedule::new()).unwrap();
    archive
        .attach_certificate(proof, ArchiveLimits::default())
        .unwrap();
    let bytes = archive.encode(ArchiveLimits::default()).unwrap();
    let a = Archive::decode(&bytes, ArchiveLimits::default(), Limits::default()).unwrap();
    assert_eq!(a.encode(ArchiveLimits::default()).unwrap(), bytes);
    let t = causality::Timeline::from_persistent(
        a.machine(),
        a.history(),
        a.branch("repair").unwrap(),
        causality::Limits::default(),
    )
    .unwrap();
    assert_eq!(t.end().status, Status::Halted);
    let mut g = causality::Graph::build(&t, causality::Limits::default()).unwrap();
    assert!(!g
        .explain(causality::Observation::Cell(Location::Register(2)))
        .unwrap()
        .nodes
        .is_empty());
}

#[test]
fn near_cap_exact_reuse_preserves_valid_overwrites_and_rejects_growth() {
    use janus_ir::{Heap, Instr, Program, Ty, VerifiedProgram, EXACT_VERSION};
    let huge = big(&format!("1{}", "0".repeat(19_700)));
    let small = big("0");
    let limit = 32 * 1024 * 1024;
    let count = (limit - small.dynamic_bytes()) / huge.dynamic_bytes();
    let values = vec![huge.clone(); count];
    let mut regs = values.clone();
    regs.push(small.clone());
    let p = VerifiedProgram::verify(Program {
        format: EXACT_VERSION.into(),
        registers: vec![Ty::Bigint; count + 1],
        heap: Heap {
            ty: Ty::Bigint,
            capacity: 0,
            default: small.clone(),
        },
        channels: vec![],
        instructions: vec![
            Instr::Mov { dst: 0, src: 0 },
            Instr::Mov {
                dst: count as u32,
                src: 0,
            },
            Instr::Halt {},
        ],
    })
    .unwrap();
    let m = Machine::new(p.clone(), vec![]).unwrap();
    let vm = Vm::new(p, vec![]).unwrap();
    let s = m.initial(Some(regs), BTreeMap::new(), 3).unwrap();
    let root = vm.import(&s).unwrap();
    let (end, seg) = vm.record(&root, 1).unwrap();
    assert!(vm.matches(&root, &seg, 1).unwrap());
    assert_eq!(
        vm.expand(&root, &seg, 1).unwrap()[0].0.snapshot(),
        end.snapshot()
    );
    assert!(matches!(vm.step(&end), Err(janus_ref::Error::Limit)));
    assert_eq!(m.step(&end.snapshot()), Err(janus_ref::Error::Limit));
    // A lower-payload source can record this same write successfully.
    let mut smaller = values;
    smaller[1] = small.clone();
    smaller.push(small);
    let source = vm.initial(Some(smaller), BTreeMap::new(), 3).unwrap();
    let source = vm.step(&source).unwrap().0;
    let (_, growth) = vm.record(&source, 1).unwrap();
    assert!(!vm.matches(&end, &growth, 1).unwrap());
    assert!(vm.matches(&source, &growth, 1).unwrap());
}

#[test]
fn oversized_exact_imports_reject_consistently() {
    let p = assembly::compile(".reg a bigint\n.reg b bigint\n.heap bigint 1 0\nmov b, a\nhalt")
        .unwrap();
    let m = Machine::new(p.clone(), vec![]).unwrap();
    let vm = Vm::new(p, vec![]).unwrap();
    let initial = m.initial(None, BTreeMap::new(), 4).unwrap();
    let oversized = Value::Bigint(
        exact::Int::parse(
            &"9".repeat(20_000),
            exact::Limits {
                max_bits: 131_072,
                max_work: u64::MAX,
            },
        )
        .unwrap(),
    );
    assert!(!oversized.within_guest_limits());
    let mut bad_register = initial.clone();
    bad_register.registers[0] = oversized.clone();
    assert_eq!(m.validate(&bad_register), Err(janus_ref::Error::Invariant));
    assert_eq!(
        m.step(&bad_register).err(),
        Some(janus_ref::Error::Invariant)
    );
    assert!(matches!(
        vm.import(&bad_register),
        Err(janus_ref::Error::Invariant)
    ));
    let mut bad_heap = initial;
    bad_heap.heap.insert(0, oversized);
    assert_eq!(m.validate(&bad_heap), Err(janus_ref::Error::Invariant));
    assert_eq!(m.step(&bad_heap).err(), Some(janus_ref::Error::Invariant));
    assert!(matches!(
        vm.import(&bad_heap),
        Err(janus_ref::Error::Invariant)
    ));
}

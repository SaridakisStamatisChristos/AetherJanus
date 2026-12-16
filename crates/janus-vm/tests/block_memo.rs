use janus_ir::{assembly, Value as V};
use janus_ref::{Location, Machine, Status};
use janus_vm::{
    reuse::{Config, Engine, Policy},
    Vm,
};
use std::collections::BTreeMap;

#[test]
fn block_memo_respects_control_and_exact_effects() {
    let p = assembly::compile(".reg a i64\n.reg b i64\n.reg ok bool\n.reg variant i64\n.heap i64 0 0\nconst b, 1\nloop:\nsub a, a, b\ngt ok, a, b\nbr ok, loop, done\ndone:\nhalt").unwrap();
    let m = Machine::new(p.clone(), vec![]).unwrap();
    let mut engine = Engine::new_block_memo(
        Vm::new(p, vec![]).unwrap(),
        Config {
            policy: Policy::Footprint,
            segment_cap: 256,
            ..Config::default()
        },
    )
    .unwrap();
    let mut reused = 0;
    for variant in 0..10 {
        let s = m
            .initial(
                Some(vec![V::I64(10), V::I64(0), V::Bool(false), V::I64(variant)]),
                BTreeMap::new(),
                100,
            )
            .unwrap();
        let trace = m.run(s.clone()).unwrap();
        let mut r = engine.vm().import(&s).unwrap();
        let mut at = 0;
        while r.status() == Status::Running {
            let span = engine.advance(&r, 256).unwrap();
            let bound = match r.pc() {
                0 | 4 => 1,
                1 => 3,
                2 => 2,
                3 => 1,
                _ => panic!("pc"),
            };
            assert!(span.len() <= bound);
            reused += usize::from(span.reused());
            for (root, event) in span.expand(engine.vm()).unwrap() {
                assert_eq!(event, trace.events[at]);
                at += 1;
                assert_eq!(root.snapshot(), trace.states[at]);
            }
            r = span.end().clone();
        }
        assert_eq!(at, trace.events.len());
    }
    assert!(reused > 0);
}

#[test]
fn block_memo_respects_intervention_distance_and_fault() {
    let p = assembly::compile(
        ".reg a i64\n.reg b i64\n.heap i64 0 0\nconst a, 12\nconst b, 2\ndiv a, a, b\nhalt",
    )
    .unwrap();
    let m = Machine::new(p.clone(), vec![]).unwrap();
    let mut e = Engine::new_block_memo(Vm::new(p, vec![]).unwrap(), Config::default()).unwrap();
    let initial = m.initial(None, BTreeMap::new(), 10).unwrap();
    let root = e.vm().import(&initial).unwrap();
    let prefix = e.advance(&root, 2).unwrap();
    assert_eq!(prefix.len(), 2);
    let s = m
        .intervene(
            &prefix.end().snapshot(),
            &[(Location::Register(1), V::I64(0))],
        )
        .unwrap();
    let root = e.vm().import(&s).unwrap();
    let expected = m.run(s).unwrap();
    let tail = e.advance(&root, 256).unwrap();
    assert_eq!(tail.len(), 1);
    assert_eq!(tail.end().snapshot(), *expected.states.last().unwrap());
    assert_eq!(tail.expand(e.vm()).unwrap()[0].1, expected.events[0]);
}

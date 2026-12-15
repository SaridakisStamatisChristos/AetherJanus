use janus_ir::{assembly, Value as V};
use janus_ref::{Error, Item, Location as L, Machine, Status, MAX_OUTPUT};
use janus_vm::{
    reuse::{Boundary, Config, Engine, HistoryLimits, Policy, Schedule, Side},
    Vm,
};
use std::collections::BTreeMap;
fn engine(src: &str, tape: Vec<Item>, cfg: Config) -> Engine {
    Engine::new(Vm::new(assembly::compile(src).unwrap(), tape).unwrap(), cfg).unwrap()
}
fn config(policy: Policy) -> Config {
    Config {
        policy,
        segment_cap: 64,
        ..Config::default()
    }
}
#[test]
fn exact_vs_footprint_and_write_only() {
    let src = ".reg a i64\n.reg irrelevant i64\n.heap i64 0 0\nconst a, 7\nhalt";
    for policy in [
        Policy::Off,
        Policy::Exact,
        Policy::Footprint,
        Policy::Adaptive,
    ] {
        let mut e = engine(src, vec![], config(policy));
        let a = e
            .vm()
            .initial(Some(vec![V::I64(7), V::I64(0)]), BTreeMap::new(), 2)
            .unwrap();
        let b = e
            .vm()
            .intervene(
                &a,
                &[(L::Register(0), V::I64(99)), (L::Register(1), V::I64(42))],
            )
            .unwrap();
        assert!(!e.advance(&a, 2).unwrap().reused());
        let again = e.advance(&a, 2).unwrap();
        assert_eq!(again.reused(), policy != Policy::Off);
        let s = e.advance(&b, 2).unwrap();
        assert_eq!(
            s.reused(),
            matches!(policy, Policy::Footprint | Policy::Adaptive)
        );
        assert_eq!(s.end().snapshot().registers, vec![V::I64(7), V::I64(42)]);
        assert_eq!(s.at(e.vm(), 0).unwrap().snapshot().registers[0], V::I64(99));
        assert_eq!(
            s.expand(e.vm()).unwrap().last().unwrap().0.snapshot(),
            s.end().snapshot()
        );
    }
}
#[test]
fn tape_address_output_and_fuel_guards() {
    let src=".reg a i64\n.reg addr u64\n.heap i64 8 0\n.channel x i64\nload a, addr\nread a, x\nemit x, a\nhalt";
    let tape = vec![
        Item {
            channel: 0,
            value: V::I64(9),
        },
        Item {
            channel: 0,
            value: V::I64(17),
        },
    ];
    let mut e = engine(src, tape.clone(), config(Policy::Footprint));
    let r = Machine::new(assembly::compile(src).unwrap(), tape).unwrap();
    let a = e
        .vm()
        .initial(
            Some(vec![V::I64(0), V::U64(3)]),
            BTreeMap::from([(3, V::I64(12)), (4, V::I64(25))]),
            3,
        )
        .unwrap();
    let s = e.advance(&a, 3).unwrap();
    assert_eq!(s.end().status(), Status::FuelExhausted);
    let mut b = a.snapshot();
    b.fuel = 4;
    b.output.push(Item {
        channel: 0,
        value: V::I64(42),
    });
    let root = e.vm().import(&b).unwrap();
    let hit = e.advance(&root, 4).unwrap();
    assert!(hit.reused());
    assert_eq!(hit.end().snapshot(), r.run(b.clone()).unwrap().states[3]);
    assert_eq!(hit.end().status(), Status::Running);
    b.cursor = 1;
    let root = e.vm().import(&b).unwrap();
    let miss = e.advance(&root, 4).unwrap();
    assert!(!miss.reused());
    assert_eq!(
        miss.end().snapshot(),
        *r.run(b.clone()).unwrap().states.last().unwrap()
    );
    b.cursor = 0;
    b.registers[1] = V::U64(4);
    let root = e.vm().import(&b).unwrap();
    assert!(!e.advance(&root, 4).unwrap().reused());
    let root = e.vm().import(&a.snapshot()).unwrap();
    assert!(!e.advance(&root, 2).unwrap().reused());
}
#[test]
fn scheduled_edit_and_lazy_history_are_exact() {
    let src=".reg a i64\n.reg b i64\n.reg c bool\n.heap i64 0 0\nconst a, 10\nconst b, 2\nlt c, a, b\nassert c\nhalt";
    let mut e = engine(src, vec![], config(Policy::Footprint));
    let a = e.vm().initial(None, BTreeMap::new(), 10).unwrap();
    let base = e
        .run(&a, &Schedule::new(), HistoryLimits::default())
        .unwrap();
    assert_eq!(base.end().status(), Status::AssertFailed);
    let schedule = Schedule::from([(2, vec![(L::Register(1), V::I64(11))])]);
    let alt = e.run(&a, &schedule, HistoryLimits::default()).unwrap();
    assert_eq!(alt.end().status(), Status::Halted);
    assert_eq!(alt.reached, vec![2]);
    assert_eq!(alt.unreachable, None);
    assert!(alt.seek(e.vm(), 2, Side::Unique).is_err());
    assert_eq!(
        alt.seek(e.vm(), 2, Side::Before)
            .unwrap()
            .snapshot()
            .registers[1],
        V::I64(2)
    );
    assert_eq!(
        alt.seek(e.vm(), 2, Side::After)
            .unwrap()
            .snapshot()
            .registers[1],
        V::I64(11)
    );
    assert_eq!(
        base.seek(e.vm(), 2, Side::Unique)
            .unwrap()
            .snapshot()
            .registers[1],
        V::I64(2)
    );
    let r = Machine::new(assembly::compile(src).unwrap(), vec![]).unwrap();
    let mut state = a.snapshot();
    for boundary in alt.boundaries() {
        match boundary {
            Boundary::Guest(s) => {
                for (next, event) in s.expand(e.vm()).unwrap() {
                    let (n, ev) = r.step(&state).unwrap();
                    assert_eq!(n, next.snapshot());
                    assert_eq!(ev, event);
                    state = n;
                }
            }
            Boundary::Edit { edits, .. } => state = r.intervene(&state, edits).unwrap(),
        }
    }
    assert_eq!(state, alt.end().snapshot());
    let unreachable = e
        .run(
            &a,
            &Schedule::from([(4, vec![(L::Register(1), V::I64(11))])]),
            HistoryLimits::default(),
        )
        .unwrap();
    assert_eq!(unreachable.unreachable, Some(4));
}
#[test]
fn eviction_keeps_owned_templates_and_limits_hold() {
    let src = ".reg a i64\n.reg b i64\n.heap i64 0 0\nmov b, a\nhalt";
    let mut e = engine(
        src,
        vec![],
        Config {
            max_records: 1,
            max_bytes: 4096,
            ..config(Policy::Footprint)
        },
    );
    let a = e
        .vm()
        .initial(Some(vec![V::I64(1), V::I64(0)]), BTreeMap::new(), 2)
        .unwrap();
    let span = e.advance(&a, 2).unwrap();
    for i in 2..40 {
        let b = e
            .vm()
            .intervene(&a, &[(L::Register(0), V::I64(i))])
            .unwrap();
        let s = e.advance(&b, 2).unwrap();
        assert_eq!(s.end().snapshot().registers[1], V::I64(i));
        assert!(e.stats().records <= 1);
        assert!(e.stats().bytes <= 4096);
    }
    assert!(e.stats().evictions > 0);
    assert_eq!(
        span.expand(e.vm()).unwrap().last().unwrap().0.snapshot(),
        span.end().snapshot()
    );
    let mut e = engine(
        src,
        vec![],
        Config {
            max_bytes: 0,
            ..config(Policy::Footprint)
        },
    );
    let a = e.vm().initial(None, BTreeMap::new(), 2).unwrap();
    assert!(!e.advance(&a, 2).unwrap().reused());
    assert_eq!(e.stats().records, 0);
}
#[test]
fn adaptive_miss_pressure_and_recovery() {
    let src = ".reg a i64\n.reg b i64\n.heap i64 0 0\nmov b, a\nhalt";
    let mut e = engine(
        src,
        vec![],
        Config {
            segment_cap: 8,
            max_records: 4,
            ..config(Policy::Adaptive)
        },
    );
    let a = e.vm().initial(None, BTreeMap::new(), 2).unwrap();
    for i in 1..33 {
        let b = e
            .vm()
            .intervene(&a, &[(L::Register(0), V::I64(i))])
            .unwrap();
        assert_eq!(
            e.advance(&b, 2).unwrap().end().snapshot().registers[1],
            V::I64(i)
        );
    }
    let site = e.site(0).unwrap();
    assert!(site.cap < 8);
    assert_eq!(site.hits, 0);
    assert!(e.stats().records <= 4);
}
#[test]
fn resource_limit_retains_valid_prefix_and_no_hit_bypass() {
    let src = ".reg a i64\n.heap i64 0 0\n.channel x i64\nconst a, 7\nemit x, a\nhalt";
    let mut e = engine(src, vec![], config(Policy::Footprint));
    let a = e.vm().initial(None, BTreeMap::new(), 3).unwrap();
    e.advance(&a, 3).unwrap();
    let mut state = a.snapshot();
    state.output = vec![
        Item {
            channel: 0,
            value: V::I64(0)
        };
        MAX_OUTPUT
    ];
    let b = e.vm().import(&state).unwrap();
    let h = e
        .run(
            &b,
            &Schedule::new(),
            HistoryLimits {
                logical_bytes: 128 * 1024 * 1024,
                ..HistoryLimits::default()
            },
        )
        .unwrap();
    assert_eq!(h.error, Some(Error::Limit));
    assert_eq!(h.end().step(), 1);
    assert_eq!(h.end().snapshot().registers[0], V::I64(7));
    assert_eq!(h.end().output_len() as usize, MAX_OUTPUT);
    let h = e
        .run(
            &a,
            &Schedule::new(),
            HistoryLimits {
                max_boundaries: 0,
                ..HistoryLimits::default()
            },
        )
        .unwrap();
    assert_eq!(h.error, Some(Error::Limit));
    assert_eq!(h.end().step(), 0);
}
#[test]
fn seeded_final_patch_matches_reference_on_divergent_entries() {
    let src=".reg a i64\n.reg b i64\n.reg irrelevant i64\n.reg addr u64\n.reg ok bool\n.heap i64 8 0\n.channel x i64\nstore addr, a\nload b, addr\nadd a, a, b\nlt ok, a, b\nbr ok, end, emit\nemit:\nemit x, a\nend:\nhalt";
    let p = assembly::compile(src).unwrap();
    let r = Machine::new(p.clone(), vec![]).unwrap();
    let mut e = Engine::new(Vm::new(p, vec![]).unwrap(), config(Policy::Footprint)).unwrap();
    let a = e
        .vm()
        .initial(
            Some(vec![
                V::I64(5),
                V::I64(0),
                V::I64(0),
                V::U64(3),
                V::Bool(false),
            ]),
            BTreeMap::new(),
            7,
        )
        .unwrap();
    e.advance(&a, 7).unwrap();
    let mut seed = 17u64;
    for _ in 0..512 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        let b = e
            .vm()
            .intervene(
                &a,
                &[
                    (L::Register(2), V::I64(seed as i64)),
                    (L::Heap(4), V::I64((seed >> 32) as i64)),
                    (L::Register(1), V::I64(99)),
                ],
            )
            .unwrap();
        let span = e.advance(&b, 7).unwrap();
        assert!(span.reused());
        let t = r.run(b.snapshot()).unwrap();
        assert_eq!(span.end().snapshot(), *t.states.last().unwrap());
        for (i, (root, event)) in span.expand(e.vm()).unwrap().iter().enumerate() {
            assert_eq!(root.snapshot(), t.states[i + 1]);
            assert_eq!(*event, t.events[i]);
        }
    }
}

#[test]
fn divergent_paths_converge_without_exact_state_equality() {
    let src = ".reg c bool\n.reg a i64\n.reg irrelevant i64\n.heap i64 0 0\nbr c, left, right\nleft:\nconst irrelevant, 1\njmp join\nright:\nconst irrelevant, 2\njmp join\njoin:\nconst a, 7\nhalt";
    for policy in [Policy::Exact, Policy::Footprint] {
        let mut e = engine(src, vec![], config(policy));
        let mut a = e.vm().initial(None, BTreeMap::new(), 5).unwrap();
        let mut b = e
            .vm()
            .intervene(&a, &[(L::Register(0), V::Bool(true))])
            .unwrap();
        for _ in 0..3 {
            a = e.vm().step(&a).unwrap().0;
            b = e.vm().step(&b).unwrap().0;
        }
        assert_eq!(a.pc(), b.pc());
        assert_ne!(a.snapshot(), b.snapshot());
        assert!(!e.advance(&a, 2).unwrap().reused());
        let span = e.advance(&b, 2).unwrap();
        assert_eq!(span.reused(), policy == Policy::Footprint);
        assert_eq!(span.end().snapshot().registers[1], V::I64(7));
        assert_eq!(span.end().snapshot().registers[2], V::I64(1));
        assert_eq!(span.end().status(), Status::Halted);
    }
}

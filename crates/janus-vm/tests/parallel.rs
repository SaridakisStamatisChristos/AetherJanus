use janus_cert::{self as cert, Claim};
use janus_ir::{assembly, Value};
use janus_ref::{Location, Machine};
use janus_vm::{certificates, inverse::*, reuse};
use std::{collections::BTreeMap, sync::atomic::AtomicBool};

fn fixture(m: &Machine, root: &janus_ref::State, seed: u64) -> Problem {
    let domains = (0..4)
        .map(|i| Domain {
            step: 0,
            target: Location::Register(i),
            choices: vec![
                Choice::NoChange,
                Choice::Set {
                    value: Value::I64((seed.wrapping_add(u64::from(i)) % 5) as i64 - 2),
                    cost: u128::from(seed.wrapping_add(u64::from(i)) % 3),
                },
                Choice::Set {
                    value: Value::I64(10 + i64::from(i)),
                    cost: 2,
                },
            ],
        })
        .collect();
    Problem::new(
        m,
        root,
        Manifest {
            domains,
            ..Manifest::default()
        },
        SchemaLimits::default(),
    )
    .unwrap()
}
fn machine() -> (Machine, janus_ref::State) {
    let p=assembly::compile(".reg a i64\n.reg b i64\n.reg c i64\n.reg d i64\n.reg ok bool\n.heap i64 0 0\nadd a, a, b\nsub c, c, d\nlt ok, a, c\nassert ok\nhalt").unwrap();
    let m = Machine::new(p, vec![]).unwrap();
    let s = m.initial(None, BTreeMap::new(), 8).unwrap();
    (m, s)
}
#[test]
fn same_canonical_result_and_checked_proofs_across_workers() {
    let (m, s) = machine();
    for seed in 0..24 {
        let p = fixture(&m, &s, seed);
        let oracle = solve_reference(&p, SearchLimits::default()).unwrap();
        let best = solve(&p, reuse::Config::default(), SearchLimits::default()).unwrap();
        assert_eq!(oracle.witness, best.witness);
        assert_eq!(oracle.verdict, best.verdict);
        let b = certificates::inverse_binding(&p, &s, vec![]);
        for workers in [1, 2, 4] {
            for cfg in [None, Some(reuse::Config::default())] {
                let x = solve_parallel(
                    &p,
                    cfg,
                    SearchLimits::default(),
                    workers,
                    &AtomicBool::new(false),
                )
                .unwrap();
                assert_eq!(x.verdict, oracle.verdict);
                assert_eq!(x.witness, oracle.witness);
                assert_eq!(x.ledger, oracle.ledger);
                assert_eq!(x.stats.considered, 81);
                let bytes = certificates::write_inverse(Vec::new(), &p, &b, &x, false).unwrap();
                assert!(
                    matches!(cert::verify(bytes.as_slice(),cert::Limits::default(),Some(&b)),cert::Verdict::Verified(v) if matches!(v.claim,Claim::Optimal|Claim::Infeasible))
                );
            }
        }
    }
    println!("K3 seeded_problems=24 candidates_per_problem=81 worker_counts=1,2,4 backends=2");
}
#[test]
fn global_budget_and_cancellation_keep_partial_evidence() {
    let (m, s) = machine();
    let p = fixture(&m, &s, 3);
    let b = certificates::inverse_binding(&p, &s, vec![]);
    for workers in [1, 2, 4] {
        for n in [0, 1, 7, 30] {
            let limits = SearchLimits {
                max_candidates: n,
                ..SearchLimits::default()
            };
            let a = solve_reference(&p, limits).unwrap();
            let x = solve_parallel(&p, None, limits, workers, &AtomicBool::new(false)).unwrap();
            assert_eq!(a.ledger, x.ledger);
            assert_eq!(a.verdict, x.verdict);
            assert_eq!(a.witness, x.witness);
            assert_eq!(x.remaining_from_rank, Some(u128::from(n)));
            let bytes = certificates::write_inverse(Vec::new(), &p, &b, &x, false).unwrap();
            assert!(matches!(
                cert::verify(bytes.as_slice(), cert::Limits::default(), Some(&b)),
                cert::Verdict::Verified(_)
            ));
        }
        let x = solve_parallel(
            &p,
            None,
            SearchLimits::default(),
            workers,
            &AtomicBool::new(true),
        )
        .unwrap();
        assert_eq!(x.verdict, Verdict::Unknown);
        assert_eq!(x.remaining_from_rank, Some(0));
        assert!(x.stats.cancelled);
        assert!(x.ledger.is_empty());
    }
    assert!(solve_parallel(
        &p,
        None,
        SearchLimits::default(),
        0,
        &AtomicBool::new(false)
    )
    .is_err());
    assert!(solve_parallel(
        &p,
        None,
        SearchLimits::default(),
        65,
        &AtomicBool::new(false)
    )
    .is_err());
}
#[test]
fn parallel_batches_cross_window_boundary_and_preserve_rank_order() {
    let p = assembly::compile(".reg a i64\n.heap i64 0 0\nhalt").unwrap();
    let m = Machine::new(p, vec![]).unwrap();
    let s = m.initial(None, BTreeMap::new(), 1).unwrap();
    let mut choices = vec![Choice::NoChange];
    choices.extend((1..600).map(|i| Choice::Set {
        value: Value::I64(i),
        cost: 1,
    }));
    let p = Problem::new(
        &m,
        &s,
        Manifest {
            domains: vec![Domain {
                step: 0,
                target: Location::Register(0),
                choices,
            }],
            goal: vec![Expr::Bool(false)],
            ..Manifest::default()
        },
        SchemaLimits::default(),
    )
    .unwrap();
    let x = solve_parallel(
        &p,
        Some(reuse::Config::default()),
        SearchLimits::default(),
        4,
        &AtomicBool::new(false),
    )
    .unwrap();
    assert_eq!(x.verdict, Verdict::Infeasible);
    assert_eq!(x.stats.considered, 600);
    assert_eq!(x.stats.reuse.interpreted + x.stats.reuse.reused, 600);
    for (i, r) in x.ledger.iter().enumerate() {
        assert_eq!(r.bound.rank, i as u128);
    }
}

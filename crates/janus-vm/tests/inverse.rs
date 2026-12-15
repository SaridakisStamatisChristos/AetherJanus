use janus_ir::{assembly, Value as V};
use janus_ref::{Error, Fault, Item, Location as L, Machine, Status};
use janus_vm::{
    inverse::{
        self as inv, Choice, Cmp, Domain, Expr, Manifest, Outcome, Problem, RecordKind,
        SchemaError, SchemaLimits, SearchLimits, Verdict,
    },
    reuse::{Config, Policy},
};
use std::collections::BTreeMap;
fn machine(src: &str) -> Machine {
    Machine::new(assembly::compile(src).unwrap(), vec![]).unwrap()
}
fn set(v: i64, cost: u128) -> Choice {
    Choice::Set {
        value: V::I64(v),
        cost,
    }
}
fn domain(step: u64, reg: u32, values: &[(i64, u128)]) -> Domain {
    Domain {
        step,
        target: L::Register(reg),
        choices: std::iter::once(Choice::NoChange)
            .chain(values.iter().map(|&(v, c)| set(v, c)))
            .collect(),
    }
}
fn manifest(domains: Vec<Domain>, value: i64) -> Manifest {
    Manifest {
        domains,
        goal: vec![Expr::Output {
            index: 0,
            item: Some(Item {
                channel: 0,
                value: V::I64(value),
            }),
        }],
        ..Manifest::default()
    }
}
fn cfg() -> Config {
    Config {
        policy: Policy::Footprint,
        ..Config::default()
    }
}
fn agree(p: &Problem) -> (inv::Report, inv::Report) {
    let a = inv::solve_reference(p, SearchLimits::default()).unwrap();
    let b = inv::solve(p, cfg(), SearchLimits::default()).unwrap();
    assert_eq!(a.verdict, b.verdict);
    assert_eq!(a.witness, b.witness);
    assert_eq!(a.lower_bound, b.lower_bound);
    (a, b)
}
/// Independent flat coverage check for small domains; validate every claimed bound
/// and explicitly count every rank covered exactly once. Not a portable certificate verifier.
fn coverage(p: &Problem, r: &inv::Report) {
    let n = usize::try_from(p.cardinality()).unwrap();
    assert!(n <= 100_000);
    let mut counts = vec![0u8; n];
    for entry in &r.ledger {
        assert_eq!(entry.bound, p.bound(&entry.prefix).unwrap());
        if matches!(entry.kind, RecordKind::BoundPruned) {
            assert!(entry.bound > r.witness.as_ref().unwrap().key);
        } else {
            assert_eq!(entry.prefix.len(), p.manifest().domains.len());
        }
        for (i, c) in counts.iter_mut().enumerate() {
            if p.choices_at(i as u128).unwrap().starts_with(&entry.prefix) {
                *c += 1;
            }
        }
    }
    for pending in &r.pending {
        assert_eq!(pending.bound, p.bound(&pending.prefix).unwrap());
        for (i, c) in counts.iter_mut().enumerate() {
            if p.choices_at(i as u128)
                .unwrap()
                .starts_with(&pending.prefix)
            {
                *c += 1;
            }
        }
    }
    if let Some(rank) = r.remaining_from_rank {
        for c in &mut counts[rank as usize..] {
            *c += 1;
        }
    }
    assert!(counts.iter().all(|&x| x == 1));
}
#[test]
fn weighted_optimum_and_manifest_order_ties() {
    let m=machine(".reg a i64\n.reg b i64\n.reg c i64\n.heap i64 0 0\n.channel x i64\nadd c, a, b\nemit x, c\nhalt");
    let root = m.initial(None, BTreeMap::new(), 3).unwrap();
    let p = Problem::new(
        &m,
        &root,
        manifest(
            vec![
                domain(0, 0, &[(7, 1), (3, 2)]),
                domain(0, 1, &[(7, 1), (4, 2)]),
            ],
            7,
        ),
        SchemaLimits::default(),
    )
    .unwrap();
    let (a, b) = agree(&p);
    assert_eq!(a.verdict, Verdict::Optimal);
    let w = b.witness.as_ref().unwrap();
    assert_eq!(w.choices, vec![0, 1]);
    assert_eq!(w.key, inv::Key { cost: 1, rank: 1 });
    assert_eq!(w.reached, vec![0]);
    assert!(b.stats.pruned > 0);
    assert!(b.stats.considered < a.stats.considered);
    assert!(b.stats.reference_replay_steps > 0);
    coverage(&p, &a);
    coverage(&p, &b);
}
#[test]
fn explicit_zero_and_noop_edits_preserve_cost_and_reach() {
    let m = machine(".reg a i64\n.reg b i64\n.heap i64 0 0\nhalt");
    let root = m.initial(None, BTreeMap::new(), 1).unwrap();
    let p = Problem::new(
        &m,
        &root,
        Manifest {
            domains: vec![domain(0, 0, &[(0, 1), (2, 0)]), domain(0, 1, &[(5, 0)])],
            ..Manifest::default()
        },
        SchemaLimits::default(),
    )
    .unwrap();
    assert_eq!(p.bound(&[1, 0]).unwrap().cost, 1);
    let e = inv::evaluate_reference(&p, &[1, 0], 1).unwrap();
    assert!(matches!(e.outcome, Outcome::Goal { .. }));
    assert_eq!(e.reached, vec![0]);
    let (_, b) = agree(&p);
    assert_eq!(b.witness.as_ref().unwrap().choices, vec![0, 0]);
    coverage(&p, &b);
}
#[test]
fn infeasible_and_unreachable_edit_not_success() {
    let m = machine(".reg a i64\n.heap i64 0 0\n.channel x i64\nemit x, a\nhalt");
    let root = m.initial(None, BTreeMap::new(), 2).unwrap();
    let p = Problem::new(
        &m,
        &root,
        manifest(vec![domain(2, 0, &[(99, 1)])], 99),
        SchemaLimits::default(),
    )
    .unwrap();
    let (_, b) = agree(&p);
    assert_eq!(b.verdict, Verdict::Infeasible);
    assert_eq!(b.stats.pruned, 0);
    assert_eq!(
        inv::evaluate_reference(&p, &[1], 2).unwrap().outcome,
        Outcome::Unreachable { step: 2 }
    );
    coverage(&p, &b);
    let p = Problem::new(&m, &root, manifest(vec![], 0), SchemaLimits::default()).unwrap();
    assert_eq!(p.cardinality(), 1);
    assert_eq!(agree(&p).1.verdict, Verdict::Optimal);
}
#[test]
fn terminal_policy_requires_explicit_permission() {
    let m = machine(".reg a i64\n.reg b i64\n.heap i64 0 0\ndiv a, a, b\nhalt");
    let root = m.initial(None, BTreeMap::new(), 2).unwrap();
    let p = Problem::new(&m, &root, Manifest::default(), SchemaLimits::default()).unwrap();
    assert_eq!(agree(&p).1.verdict, Verdict::Infeasible);
    let fault = Status::Fault(Fault::DivideByZero);
    let p = Problem::new(
        &m,
        &root,
        Manifest {
            goal: vec![Expr::Status(fault)],
            allowed_status: vec![fault],
            ..Manifest::default()
        },
        SchemaLimits::default(),
    )
    .unwrap();
    assert_eq!(agree(&p).1.verdict, Verdict::Optimal);
    let mfest = Manifest {
        allowed_status: vec![Status::FuelExhausted],
        goal: vec![Expr::Fuel(Cmp::Eq, 0)],
        ..Manifest::default()
    };
    let root = m
        .initial(Some(vec![V::I64(2), V::I64(1)]), BTreeMap::new(), 1)
        .unwrap();
    let p = Problem::new(&m, &root, mfest, SchemaLimits::default()).unwrap();
    assert_eq!(agree(&p).1.verdict, Verdict::Optimal);
}
#[test]
fn resource_limits_and_unresolved_tie_are_sound() {
    let m = machine(".reg a i64\n.reg c bool\n.heap i64 0 0\nlt c, a, a\nassert c\nhalt");
    let root = m.initial(None, BTreeMap::new(), 3).unwrap();
    let p = Problem::new(
        &m,
        &root,
        Manifest {
            domains: vec![domain(0, 0, &[(1, 0), (2, 1)])],
            ..Manifest::default()
        },
        SchemaLimits::default(),
    )
    .unwrap();
    for lim in [
        SearchLimits {
            max_candidates: 0,
            ..SearchLimits::default()
        },
        SearchLimits {
            max_nodes: 0,
            ..SearchLimits::default()
        },
        SearchLimits {
            max_frontier: 1,
            ..SearchLimits::default()
        },
        SearchLimits {
            max_ledger: 0,
            ..SearchLimits::default()
        },
        SearchLimits {
            max_guest_steps: 1,
            ..SearchLimits::default()
        },
    ] {
        let r = inv::solve(&p, cfg(), lim).unwrap();
        assert_eq!(r.verdict, Verdict::Unknown);
        assert_eq!(r.lower_bound, Some(0));
        coverage(&p, &r);
    }
    let m=machine(".reg a i64\n.reg c bool\n.heap i64 0 0\n.channel x i64\nlt c, a, a\nbr c, fast, slow\nslow:\nnop\nfast:\nemit x, a\nhalt");
    let root = m.initial(None, BTreeMap::new(), 8).unwrap();
    let p = Problem::new(
        &m,
        &root,
        manifest(vec![domain(0, 0, &[(1, 1), (2, 2)])], 2),
        SchemaLimits::default(),
    )
    .unwrap();
    let r = inv::solve_reference(
        &p,
        SearchLimits {
            max_candidates: 2,
            ..SearchLimits::default()
        },
    )
    .unwrap();
    assert_eq!(r.verdict, Verdict::Unknown);
    coverage(&p, &r);
    let m = machine(".reg c bool\n.heap i64 0 0\nbr c, quick, slow\nslow:\nnop\nnop\nquick:\nhalt");
    let root = m.initial(None, BTreeMap::new(), 8).unwrap();
    let p = Problem::new(
        &m,
        &root,
        Manifest {
            domains: vec![Domain {
                step: 0,
                target: L::Register(0),
                choices: vec![
                    Choice::NoChange,
                    Choice::Set {
                        value: V::Bool(true),
                        cost: 0,
                    },
                ],
            }],
            ..Manifest::default()
        },
        SchemaLimits::default(),
    )
    .unwrap();
    for r in [
        inv::solve(
            &p,
            cfg(),
            SearchLimits {
                max_guest_steps: 2,
                ..SearchLimits::default()
            },
        )
        .unwrap(),
        inv::solve_reference(
            &p,
            SearchLimits {
                max_guest_steps: 2,
                ..SearchLimits::default()
            },
        )
        .unwrap(),
    ] {
        assert_eq!(r.verdict, Verdict::FeasibleNotProven);
        assert_eq!(r.witness.as_ref().unwrap().key.rank, 1);
        assert!(r.ledger.iter().any(|e| matches!(
            e.kind,
            RecordKind::Evaluated(Outcome::Unknown(Error::Limit))
        )));
        coverage(&p, &r);
    }
}
#[test]
fn typed_schema_overflow_rejection_and_bounded_expression() {
    let m = machine(".reg a i64\n.reg b i64\n.heap i64 2 0\nhalt");
    let root = m.initial(None, BTreeMap::new(), 1).unwrap();
    let bad = [
        Manifest {
            domains: vec![domain(0, 0, &[(1, u128::MAX)]), domain(0, 1, &[(2, 1)])],
            ..Manifest::default()
        },
        Manifest {
            domains: vec![domain(0, 0, &[(1, 1)]), domain(0, 0, &[(2, 1)])],
            ..Manifest::default()
        },
        Manifest {
            domains: vec![Domain {
                step: 0,
                target: L::Register(0),
                choices: vec![
                    Choice::NoChange,
                    Choice::Set {
                        value: V::Bool(true),
                        cost: 1,
                    },
                ],
            }],
            ..Manifest::default()
        },
        Manifest {
            domains: vec![Domain {
                step: 0,
                target: L::Cursor,
                choices: vec![Choice::NoChange],
            }],
            ..Manifest::default()
        },
        Manifest {
            goal: vec![Expr::Not],
            ..Manifest::default()
        },
        Manifest {
            goal: vec![Expr::Cell {
                location: L::Heap(2),
                cmp: Cmp::Eq,
                value: V::I64(0),
            }],
            ..Manifest::default()
        },
    ];
    for x in bad {
        assert!(Problem::new(&m, &root, x, SchemaLimits::default()).is_err());
    }
    let mut ds = Vec::new();
    for i in 0..128 {
        ds.push(domain(i, 0, &[(1, 1)]));
    }
    assert!(matches!(
        Problem::new(
            &m,
            &root,
            Manifest {
                domains: ds,
                ..Manifest::default()
            },
            SchemaLimits {
                max_domains: 128,
                ..SchemaLimits::default()
            }
        ),
        Err(SchemaError::Overflow)
    ));
    let p = Problem::new(
        &m,
        &root,
        Manifest {
            domains: vec![domain(0, 0, &[(4, 1)])],
            goal: vec![
                Expr::Cell {
                    location: L::Register(0),
                    cmp: Cmp::Ge,
                    value: V::I64(4),
                },
                Expr::Output {
                    index: 0,
                    item: None,
                },
                Expr::And,
                Expr::Bool(false),
                Expr::Or,
                Expr::Not,
                Expr::Not,
            ],
            ..Manifest::default()
        },
        SchemaLimits::default(),
    )
    .unwrap();
    assert_eq!(agree(&p).1.witness.unwrap().choices, vec![1]);
    assert!(p.choices_at(2).is_err());
}
#[test]
fn seeded_weighted_products_reference_agreement() {
    let m=machine(".reg a i64\n.reg b i64\n.reg c i64\n.reg t bool\n.heap i64 8 0\n.channel x i64\nadd c, a, b\nlt t, c, a\nbr t, neg, done\nneg:\nneg c, c\ndone:\nemit x, c\nhalt");
    let root = m.initial(None, BTreeMap::new(), 8).unwrap();
    let mut seed = 91u64;
    let mut next = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        seed
    };
    let mut candidates = 0;
    for _ in 0..256 {
        let d = vec![
            domain(
                0,
                0,
                &[(-3, (next() % 4) as u128), (2, (next() % 4) as u128)],
            ),
            domain(
                0,
                1,
                &[(-2, (next() % 4) as u128), (4, (next() % 4) as u128)],
            ),
            domain(3, 2, &[(7, (next() % 4) as u128)]),
        ];
        let goal = (next() % 15) as i64 - 7;
        let p = Problem::new(&m, &root, manifest(d, goal), SchemaLimits::default()).unwrap();
        let (a, b) = agree(&p);
        coverage(&p, &a);
        coverage(&p, &b);
        candidates += a.stats.considered;
    }
    assert_eq!(candidates, 4608);
    println!("H5 seeded_problems=256 reference_candidates={candidates}");
}
#[test]
fn reuse_accelerates_infeasible_enumeration() {
    let m=machine(".reg variant i64\n.reg a i64\n.heap i64 0 0\n.channel x i64\nconst a, 7\nadd a, a, a\nemit x, a\nhalt");
    let root = m.initial(None, BTreeMap::new(), 4).unwrap();
    let values = (1..128).map(|i| (i, 1)).collect::<Vec<_>>();
    let p = Problem::new(
        &m,
        &root,
        manifest(vec![domain(0, 0, &values)], 99),
        SchemaLimits::default(),
    )
    .unwrap();
    let a = inv::solve_reference(&p, SearchLimits::default()).unwrap();
    let b = inv::solve(&p, cfg(), SearchLimits::default()).unwrap();
    let exact = inv::solve(
        &p,
        Config {
            policy: Policy::Exact,
            ..cfg()
        },
        SearchLimits::default(),
    )
    .unwrap();
    assert_eq!(a.verdict, Verdict::Infeasible);
    assert_eq!(a.verdict, b.verdict);
    assert_eq!(a.verdict, exact.verdict);
    assert_eq!(b.stats.considered, 128);
    assert_eq!(b.stats.reuse.interpreted, 4);
    assert_eq!(b.stats.reuse.reused, 508);
    assert_eq!(exact.stats.reuse.reused, 0);
    coverage(&p, &b);
    println!(
        "H4 candidates=128 reference_steps=512 VFR_interpreted=4 VFR_reused=508 exact_reused=0"
    );
}

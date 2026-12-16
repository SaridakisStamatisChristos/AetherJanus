use janus_ir::{assembly, Value as V};
use janus_ref::{Item, Location as L, Machine, Status};
use janus_vm::{
    reuse::{Config, HistoryLimits, Policy},
    search::*,
};
use std::collections::BTreeMap;
fn problem(src: &str, domains: Vec<Domain>, goal: Goal, fuel: u64) -> Problem {
    let m = Machine::new(assembly::compile(src).unwrap(), vec![]).unwrap();
    let root = m.initial(None, BTreeMap::new(), fuel).unwrap();
    Problem::new(m, root, Manifest { domains, goal }, SchemaLimits::default()).unwrap()
}
fn set(v: i64, cost: u128) -> Choice {
    Choice::Set {
        value: V::I64(v),
        cost,
    }
}
fn domain(step: u64, reg: u32, choices: Vec<Choice>) -> Domain {
    Domain {
        step,
        target: L::Register(reg),
        choices,
    }
}
fn config() -> Config {
    Config {
        policy: Policy::Footprint,
        ..Config::default()
    }
}
fn compare(p: &Problem) {
    let a = exhaustive(p, Budget::default()).unwrap();
    let b = solve(p, Budget::default(), config()).unwrap();
    assert_eq!(a.verdict, b.verdict);
    assert_eq!(a.witness, b.witness);
    assert_eq!(a.lower_bound, b.lower_bound);
    assert_eq!(u128::from(b.considered) + b.pruned, p.cardinality());
    assert!(b.pending.is_empty());
    assert_eq!(b.unresolved, 0);
    if let Some(w) = b.witness {
        let replay = reference_replay(p, &w.choices, 1000000).unwrap();
        assert_eq!(replay.outcome, Outcome::Success);
        assert_eq!(replay.end, w.end);
    }
}
#[test]
fn specification_assertion_example_and_ties() {
    let p=problem(".reg a i64\n.reg b i64\n.reg c bool\n.heap i64 0 0\nconst a, 10\nconst b, 2\nlt c, a, b\nassert c\nhalt",vec![domain(2,1,vec![Choice::NoChange,set(3,1),set(11,1),set(12,1)])],Goal::default(),10);
    compare(&p);
    let b = solve(&p, Budget::default(), config()).unwrap();
    assert_eq!(b.verdict, Verdict::Optimal);
    let w = b.witness.unwrap();
    assert_eq!((w.cost, w.rank), (1, 2));
    assert_eq!(w.choices, vec![2]);
    assert_eq!(w.end.step, 5);
    assert_eq!(w.end.fuel, 5);
    assert_eq!(b.pruned, 1);
}
#[test]
fn explicit_same_value_edit_and_unreachable_are_distinct() {
    let p = problem(
        ".reg a i64\n.heap i64 0 0\nnop\nhalt",
        vec![
            domain(0, 0, vec![Choice::NoChange, set(0, 7)]),
            domain(2, 0, vec![Choice::NoChange, set(9, 1)]),
        ],
        Goal::default(),
        2,
    );
    let r = reference_replay(&p, &[1, 0], 2).unwrap();
    assert_eq!(r.outcome, Outcome::Success);
    assert_eq!(r.reached, vec![0]);
    assert_eq!(p.candidate(&[1, 0]).unwrap().0, 7);
    assert_eq!(
        reference_replay(&p, &[0, 1], 2).unwrap().outcome,
        Outcome::Unreachable(2)
    );
    compare(&p);
}
#[test]
fn weighted_zero_cost_and_manifest_order() {
    let p = problem(
        ".reg a i64\n.reg b i64\n.reg c bool\n.heap i64 0 0\nlt c, a, b\nassert c\nhalt",
        vec![
            domain(0, 0, vec![Choice::NoChange, set(-1, 4), set(-2, 0)]),
            domain(0, 1, vec![Choice::NoChange, set(1, 0), set(2, 0)]),
        ],
        Goal::default(),
        4,
    );
    compare(&p);
    let w = solve(&p, Budget::default(), config())
        .unwrap()
        .witness
        .unwrap();
    assert_eq!((w.cost, w.rank), (0, 1));
    assert_eq!(w.choices, vec![0, 1]);
}
#[test]
fn finite_infeasible_and_explicit_fault_goals() {
    let src = ".reg a i64\n.reg b i64\n.heap i64 0 0\ndiv a, a, b\nhalt";
    let p = problem(
        src,
        vec![domain(0, 0, vec![Choice::NoChange, set(2, 1)])],
        Goal::default(),
        2,
    );
    compare(&p);
    assert_eq!(
        solve(&p, Budget::default(), config()).unwrap().verdict,
        Verdict::Infeasible
    );
    let fault = Status::Fault(janus_ref::Fault::DivideByZero);
    let p = problem(
        src,
        vec![],
        Goal {
            allowed: vec![fault],
            predicate: Predicate::Status(fault),
        },
        2,
    );
    compare(&p);
    assert_eq!(
        solve(&p, Budget::default(), config())
            .unwrap()
            .witness
            .unwrap()
            .cost,
        0
    );
}
#[test]
fn interrupted_never_false_infeasible_or_optimal() {
    let p = problem(
        ".reg a i64\n.reg b i64\n.reg c bool\n.heap i64 0 0\nlt c, a, b\nassert c\nhalt",
        vec![domain(0, 1, vec![Choice::NoChange, set(1, 3), set(2, 1)])],
        Goal::default(),
        4,
    );
    for budget in [
        Budget {
            max_candidates: 0,
            ..Budget::default()
        },
        Budget {
            max_nodes: 0,
            ..Budget::default()
        },
        Budget {
            max_frontier: 1,
            ..Budget::default()
        },
        Budget {
            max_ledger: 0,
            ..Budget::default()
        },
        Budget {
            max_steps_per_candidate: 1,
            ..Budget::default()
        },
        Budget {
            max_reference_steps: 1,
            ..Budget::default()
        },
        Budget {
            history: HistoryLimits {
                max_boundaries: 0,
                ..HistoryLimits::default()
            },
            ..Budget::default()
        },
    ] {
        let r = solve(&p, budget, config()).unwrap();
        assert_eq!(r.verdict, Verdict::Unknown);
        assert!(r.lower_bound <= 1);
    }
    let a = exhaustive(
        &p,
        Budget {
            max_candidates: 2,
            ..Budget::default()
        },
    )
    .unwrap();
    assert_eq!(a.verdict, Verdict::FeasibleNotProven);
    assert_eq!(a.witness.unwrap().cost, 3);
    assert!(a.lower_bound <= 1);
    let b = solve(
        &p,
        Budget {
            max_candidates: 2,
            ..Budget::default()
        },
        config(),
    )
    .unwrap();
    assert_eq!(b.verdict, Verdict::Optimal);
    assert_eq!(b.witness.unwrap().cost, 1);
}
#[test]
fn manifest_validation_and_checked_rank() {
    let src = ".reg a i64\n.reg b i64\n.heap i64 8 0\nhalt";
    let make = |domains, limits| {
        let m = Machine::new(assembly::compile(src).unwrap(), vec![]).unwrap();
        let s = m.initial(None, BTreeMap::new(), 1).unwrap();
        Problem::new(
            m,
            s,
            Manifest {
                domains,
                goal: Goal::default(),
            },
            limits,
        )
    };
    for d in [
        vec![domain(0, 0, vec![set(0, 1)])],
        vec![domain(0, 0, vec![Choice::NoChange, Choice::NoChange])],
        vec![domain(0, 0, vec![Choice::NoChange, set(0, 1), set(0, 2)])],
        vec![domain(
            0,
            0,
            vec![
                Choice::NoChange,
                Choice::Set {
                    value: V::Bool(true),
                    cost: 1,
                },
            ],
        )],
        vec![domain(0, 9, vec![Choice::NoChange])],
        vec![
            domain(0, 0, vec![Choice::NoChange]),
            domain(0, 0, vec![Choice::NoChange]),
        ],
    ] {
        assert!(matches!(
            make(d, SchemaLimits::default()),
            Err(SearchError::Invalid)
        ));
    }
    assert!(matches!(
        make(
            vec![
                domain(0, 0, vec![Choice::NoChange, set(1, u128::MAX)]),
                domain(0, 1, vec![Choice::NoChange, set(1, 1)])
            ],
            SchemaLimits::default()
        ),
        Err(SearchError::Overflow)
    ));
    let many = (0..128)
        .map(|i| domain(i, 0, vec![Choice::NoChange, set(1, 1)]))
        .collect();
    assert!(matches!(
        make(
            many,
            SchemaLimits {
                max_cardinality: u128::MAX,
                ..SchemaLimits::default()
            }
        ),
        Err(SearchError::Overflow)
    ));
    let p = make(
        vec![
            domain(0, 0, vec![Choice::NoChange, set(1, 1), set(2, 2)]),
            domain(1, 0, vec![Choice::NoChange, set(3, 1)]),
        ],
        SchemaLimits::default(),
    )
    .unwrap();
    for rank in 0..p.cardinality() {
        assert_eq!(p.candidate(&p.choices_at(rank).unwrap()).unwrap().1, rank);
    }
    assert!(p.choices_at(p.cardinality()).is_err());
}
#[test]
fn reuse_across_candidates_even_when_infeasible() {
    let src =
        ".reg variant i64\n.reg a i64\n.heap i64 0 0\n.channel x i64\nconst a, 7\nemit x, a\nhalt";
    let mut choices = vec![Choice::NoChange];
    choices.extend((1..100).map(|i| set(i, 1)));
    let p = problem(
        src,
        vec![domain(0, 0, choices)],
        Goal {
            allowed: vec![Status::Halted],
            predicate: Predicate::Output {
                index: 0,
                item: Some(Item {
                    channel: 0,
                    value: V::I64(9),
                }),
            },
        },
        4,
    );
    compare(&p);
    let r = solve(&p, Budget::default(), config()).unwrap();
    assert_eq!(r.verdict, Verdict::Infeasible);
    assert_eq!(r.considered, 100);
    assert!(r.reuse.hits >= 99);
    assert_eq!(r.reuse.interpreted, 3);
    assert_eq!(r.reuse.reused, 297);
}
#[test]
fn seeded_mixed_domain_oracle_agreement() {
    let src=".reg a i64\n.reg b i64\n.reg c i64\n.reg addr u64\n.reg ok bool\n.heap i64 4 0\n.channel x i64\nstore addr, a\nload c, addr\nadd c, c, b\nlt ok, c, a\nbr ok, yes, no\nyes:\nemit x, c\nno:\nhalt";
    let mut seed = 0x5eedu64;
    let mut next = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        seed >> 32
    };
    let mut candidates = 0u128;
    for _ in 0..128 {
        let a = (next() % 7) as i64 - 3;
        let b = (next() % 7) as i64 - 3;
        let c = (next() % 7) as i64 - 3;
        let d = vec![
            domain(0, 0, vec![Choice::NoChange, set(a, u128::from(next() % 4))]),
            domain(2, 1, vec![Choice::NoChange, set(b, u128::from(next() % 4))]),
            Domain {
                step: 0,
                target: L::Register(3),
                choices: vec![
                    Choice::NoChange,
                    Choice::Set {
                        value: V::U64(next() % 6),
                        cost: 1,
                    },
                ],
            },
            domain(5, 2, vec![Choice::NoChange, set(c, 2)]),
        ];
        let goal = Goal {
            allowed: vec![Status::Halted],
            predicate: Predicate::Any(vec![
                Predicate::Output {
                    index: 0,
                    item: Some(Item {
                        channel: 0,
                        value: V::I64(c),
                    }),
                },
                Predicate::All(vec![
                    Predicate::Cell {
                        location: L::Register(2),
                        value: V::I64(a),
                    },
                    Predicate::Not(Box::new(Predicate::OutputLen(1))),
                ]),
            ]),
        };
        let p = problem(src, d, goal, 9);
        candidates += p.cardinality();
        compare(&p);
    }
    println!("H5 seeded_problems=128 exhaustive_candidates={candidates}");
    assert_eq!(candidates, 2048);
}

#[test]
fn unresolved_cheaper_candidate_blocks_optimality() {
    let p = problem(
        ".reg c bool\n.heap i64 0 0\nbr c, done, loop\nloop:\njmp loop\ndone:\nhalt",
        vec![Domain {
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
        Goal::default(),
        10,
    );
    for report in [
        exhaustive(
            &p,
            Budget {
                max_steps_per_candidate: 2,
                ..Budget::default()
            },
        )
        .unwrap(),
        solve(
            &p,
            Budget {
                max_steps_per_candidate: 2,
                ..Budget::default()
            },
            config(),
        )
        .unwrap(),
    ] {
        assert_eq!(report.verdict, Verdict::FeasibleNotProven);
        assert_eq!(report.lower_bound, 0);
        assert_eq!(report.witness.unwrap().cost, 1);
        assert_eq!(report.unresolved, 1);
    }
}
fn partition(p: &Problem, r: &Report) {
    let mut ranges = Vec::new();
    for entry in &r.ledger {
        match entry {
            Ledger::Leaf { rank, cost, .. } => {
                assert_eq!(p.candidate(&p.choices_at(*rank).unwrap()).unwrap().0, *cost);
                ranges.push((*rank, 1));
            }
            Ledger::Pruned {
                prefix,
                first_rank,
                count,
                lower_bound,
            } => {
                let mut first = prefix.clone();
                first.resize(p.manifest().domains.len(), 0);
                let (c, rank, _) = p.candidate(&first).unwrap();
                assert_eq!(rank, *first_rank);
                assert_eq!(c, *lower_bound);
                let expected = p.manifest().domains[prefix.len()..]
                    .iter()
                    .map(|d| d.choices.len() as u128)
                    .product::<u128>();
                assert_eq!(expected, *count);
                assert!(
                    (*lower_bound, *first_rank)
                        >= (
                            r.witness.as_ref().unwrap().cost,
                            r.witness.as_ref().unwrap().rank
                        )
                );
                ranges.push((*first_rank, *count));
            }
        }
    }
    for n in &r.pending {
        let mut first = n.prefix.clone();
        first.resize(p.manifest().domains.len(), 0);
        let (c, rank, _) = p.candidate(&first).unwrap();
        assert_eq!((c, rank), (n.lower_bound, n.first_rank));
        let expected = p.manifest().domains[n.prefix.len()..]
            .iter()
            .map(|d| d.choices.len() as u128)
            .product::<u128>();
        assert_eq!(expected, n.count);
        ranges.push((n.first_rank, n.count));
    }
    if let Some(tail) = r.unexplored_tail {
        ranges.push(tail);
    }
    ranges.sort_unstable();
    let mut end = 0;
    for (first, count) in ranges {
        assert_eq!(first, end);
        end += count;
    }
    assert_eq!(end, p.cardinality());
}
#[test]
fn explicit_partition_covers_every_rank_under_all_budgets() {
    let p = problem(
        ".reg a i64\n.reg b i64\n.reg c bool\n.heap i64 0 0\nlt c, a, b\nassert c\nhalt",
        vec![
            domain(0, 0, vec![Choice::NoChange, set(2, 1), set(-1, 4)]),
            domain(0, 1, vec![Choice::NoChange, set(1, 2), set(3, 0)]),
        ],
        Goal::default(),
        4,
    );
    for n in 0..15 {
        let budget = Budget {
            max_candidates: n,
            max_nodes: n,
            max_ledger: n as usize,
            max_frontier: (n as usize).max(1),
            ..Budget::default()
        };
        partition(&p, &solve(&p, budget, config()).unwrap());
        partition(&p, &exhaustive(&p, budget).unwrap());
    }
    partition(&p, &solve(&p, Budget::default(), config()).unwrap());
}

#[test]
fn parallel_inverse_api_agrees_on_shared_semantics() {
    use janus_vm::inverse as inv;
    let src = ".reg a i64\n.reg b i64\n.reg c bool\n.heap i64 0 0\nlt c, a, b\nassert c\nhalt";
    let p = problem(
        src,
        vec![
            domain(0, 0, vec![Choice::NoChange, set(2, 1), set(-1, 4)]),
            domain(0, 1, vec![Choice::NoChange, set(1, 2), set(3, 0)]),
        ],
        Goal::default(),
        4,
    );
    let domains = p
        .manifest()
        .domains
        .iter()
        .map(|d| inv::Domain {
            step: d.step,
            target: d.target,
            choices: d
                .choices
                .iter()
                .map(|c| match c.clone() {
                    Choice::NoChange => inv::Choice::NoChange,
                    Choice::Set { value, cost } => inv::Choice::Set { value, cost },
                })
                .collect(),
        })
        .collect();
    let other = inv::Problem::new(
        p.machine(),
        p.root(),
        inv::Manifest {
            domains,
            ..inv::Manifest::default()
        },
        inv::SchemaLimits::default(),
    )
    .unwrap();
    let a = solve(&p, Budget::default(), config()).unwrap();
    let b = inv::solve(&other, config(), inv::SearchLimits::default()).unwrap();
    let aw = a.witness.unwrap();
    let bw = b.witness.unwrap();
    assert_eq!(a.verdict, Verdict::Optimal);
    assert_eq!(b.verdict, inv::Verdict::Optimal);
    assert_eq!((aw.cost, aw.rank), (bw.key.cost, bw.key.rank));
    assert_eq!(aw.choices, bw.choices);
    assert_eq!(aw.end.digest(), bw.digest);
    assert_eq!(aw.reached, bw.reached);
}

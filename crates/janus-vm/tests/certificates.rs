use janus_cert::{self as cert, Claim, Limits, Verdict};
use janus_ir::{assembly, Value as V};
use janus_ref::{Location, Machine};
use janus_vm::{certificates as c, inverse as inv, reuse::Config, search};
use std::collections::BTreeMap;
#[test]
fn both_producers_and_partial_partitions() {
    let p = assembly::compile(
        ".reg a i64\n.reg b i64\n.reg c bool\n.heap i64 0 0\nlt c, a, b\nassert c\nhalt",
    )
    .unwrap();
    let m = Machine::new(p.clone(), vec![]).unwrap();
    let root = m.initial(None, BTreeMap::new(), 5).unwrap();
    let d = inv::Domain {
        step: 0,
        target: Location::Register(1),
        choices: vec![
            inv::Choice::NoChange,
            inv::Choice::Set {
                value: V::I64(2),
                cost: 1,
            },
            inv::Choice::Set {
                value: V::I64(3),
                cost: 2,
            },
        ],
    };
    let ip = inv::Problem::new(
        &m,
        &root,
        inv::Manifest {
            domains: vec![d],
            ..inv::Manifest::default()
        },
        inv::SchemaLimits::default(),
    )
    .unwrap();
    let b = c::inverse_binding(&ip, &root, vec![]);
    let full = inv::solve(&ip, Config::default(), inv::SearchLimits::default()).unwrap();
    let bytes = c::write_inverse(Vec::new(), &ip, &b, &full, false).unwrap();
    assert!(
        matches!(cert::verify(bytes.as_slice(),Limits::default(),Some(&b)),Verdict::Verified(v) if v.claim==Claim::Optimal)
    );
    for n in 0..3 {
        let r = inv::solve_reference(
            &ip,
            inv::SearchLimits {
                max_candidates: n,
                ..inv::SearchLimits::default()
            },
        )
        .unwrap();
        let bytes = c::write_inverse(Vec::new(), &ip, &b, &r, false).unwrap();
        assert!(matches!(
            cert::verify(bytes.as_slice(), Limits::default(), Some(&b)),
            Verdict::Verified(_)
        ));
    }
    let sp = search::Problem::new(
        m,
        root.clone(),
        search::Manifest {
            domains: vec![search::Domain {
                step: 0,
                target: Location::Register(1),
                choices: vec![
                    search::Choice::NoChange,
                    search::Choice::Set {
                        value: V::I64(2),
                        cost: 1,
                    },
                    search::Choice::Set {
                        value: V::I64(3),
                        cost: 2,
                    },
                ],
            }],
            goal: search::Goal::default(),
        },
        search::SchemaLimits::default(),
    )
    .unwrap();
    let b = c::search_binding(&sp, &root, vec![]);
    let r = search::solve(&sp, search::Budget::default(), Config::default()).unwrap();
    let bytes = c::write_search(Vec::new(), &sp, &b, &r, false).unwrap();
    assert!(
        matches!(cert::verify(bytes.as_slice(),Limits::default(),Some(&b)),Verdict::Verified(v) if v.claim==Claim::Optimal)
    );
    for n in 0..3 {
        let r = search::exhaustive(
            &sp,
            search::Budget {
                max_candidates: n,
                ..search::Budget::default()
            },
        )
        .unwrap();
        let bytes = c::write_search(Vec::new(), &sp, &b, &r, false).unwrap();
        assert!(matches!(
            cert::verify(bytes.as_slice(), Limits::default(), Some(&b)),
            Verdict::Verified(_)
        ));
    }
}

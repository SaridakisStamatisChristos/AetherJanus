use janus_ir::{assembly, Value as V};
use janus_ref::{Item, Location, Machine, Status};
use janus_vm::{inverse as a, reuse::Config, search as b};
use std::collections::BTreeMap;

#[test]
fn independent_search_crosscheck() {
    let source = ".reg x i64\n.reg y i64\n.reg z i64\n.heap i64 0 0\n.channel out i64\nadd z, x, y\nemit out, z\nhalt";
    let p = assembly::compile(source).unwrap();
    let mut seed = 0x1234abcd_u64;
    let mut next = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        seed >> 32
    };
    for _ in 0..256 {
        let v = V::I64((next() % 9) as i64 - 4);
        let mut ad = Vec::new();
        let mut bd = Vec::new();
        for r in 0..2 {
            let target = Location::Register(r);
            let options = [
                (V::I64(-2), u128::from(next() % 4)),
                (V::I64(3), u128::from(next() % 4)),
            ];
            ad.push(a::Domain {
                step: 0,
                target,
                choices: std::iter::once(a::Choice::NoChange)
                    .chain(
                        options
                            .iter()
                            .map(|&(value, cost)| a::Choice::Set { value, cost }),
                    )
                    .collect(),
            });
            bd.push(b::Domain {
                step: 0,
                target,
                choices: std::iter::once(b::Choice::NoChange)
                    .chain(
                        options
                            .iter()
                            .map(|&(value, cost)| b::Choice::Set { value, cost }),
                    )
                    .collect(),
            });
        }
        let m = Machine::new(p.clone(), vec![]).unwrap();
        let root = m.initial(None, BTreeMap::new(), 3).unwrap();
        let item = Some(Item {
            channel: 0,
            value: v,
        });
        let pa = a::Problem::new(
            &m,
            &root,
            a::Manifest {
                domains: ad,
                goal: vec![a::Expr::Output { index: 0, item }],
                allowed_status: vec![Status::Halted],
            },
            a::SchemaLimits::default(),
        )
        .unwrap();
        let pb = b::Problem::new(
            m,
            root,
            b::Manifest {
                domains: bd,
                goal: b::Goal {
                    allowed: vec![Status::Halted],
                    predicate: b::Predicate::Output { index: 0, item },
                },
            },
            b::SchemaLimits::default(),
        )
        .unwrap();
        let x = a::solve(&pa, Config::default(), a::SearchLimits::default()).unwrap();
        let y = b::solve(&pb, b::Budget::default(), Config::default()).unwrap();
        assert_eq!(format!("{:?}", x.verdict), format!("{:?}", y.verdict));
        assert_eq!(
            x.witness
                .as_ref()
                .map(|w| (&w.choices, w.key.cost, w.key.rank, w.digest)),
            y.witness
                .as_ref()
                .map(|w| (&w.choices, w.cost, w.rank, w.end.digest()))
        );
    }
    println!("H crosscheck: 256 manifests, 2304 product assignments");
}

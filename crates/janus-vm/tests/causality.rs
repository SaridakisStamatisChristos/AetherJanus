use janus_ir::{assembly, Value as V};
use janus_ref::{Error, Fault, Item, Location as L, Machine, Status};
use janus_vm::{
    causality::{
        self as c, EdgeKind, Finding, Graph, Kind, Limits, Observation, Observed, Timeline,
    },
    reuse::{Config, Engine, HistoryLimits, Schedule},
    Vm,
};
use std::collections::BTreeMap;

fn machine(src: &str, tape: Vec<Item>) -> Machine {
    Machine::new(assembly::compile(src).unwrap(), tape).unwrap()
}
fn kinds(g: &Graph, s: &c::Slice) -> Vec<Kind> {
    s.nodes
        .iter()
        .map(|n| g.nodes()[n.0].kind.clone())
        .collect()
}
#[test]
fn reaching_definitions_noop_and_edits() {
    let m = machine(".reg a i64\n.reg b i64\n.reg dead i64\n.heap i64 0 0\nconst a, 7\nmov b, a\nconst a, 7\nhalt", vec![]);
    let root = m.initial(None, BTreeMap::new(), 8).unwrap();
    let t = c::replay(
        &m,
        &root,
        &Schedule::from([(1, vec![(L::Register(0), V::I64(9))])]),
        Limits::default(),
    )
    .unwrap();
    let mut g = Graph::build(&t, Limits::default()).unwrap();
    let slice = g.explain(Observation::Cell(L::Register(1))).unwrap();
    let k = kinds(&g, &slice);
    assert!(k.contains(&Kind::EditVersion(L::Register(0), V::I64(9))));
    assert!(k.contains(&Kind::Version(L::Register(1), V::I64(9))));
    assert!(!k.contains(&Kind::Version(L::Register(0), V::I64(7))));
    assert!(!k
        .iter()
        .any(|k| matches!(k, Kind::Initial(L::Register(2), _))));
    let g2 = Graph::build(
        &c::replay(&m, &root, &Schedule::new(), Limits::default()).unwrap(),
        Limits::default(),
    )
    .unwrap();
    assert_eq!(
        g2.nodes()
            .iter()
            .filter(|n| n.kind == Kind::Version(L::Register(0), V::I64(7)))
            .count(),
        2
    );
    assert!(g
        .nodes()
        .iter()
        .enumerate()
        .all(|(i, n)| n.dependencies.iter().all(|(_, d)| d.0 < i)));
}
#[test]
fn address_tape_control_and_output_order() {
    let src = ".reg a i64\n.reg addr u64\n.reg c bool\n.heap i64 8 0\n.channel x i64\nread a, x\nstore addr, a\nload a, addr\nbr c, emit, done\nemit:\nemit x, a\nemit x, a\ndone:\nhalt";
    let m = machine(
        src,
        vec![Item {
            channel: 0,
            value: V::I64(17),
        }],
    );
    let root = m
        .initial(
            Some(vec![V::I64(0), V::U64(3), V::Bool(true)]),
            BTreeMap::new(),
            12,
        )
        .unwrap();
    let t = c::replay(&m, &root, &Schedule::new(), Limits::default()).unwrap();
    let mut g = Graph::build(&t, Limits::default()).unwrap();
    let s = g.explain(Observation::Output(1)).unwrap();
    let k = kinds(&g, &s);
    assert!(k.contains(&Kind::Initial(L::Register(1), V::U64(3))));
    assert!(k.contains(&Kind::Initial(L::Register(2), V::Bool(true))));
    assert!(k.contains(&Kind::Tape(
        0,
        Some(Item {
            channel: 0,
            value: V::I64(17)
        })
    )));
    assert!(k.contains(&Kind::Version(L::Heap(3), V::I64(17))));
    assert!(k.contains(&Kind::Output(
        0,
        Item {
            channel: 0,
            value: V::I64(17)
        }
    )));
    for edge in [
        EdgeKind::Address,
        EdgeKind::Tape,
        EdgeKind::Control,
        EdgeKind::Ordering,
    ] {
        assert!(s.edges.iter().any(|(_, k, _)| *k == edge));
    }
    let missing = g.explain(Observation::Output(2)).unwrap();
    assert!(kinds(&g, &missing).contains(&Kind::Terminal(Status::Halted)));
    assert!(g.explain(Observation::Cell(L::Heap(8))).is_err());
}
#[test]
fn terminal_fault_and_default_heap_origins() {
    let m = machine(
        ".reg a i64\n.reg addr u64\n.heap i64 8 0\n.channel x i64\nload a, addr\nread a, x\nhalt",
        vec![],
    );
    let root = m
        .initial(Some(vec![V::I64(0), V::U64(4)]), BTreeMap::new(), 5)
        .unwrap();
    let t = c::replay(&m, &root, &Schedule::new(), Limits::default()).unwrap();
    assert_eq!(t.end().status, Status::Fault(Fault::TapeExhausted));
    let mut g = Graph::build(&t, Limits::default()).unwrap();
    let slice = g.explain(Observation::Status).unwrap();
    let k = kinds(&g, &slice);
    assert!(k.contains(&Kind::Tape(0, None)));
    assert!(k.contains(&Kind::Initial(L::Heap(4), V::I64(0))));
    assert!(k.contains(&Kind::InitialFuel(5)));
    let slice = g.explain(Observation::Cell(L::Heap(7))).unwrap();
    assert!(kinds(&g, &slice).contains(&Kind::Initial(L::Heap(7), V::I64(0))));
}
#[test]
fn compare_exact_prefix_and_control_divergence() {
    let m=machine(".reg c bool\n.reg a i64\n.heap i64 0 0\n.channel x i64\nnop\nbr c, yes, no\nyes:\nconst a, 7\nemit x, a\nhalt\nno:\nhalt",vec![]);
    let root = m.initial(None, BTreeMap::new(), 8).unwrap();
    let a = c::replay(&m, &root, &Schedule::new(), Limits::default()).unwrap();
    let b = c::replay(
        &m,
        &root,
        &Schedule::from([(1, vec![(L::Register(0), V::Bool(true))])]),
        Limits::default(),
    )
    .unwrap();
    let cmp = c::compare(&a, &b).unwrap();
    assert_eq!(cmp.common_prefix, 1);
    assert_eq!(cmp.first_divergence, Some(1));
    assert!(cmp.same_root);
    assert_eq!(
        cmp.output,
        vec![(
            0,
            None,
            Some(Item {
                channel: 0,
                value: V::I64(7)
            })
        )]
    );
    assert!(cmp
        .cells
        .iter()
        .any(|x| x.location == L::Register(1) && x.right == V::I64(7)));
    assert_eq!(c::compare(&a, &a).unwrap().first_divergence, None);
}
#[test]
fn necessity_is_conditional_not_slice_membership() {
    let m=machine(".reg a i64\n.reg c bool\n.reg out i64\n.heap i64 0 0\n.channel x i64\nconst out, 0\nbr c, yes, no\nyes:\nmov out, a\nno:\nemit x, out\nhalt",vec![]);
    let root = m.initial(None, BTreeMap::new(), 8).unwrap();
    let base = Schedule::new();
    let irrelevant = Schedule::from([(0, vec![(L::Register(0), V::I64(9))])]);
    let alternative = Schedule::from([(
        0,
        vec![(L::Register(0), V::I64(9)), (L::Register(1), V::Bool(true))],
    )]);
    let o = Observation::Output(0);
    let unchanged = c::necessity(&m, &root, &base, &irrelevant, o, Limits::default()).unwrap();
    assert_eq!(unchanged.finding, Finding::Unchanged);
    let changed = c::necessity(&m, &root, &base, &alternative, o, Limits::default()).unwrap();
    assert_eq!(changed.finding, Finding::Changed);
    assert_eq!(
        c::sufficiency(
            &m,
            &root,
            &alternative,
            o,
            Observed::Output(Some(Item {
                channel: 0,
                value: V::I64(9)
            })),
            Limits::default()
        )
        .unwrap()
        .finding,
        Finding::Satisfied
    );
    assert_eq!(
        c::sufficiency(
            &m,
            &root,
            &base,
            o,
            Observed::Output(Some(Item {
                channel: 0,
                value: V::I64(9)
            })),
            Limits::default()
        )
        .unwrap()
        .finding,
        Finding::NotSatisfied
    );
    let limited = c::necessity(
        &m,
        &root,
        &base,
        &alternative,
        o,
        Limits {
            max_events: 1,
            ..Limits::default()
        },
    )
    .unwrap();
    assert_eq!(limited.finding, Finding::Unknown);
    assert_eq!(limited.error, Some(Error::Limit));
    let unreachable = c::sufficiency(
        &m,
        &root,
        &Schedule::from([(8, vec![(L::Register(0), V::I64(9))])]),
        o,
        Observed::Output(None),
        Limits::default(),
    )
    .unwrap();
    assert_eq!(unreachable.finding, Finding::Unknown);
    assert_eq!(unreachable.unreachable, Some(8));
}
#[test]
fn reference_and_compact_graph_agree_and_tamper_fails() {
    let p = assembly::compile(
        ".reg a i64\n.reg b i64\n.heap i64 0 0\n.channel x i64\nmov b, a\nemit x, b\nhalt",
    )
    .unwrap();
    let m = Machine::new(p.clone(), vec![]).unwrap();
    let root = m.initial(None, BTreeMap::new(), 5).unwrap();
    let trace = m.run(root.clone()).unwrap();
    let mut corrupted = trace.clone();
    corrupted.events[0].reads.clear();
    assert!(matches!(
        Timeline::from_trace(&m, &corrupted, Limits::default()),
        Err(Error::Invariant)
    ));
    let mut e = Engine::new(Vm::new(p, vec![]).unwrap(), Config::default()).unwrap();
    let r = e.vm().import(&root).unwrap();
    e.run(&r, &Schedule::new(), HistoryLimits::default())
        .unwrap();
    let h = e
        .run(&r, &Schedule::new(), HistoryLimits::default())
        .unwrap();
    assert!(e.stats().hits > 0);
    let a = Timeline::from_trace(&m, &trace, Limits::default()).unwrap();
    let b = Timeline::from_compact(e.vm(), &h, Limits::default()).unwrap();
    assert_eq!(c::compare(&a, &b).unwrap().first_divergence, None);
    assert_eq!(
        Graph::build(&a, Limits::default()).unwrap().nodes(),
        Graph::build(&b, Limits::default()).unwrap().nodes()
    );
    assert!(matches!(
        Graph::build(
            &a,
            Limits {
                max_nodes: 1,
                ..Limits::default()
            }
        ),
        Err(Error::Limit)
    ));
}
#[test]
fn seeded_interventions_reference_compact_graph_equality() {
    let p=assembly::compile(".reg a i64\n.reg b i64\n.reg u u64\n.reg c bool\n.heap i64 8 0\n.channel x i64\nstore u, a\nload b, u\nlt c, a, b\nbr c, done, emit\nemit:\nemit x, b\ndone:\nhalt").unwrap();
    let m = Machine::new(p.clone(), vec![]).unwrap();
    let root = m.initial(None, BTreeMap::new(), 8).unwrap();
    let mut e = Engine::new(Vm::new(p, vec![]).unwrap(), Config::default()).unwrap();
    let r = e.vm().import(&root).unwrap();
    let mut seed = 42u64;
    for _ in 0..256 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        let schedule = Schedule::from([
            (
                0,
                vec![
                    (L::Register(0), V::I64(seed as i64)),
                    (L::Register(2), V::U64((seed >> 32) % 10)),
                ],
            ),
            (2, vec![(L::Register(1), V::I64((seed >> 32) as i64))]),
        ]);
        let a = c::replay(&m, &root, &schedule, Limits::default()).unwrap();
        let h = e.run(&r, &schedule, HistoryLimits::default()).unwrap();
        let b = Timeline::from_compact(e.vm(), &h, Limits::default()).unwrap();
        assert_eq!(a.end(), b.end());
        assert_eq!(a.entries(), b.entries());
        assert_eq!(a.unreachable, b.unreachable);
        assert_eq!(
            Graph::build(&a, Limits::default()).unwrap().nodes(),
            Graph::build(&b, Limits::default()).unwrap().nodes()
        );
    }
}

#[test]
fn actual_ancestry_and_all_history_backends() {
    use janus_history::{persistent::PersistentHistory, Edit, History, Target};
    let p =
        assembly::compile(".reg a i64\n.reg b i64\n.heap i64 0 0\nnop\nmov b, a\nhalt").unwrap();
    let m = Machine::new(p.clone(), vec![]).unwrap();
    let root = m.initial(None, BTreeMap::new(), 5).unwrap();
    let schedule = Schedule::from([(1, vec![(L::Register(0), V::I64(19))])]);
    let expected = c::replay(&m, &root, &schedule, Limits::default()).unwrap();
    let edit = Edit {
        target: Target::Register(0),
        value: V::I64(19),
    };
    let mut d = History::new(
        Machine::new(p.clone(), vec![]).unwrap(),
        None,
        BTreeMap::new(),
        5,
        janus_history::Limits::default(),
    )
    .unwrap();
    let a = d.root_branch();
    let shared = d.step(a).unwrap();
    let b = d.fork(a, shared).unwrap();
    d.intervene(b, std::slice::from_ref(&edit)).unwrap();
    d.step(b).unwrap();
    d.step(b).unwrap();
    d.step(a).unwrap();
    d.step(a).unwrap();
    assert_eq!(d.common_ancestor(a, b).unwrap(), Some(shared));
    let dt = Timeline::from_delta(&m, &d, b, Limits::default()).unwrap();
    assert_eq!(dt.end(), expected.end());
    assert_eq!(dt.entries(), expected.entries());
    let mut h = PersistentHistory::new(
        Machine::new(p, vec![]).unwrap(),
        None,
        BTreeMap::new(),
        5,
        janus_history::Limits::default(),
    )
    .unwrap();
    let a = h.root_branch();
    let shared = h.step(a).unwrap();
    let b = h.fork(a, shared).unwrap();
    h.intervene(b, &[edit]).unwrap();
    h.step(b).unwrap();
    h.step(b).unwrap();
    h.step(a).unwrap();
    h.step(a).unwrap();
    assert_eq!(h.common_ancestor(a, b).unwrap(), Some(shared));
    let pt = Timeline::from_persistent(&m, &h, b, Limits::default()).unwrap();
    assert_eq!(pt.end(), expected.end());
    assert_eq!(pt.entries(), expected.entries());
    assert_eq!(
        Graph::build(&dt, Limits::default()).unwrap().nodes(),
        Graph::build(&pt, Limits::default()).unwrap().nodes()
    );
}

#[test]
fn different_tapes_and_root_budget_are_not_misclassified() {
    let src = ".reg a i64\n.heap i64 0 0\n.channel x i64\nread a, x\nemit x, a\nhalt";
    let a = machine(
        src,
        vec![Item {
            channel: 0,
            value: V::I64(1),
        }],
    );
    let b = machine(
        src,
        vec![Item {
            channel: 0,
            value: V::I64(2),
        }],
    );
    let ar = a.initial(None, BTreeMap::new(), 3).unwrap();
    let br = b.initial(None, BTreeMap::new(), 3).unwrap();
    let at = c::replay(&a, &ar, &Schedule::new(), Limits::default()).unwrap();
    let bt = c::replay(&b, &br, &Schedule::new(), Limits::default()).unwrap();
    let cmp = c::compare(&at, &bt).unwrap();
    assert!(!cmp.same_context);
    assert!(!cmp.same_root);
    assert_eq!(cmp.common_prefix, 0);
    assert_eq!(
        cmp.output,
        vec![(
            0,
            Some(Item {
                channel: 0,
                value: V::I64(1)
            }),
            Some(Item {
                channel: 0,
                value: V::I64(2)
            })
        )]
    );
    let trial = c::necessity(
        &a,
        &ar,
        &Schedule::new(),
        &Schedule::new(),
        Observation::Status,
        Limits {
            max_bytes: 0,
            ..Limits::default()
        },
    )
    .unwrap();
    assert_eq!(trial.finding, Finding::Unknown);
    assert_eq!(trial.baseline_error, Some(Error::Limit));
    assert_eq!(trial.error, Some(Error::Limit));
}

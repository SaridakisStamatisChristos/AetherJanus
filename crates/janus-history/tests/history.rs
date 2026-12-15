use janus_history::{Edit, Error, History, HistoryEvent, Limits, Schedule, Selector, Target};
use janus_ir::{assembly, Value};
use janus_ref::{Item, Machine, Status};
use std::collections::BTreeMap;
fn machine(src: &str, tape: Vec<Item>) -> Machine {
    Machine::new(assembly::compile(src).unwrap(), tape).unwrap()
}
fn limits() -> Limits {
    Limits {
        checkpoint_period: 2,
        ..Limits::default()
    }
}
const ASSERT:&str=".reg a i64\n.reg b i64\n.reg c bool\n.heap i64 8 0\nconst a, 10\nconst b, 2\nlt c, a, b\nassert c\nhalt";
fn edit(i: u32, v: i64) -> Edit {
    Edit {
        target: Target::Register(i),
        value: Value::I64(v),
    }
}
#[test]
fn counterfactual_assertion() {
    let mut h = History::new(machine(ASSERT, vec![]), None, BTreeMap::new(), 10, limits()).unwrap();
    let main = h.root_branch();
    let result = h.run(main, &Schedule::new()).unwrap();
    assert_eq!(result.status, Status::AssertFailed);
    let anchor = h.seek_step(main, 2, Selector::Unique).unwrap();
    let alt = h.fork(main, anchor).unwrap();
    let patched = h.intervene(alt, &[edit(1, 11)]).unwrap();
    assert_ne!(patched, anchor);
    assert_eq!(h.seek_step(alt, 2, Selector::Unique), Err(Error::Ambiguous));
    assert_eq!(
        h.seek_step(alt, 2, Selector::BeforeIntervention),
        Ok(anchor)
    );
    assert_eq!(
        h.seek_step(alt, 2, Selector::AfterIntervention),
        Ok(patched)
    );
    let end = h.run(alt, &Schedule::new()).unwrap();
    assert_eq!(end.status, Status::Halted);
    let s = h.seek(alt, end.head).unwrap();
    assert_eq!((s.step, s.fuel), (5, 5));
    assert_eq!(h.head(main).unwrap(), result.head);
    assert_eq!(h.seek(main, anchor).unwrap().registers[1], Value::I64(2));
    assert_eq!(h.seek(main, patched), Err(Error::NotAncestor));
}
#[test]
fn every_boundary_roundtrips_with_output_and_heap() {
    let src=".reg a u64\n.reg v i64\n.heap i64 8 0\n.channel x i64\nconst a, 3\nread v, x\nstore a, v\nemit x, v\nconst v, 0\nstore a, v\nhalt";
    let tape = vec![Item {
        channel: 0,
        value: Value::I64(9),
    }];
    let oracle = machine(src, tape.clone());
    let expected = oracle
        .run(oracle.initial(None, BTreeMap::new(), 9).unwrap())
        .unwrap();
    let mut h = History::new(machine(src, tape), None, BTreeMap::new(), 9, limits()).unwrap();
    let b = h.root_branch();
    h.run(b, &Schedule::new()).unwrap();
    let ids = h.ancestry(b).unwrap();
    assert_eq!(ids.len(), expected.states.len());
    for (i, &id) in ids.iter().enumerate() {
        let actual = h.seek(b, id).unwrap();
        assert_eq!(actual, expected.states[i]);
        if i > 0 {
            assert_eq!(
                h.event(id).unwrap(),
                Some(&HistoryEvent::Guest(expected.events[i - 1].clone()))
            );
            let (parent, old) = h.undo(id, &actual).unwrap();
            assert_eq!(parent, ids[i - 1]);
            assert_eq!(old, expected.states[i - 1]);
            assert_eq!(h.redo(parent, id, &old).unwrap(), actual);
        }
    }
}
#[test]
fn edits_are_atomic_and_noop_is_event() {
    let mut h = History::new(machine(ASSERT, vec![]), None, BTreeMap::new(), 10, limits()).unwrap();
    let b = h.root_branch();
    let root = h.head(b).unwrap();
    let before = h.seek(b, root).unwrap();
    let bytes = h.logical_bytes();
    for edits in [
        vec![edit(0, 7), edit(0, 7)],
        vec![edit(0, 7), edit(999, 7)],
        vec![edit(0, 7), edit(2, 7)],
    ] {
        assert_eq!(h.intervene(b, &edits), Err(Error::InvalidEdit));
        assert_eq!(h.head(b), Ok(root));
        assert_eq!(h.node_count(), 1);
        assert_eq!(h.logical_bytes(), bytes);
    }
    let id = h.intervene(b, &[edit(0, 0)]).unwrap();
    let after = h.seek(b, id).unwrap();
    assert_eq!(before, after);
    assert_ne!(root, id);
    assert!(matches!(
        h.event(id).unwrap(),
        Some(HistoryEvent::Intervention(_))
    ));
    assert_eq!(h.undo(id, &after).unwrap(), (root, before));
    let id2 = h
        .intervene(
            b,
            &[
                Edit {
                    target: Target::Heap(2),
                    value: Value::I64(7),
                },
                edit(1, 9),
            ],
        )
        .unwrap();
    let s = h.seek(b, id2).unwrap();
    assert_eq!(s.heap.get(&2), Some(&Value::I64(7)));
    assert_eq!(s.step, 0);
    let id3 = h
        .intervene(
            b,
            &[Edit {
                target: Target::Heap(2),
                value: Value::I64(0),
            }],
        )
        .unwrap();
    let s = h.seek(b, id3).unwrap();
    assert!(s.heap.is_empty());
    assert_eq!(
        h.undo(id3, &s).unwrap().1.heap.get(&2),
        Some(&Value::I64(7))
    );
}
#[test]
fn schedule_and_terminal_semantics() {
    let mut h = History::new(machine(ASSERT, vec![]), None, BTreeMap::new(), 10, limits()).unwrap();
    let b = h.root_branch();
    let report = h
        .run(
            b,
            &Schedule::from([(2, vec![edit(1, 11)]), (5, vec![edit(1, 99)])]),
        )
        .unwrap();
    assert_eq!(report.status, Status::Halted);
    assert_eq!(report.reached, vec![2]);
    assert_eq!(report.error, Some(Error::Unreachable(5)));
    let branch = h.fork(b, report.head).unwrap();
    assert!(h.step(branch).is_err());
    assert!(h.intervene(branch, &[edit(0, 1)]).is_err());
    let mut h = History::new(machine(ASSERT, vec![]), None, BTreeMap::new(), 2, limits()).unwrap();
    let b = h.root_branch();
    let report = h.run(b, &Schedule::from([(2, vec![edit(1, 11)])])).unwrap();
    assert_eq!(report.status, Status::FuelExhausted);
    assert_eq!(report.error, Some(Error::Unreachable(2)));
}
#[test]
fn limits_preserve_partial_history() {
    let mut h = History::new(
        machine(ASSERT, vec![]),
        None,
        BTreeMap::new(),
        10,
        Limits {
            max_nodes: 3,
            ..limits()
        },
    )
    .unwrap();
    let b = h.root_branch();
    let report = h.run(b, &Schedule::new()).unwrap();
    assert_eq!(report.error, Some(Error::Limit));
    assert_eq!(report.status, Status::Running);
    assert_eq!(h.seek(b, report.head).unwrap().step, 2);
    assert_eq!(h.node_count(), 3);
    assert_eq!(h.step(b), Err(Error::Limit));
    assert_eq!(h.head(b), Ok(report.head));
}
#[test]
fn seeded_forks_equal_fresh_reference_suffix() {
    let src=".reg a i64\n.reg b i64\n.reg c bool\n.heap i64 8 0\nconst a, 10\nconst b, 2\nloop:\nsub a, a, b\nlt c, a, b\nbr c, end, loop\nend:\nhalt";
    let oracle = machine(src, vec![]);
    let mut h = History::new(
        machine(src, vec![]),
        None,
        BTreeMap::new(),
        40,
        Limits {
            checkpoint_period: 3,
            ..Limits::default()
        },
    )
    .unwrap();
    let main = h.root_branch();
    let base = h.run(main, &Schedule::new()).unwrap();
    let base_state = h.seek(main, base.head).unwrap();
    let ids = h.ancestry(main).unwrap();
    let mut seed = 0x9e3779b97f4a7c15u64;
    for _ in 0..256 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        let id = ids[(seed as usize) % (ids.len() - 1)];
        let branch = h.fork(main, id).unwrap();
        let value = ((seed >> 32) % 23) as i64 - 11;
        let mut initial = h.seek(main, id).unwrap();
        initial.registers[1] = Value::I64(value);
        let expected = oracle.run(initial).unwrap();
        let edited = h.intervene(branch, &[edit(1, value)]).unwrap();
        let report = h.run(branch, &Schedule::new()).unwrap();
        assert_eq!(report.error, None);
        let path = h.ancestry(branch).unwrap();
        let start = path.iter().position(|&n| n == edited).unwrap();
        assert_eq!(path.len() - start, expected.states.len());
        for (&node, state) in path[start..].iter().zip(&expected.states) {
            assert_eq!(&h.seek(branch, node).unwrap(), state);
        }
        assert_eq!(h.seek(main, base.head).unwrap(), base_state);
    }
}

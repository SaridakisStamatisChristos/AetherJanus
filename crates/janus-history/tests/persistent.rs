use janus_history::persistent::PersistentHistory;
use janus_history::{Edit, Error, History, Limits, Schedule, Selector, Target};
use janus_ir::{assembly, Heap, Instr, Program, Ty, Value, VerifiedProgram, VERSION};
use janus_ref::{Item, Machine, State, Status};
use std::{collections::BTreeMap, mem::size_of};
const SRC:&str=".reg a i64\n.reg b i64\n.reg addr u64\n.reg ok bool\n.heap i64 8 0\n.channel x i64\nread a, x\nconst b, 2\nconst addr, 3\nstore addr, a\nloop:\nsub a, a, b\nemit x, a\nlt ok, a, b\nbr ok, end, loop\nend:\nload b, addr\nhalt";
fn machine() -> Machine {
    Machine::new(
        assembly::compile(SRC).unwrap(),
        vec![Item {
            channel: 0,
            value: Value::I64(10),
        }],
    )
    .unwrap()
}
fn edit(i: u32, v: i64) -> Edit {
    Edit {
        target: Target::Register(i),
        value: Value::I64(v),
    }
}
fn new() -> PersistentHistory {
    PersistentHistory::new(machine(), None, BTreeMap::new(), 40, Limits::default()).unwrap()
}
#[test]
fn same_boundaries_as_delta_and_reference() {
    let mut p = new();
    let mut d = History::new(machine(), None, BTreeMap::new(), 40, Limits::default()).unwrap();
    let pb = p.root_branch();
    let db = d.root_branch();
    let schedule = Schedule::from([(4, vec![edit(1, 3)])]);
    let a = p.run(pb, &schedule).unwrap();
    let b = d.run(db, &schedule).unwrap();
    assert_eq!(a.status, b.status);
    assert_eq!(a.reached, b.reached);
    let pa = p.ancestry(pb).unwrap();
    let da = d.ancestry(db).unwrap();
    assert_eq!(pa.len(), da.len());
    for (x, y) in pa.into_iter().zip(da) {
        assert_eq!(p.seek(pb, x).unwrap(), d.seek(db, y).unwrap());
        assert_eq!(p.event(x).unwrap(), d.event(y).unwrap());
    }
}
#[test]
fn canonical_identity_and_noop_ancestry() {
    let mut h = new();
    let b = h.root_branch();
    let root = h.head(b).unwrap();
    let x = h.fork(b, root).unwrap();
    let y = h.fork(b, root).unwrap();
    let a = h.intervene(x, &[edit(0, 0), edit(1, 5)]).unwrap();
    let z = h.intervene(y, &[edit(1, 5), edit(0, 0)]).unwrap();
    assert_eq!(a, z);
    assert_eq!(h.stats().objects, 2);
    let n = h.intervene(x, &[edit(1, 5)]).unwrap();
    assert_ne!(a, n);
    assert_eq!(h.state(a).unwrap(), h.state(n).unwrap());
    assert_eq!(h.seek_step(x, 0, Selector::Unique), Err(Error::Ambiguous));
    assert_eq!(h.head(b), Ok(root));
    let mut other = new();
    let ob = other.root_branch();
    assert_eq!(other.head(ob), Ok(root));
    assert_eq!(other.intervene(ob, &[edit(1, 5), edit(0, 0)]), Ok(a));
}
#[test]
fn mark_sweep_preserves_pins_and_shared_ancestors() {
    let mut h = new();
    let b = h.root_branch();
    let root = h.head(b).unwrap();
    let x = h.fork(b, root).unwrap();
    let y = h.fork(b, root).unwrap();
    let a = h.intervene(x, &[edit(1, 4)]).unwrap();
    let z = h.intervene(y, &[edit(1, 7)]).unwrap();
    h.pin(a).unwrap();
    h.drop_branch(x).unwrap();
    h.drop_branch(y).unwrap();
    let g = h.gc().unwrap();
    assert_eq!(g.removed, 1);
    assert!(g.after.retained_bytes < g.before.retained_bytes);
    assert!(h.state(z).is_err());
    assert!(h.state(a).is_ok());
    let t = h.fork_pinned(a).unwrap();
    assert_eq!(h.head(t), Ok(a));
    h.unpin(a);
    assert_eq!(h.gc().unwrap().removed, 0);
    h.drop_branch(t).unwrap();
    assert_eq!(h.gc().unwrap().removed, 1);
    assert_eq!(h.head(b), Ok(root));
    assert!(h.state(a).is_err());
}
#[test]
fn bounded_partial_and_atomic_edits() {
    let mut h = PersistentHistory::new(
        machine(),
        None,
        BTreeMap::new(),
        40,
        Limits {
            max_nodes: 3,
            ..Limits::default()
        },
    )
    .unwrap();
    let b = h.root_branch();
    let root = h.head(b).unwrap();
    assert_eq!(
        h.intervene(b, &[edit(0, 1), edit(0, 2)]),
        Err(Error::InvalidEdit)
    );
    assert_eq!(h.head(b), Ok(root));
    let report = h.run(b, &Schedule::new()).unwrap();
    assert_eq!(report.error, Some(Error::Limit));
    assert_eq!(h.state(report.head).unwrap().step, 2);
    assert_eq!(h.stats().objects, 3);
}
#[test]
fn seeded_forks_equal_snapshot_oracle() {
    let mut h = new();
    let b = h.root_branch();
    let report = h.run(b, &Schedule::new()).unwrap();
    assert_eq!(report.status, Status::Halted);
    let path = h.ancestry(b).unwrap();
    let original = h.state(report.head).unwrap();
    let oracle = machine();
    let mut seed = 42u64;
    for _ in 0..128 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        let id = path[(seed as usize) % (path.len() - 1)];
        let branch = h.fork(b, id).unwrap();
        let v = ((seed >> 32) % 11) as i64 - 5;
        let mut s = h.state(id).unwrap();
        s.registers[1] = Value::I64(v);
        let t = oracle.run(s).unwrap();
        let start = h.intervene(branch, &[edit(1, v)]).unwrap();
        let result = h.run(branch, &Schedule::new()).unwrap();
        assert_eq!(result.error, None);
        let ancestry = h.ancestry(branch).unwrap();
        let k = ancestry.iter().position(|&id| id == start).unwrap();
        assert_eq!(ancestry.len() - k, t.states.len());
        for (&id, s) in ancestry[k..].iter().zip(&t.states) {
            assert_eq!(&h.state(id).unwrap(), s);
        }
        assert_eq!(h.state(report.head).unwrap(), original);
        h.drop_branch(branch).unwrap();
    }
    assert!(h.gc().unwrap().removed > 0);
}
#[test]
fn sparse_write_storage_measurement() {
    let n = 4096usize;
    let steps = 256usize;
    let mut instructions: Vec<_> = (0..steps)
        .map(|i| Instr::Const {
            dst: 0,
            value: Value::I64(i as i64 + 1),
        })
        .collect();
    instructions.push(Instr::Halt {});
    let p = VerifiedProgram::verify(Program {
        format: VERSION.into(),
        registers: vec![Ty::I64; n],
        heap: Heap {
            ty: Ty::I64,
            capacity: 0,
            default: Value::I64(0),
        },
        channels: vec![],
        instructions,
    })
    .unwrap();
    let oracle = Machine::new(p.clone(), vec![]).unwrap();
    let expected = oracle
        .run(
            oracle
                .initial(None, BTreeMap::new(), steps as u64 + 1)
                .unwrap(),
        )
        .unwrap();
    let mut h = PersistentHistory::new(
        Machine::new(p, vec![]).unwrap(),
        None,
        BTreeMap::new(),
        steps as u64 + 1,
        Limits::default(),
    )
    .unwrap();
    let b = h.root_branch();
    let report = h.run(b, &Schedule::new()).unwrap();
    assert_eq!(report.error, None);
    assert_eq!(
        &h.state(report.head).unwrap(),
        expected.states.last().unwrap()
    );
    let snapshots: usize = expected
        .states
        .iter()
        .map(|s| size_of::<State>() + s.registers.capacity() * size_of::<Value>())
        .sum();
    let stats = h.stats();
    println!("D5 sparse_write registers={n} instructions={} snapshots_payload_bytes={snapshots} persistent_estimated_bytes={} unique_trie_nodes={} objects={}",steps+1,stats.retained_bytes,stats.unique_trie_nodes,stats.objects);
    assert!(stats.retained_bytes * 2 <= snapshots);
    assert!(stats.charged_bytes >= stats.retained_bytes);
}

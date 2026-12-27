//! Direct tests of the persistent store against a plain `State` model.
use janus_ir::{assembly, exact, Value as V};
use janus_ref::{Item, Location as L, Machine, State, Status, MAX_OUTPUT};
use janus_store::{Accounting, PatchMeta, PersistentState, StoreError};
use std::collections::BTreeMap;

const HEAP: u32 = 64;

fn machine() -> Machine {
    let p = assembly::compile(
        ".reg a i64\n.reg b bool\n.reg c u64\n.reg d i64\n.heap i64 64 0\n.channel x i64\nhalt",
    )
    .unwrap();
    Machine::new(p, vec![]).unwrap()
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn random_write(rng: &mut Rng) -> (L, V) {
    match rng.below(10) {
        0 => (L::Register(0), V::I64(rng.next() as i64)),
        1 => (L::Register(1), V::Bool(rng.below(2) == 1)),
        2 => (L::Register(2), V::U64(rng.next())),
        3 => (L::Register(3), V::I64(rng.below(5) as i64 - 2)),
        4 => (L::Cursor, V::U64(rng.below(100))),
        // Heap writes, a third of them back to the default value.
        _ => {
            let value = if rng.below(3) == 0 {
                0
            } else {
                rng.next() as i64
            };
            (L::Heap(rng.below(u64::from(HEAP)) as u32), V::I64(value))
        }
    }
}

/// Reference semantics of `patch` on a plain state.
fn apply(model: &State, writes: &[(L, V)], emitted: &[Item], meta: PatchMeta) -> State {
    let mut s = model.clone();
    for (loc, v) in writes {
        match (*loc, v) {
            (L::Register(i), v) => s.registers[i as usize] = v.clone(),
            (L::Heap(i), V::I64(0)) => {
                s.heap.remove(&i);
            }
            (L::Heap(i), v) => {
                s.heap.insert(i, v.clone());
            }
            (L::Cursor, V::U64(c)) => s.cursor = *c,
            _ => unreachable!("test only generates well-typed writes"),
        }
    }
    s.output.extend_from_slice(emitted);
    s.pc = meta.pc;
    s.step = meta.step;
    s.fuel = meta.fuel;
    s.status = meta.status;
    s
}

fn meta(rng: &mut Rng) -> PatchMeta {
    PatchMeta {
        pc: 0,
        step: rng.below(1000),
        fuel: rng.below(1000),
        status: if rng.below(4) == 0 {
            Status::Halted
        } else {
            Status::Running
        },
    }
}

#[test]
fn patches_match_model_and_old_roots_never_change() {
    let m = machine();
    let initial = m.initial(None, BTreeMap::new(), 50).unwrap();
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    // Every root ever produced, with the state it must keep materializing to.
    let mut roots = vec![(PersistentState::from_state(&initial).unwrap(), initial)];
    for round in 0..600 {
        // Branch from a random earlier root, so roots share structure.
        let (base, model) = roots[rng.below(roots.len() as u64) as usize].clone();
        let writes: Vec<_> = (0..rng.below(6)).map(|_| random_write(&mut rng)).collect();
        let emitted: Vec<_> = (0..rng.below(3))
            .map(|_| Item {
                channel: 0,
                value: V::I64(rng.next() as i64),
            })
            .collect();
        let meta = meta(&mut rng);
        let (next, bytes) = base
            .patch(&writes, &emitted, V::I64(0), HEAP, meta)
            .unwrap();
        let expected = apply(&model, &writes, &emitted, meta);
        assert!(bytes > 0);
        assert_eq!(next.materialize(), expected, "round {round}");
        assert_eq!(next.dynamic_bytes(), expected.dynamic_bytes());
        assert_eq!(next.output_len() as usize, expected.output.len());
        for i in 0..HEAP {
            assert_eq!(next.heap_cell(i), expected.heap.get(&i).cloned());
        }
        roots.push((next, expected));
        if round % 100 == 0 {
            for (root, state) in &roots {
                assert_eq!(&root.materialize(), state);
            }
        }
    }
    for (root, state) in &roots {
        assert_eq!(&root.materialize(), state);
    }
}

#[test]
fn derive_agrees_with_from_state() {
    let m = machine();
    let initial = m.initial(None, BTreeMap::new(), 50).unwrap();
    let mut rng = Rng(7);
    let mut root = PersistentState::from_state(&initial).unwrap();
    let mut model = initial;
    for _ in 0..300 {
        let writes: Vec<_> = (0..rng.below(6)).map(|_| random_write(&mut rng)).collect();
        let emitted: Vec<_> = (0..rng.below(2))
            .map(|_| Item {
                channel: 0,
                value: V::I64(1),
            })
            .collect();
        let next = apply(&model, &writes, &emitted, meta(&mut rng));
        let (derived, _) = root.derive(&next).unwrap();
        let fresh = PersistentState::from_state(&next).unwrap();
        assert_eq!(derived.materialize(), next);
        assert_eq!(derived.materialize(), fresh.materialize());
        assert_eq!(derived.dynamic_bytes(), fresh.dynamic_bytes());
        root = derived;
        model = next;
    }
}

#[test]
fn rejected_patches_report_the_right_error() {
    let m = machine();
    let s = m.initial(None, BTreeMap::new(), 5).unwrap();
    let p = PersistentState::from_state(&s).unwrap();
    let meta = PatchMeta {
        pc: 0,
        step: 1,
        fuel: 4,
        status: Status::Running,
    };
    let patch = |w: &[(L, V)], e: &[Item]| p.patch(w, e, V::I64(0), HEAP, meta).err();
    // A valid write followed by an invalid one: the whole patch fails.
    let valid = (L::Register(0), V::I64(9));
    assert_eq!(
        patch(&[valid.clone(), (L::Register(1), V::I64(1))], &[]),
        Some(StoreError::Shape)
    );
    assert_eq!(
        patch(&[(L::Register(4), V::I64(1))], &[]),
        Some(StoreError::Shape)
    );
    assert_eq!(
        patch(&[(L::Heap(HEAP), V::I64(1))], &[]),
        Some(StoreError::Shape)
    );
    assert_eq!(
        patch(&[(L::Heap(0), V::Bool(true))], &[]),
        Some(StoreError::Shape)
    );
    assert_eq!(
        patch(&[(L::Cursor, V::I64(1))], &[]),
        Some(StoreError::Shape)
    );
    let huge = V::Bigint(
        exact::Int::parse(
            &"9".repeat(20_000),
            exact::Limits {
                max_bits: 131_072,
                max_work: u64::MAX,
            },
        )
        .unwrap(),
    );
    assert!(!huge.within_guest_limits());
    let big_item = Item {
        channel: 0,
        value: huge,
    };
    assert_eq!(patch(&[], &[big_item]), Some(StoreError::Limit));
    let one = Item {
        channel: 0,
        value: V::I64(0),
    };
    assert_eq!(
        patch(&[], &vec![one; MAX_OUTPUT + 1]),
        Some(StoreError::Limit)
    );
    // Failures leave the source root untouched and usable.
    assert_eq!(p.materialize(), s);
    assert!(patch(&[valid], &[]).is_none());
}

#[test]
fn derive_rejects_inconsistent_successors() {
    let m = machine();
    let s = m.initial(None, BTreeMap::new(), 5).unwrap();
    let p = PersistentState::from_state(&s).unwrap();

    let mut fewer = s.clone();
    fewer.registers.pop();
    assert!(matches!(p.derive(&fewer), Err(StoreError::Shape)));

    let other = Machine::new(
        assembly::compile(".reg a i64\n.reg b bool\n.reg c u64\n.reg d i64\n.heap i64 64 0\n.channel x i64\nnop\nhalt")
            .unwrap(),
        vec![],
    )
    .unwrap();
    let foreign = other.initial(None, BTreeMap::new(), 5).unwrap();
    assert!(matches!(p.derive(&foreign), Err(StoreError::Context)));

    let mut longer = s.clone();
    longer.output.push(Item {
        channel: 0,
        value: V::I64(1),
    });
    let (q, _) = p.derive(&longer).unwrap();
    let mut rewritten = longer.clone();
    rewritten.output[0].value = V::I64(2);
    assert!(matches!(
        q.derive(&rewritten),
        Err(StoreError::OutputPrefix)
    ));
    assert!(matches!(q.derive(&s), Err(StoreError::OutputPrefix)));
}

#[test]
fn branches_share_storage() {
    let m = machine();
    let mut heap = BTreeMap::new();
    for i in 0..HEAP {
        heap.insert(i, V::I64(i64::from(i) + 1));
    }
    let s = m.initial(None, heap, 5).unwrap();
    let base = PersistentState::from_state(&s).unwrap();
    let meta = PatchMeta {
        pc: 0,
        step: 1,
        fuel: 4,
        status: Status::Running,
    };
    let branches: Vec<_> = (0..16)
        .map(|i| {
            base.patch(&[(L::Heap(i), V::I64(-1))], &[], V::I64(0), HEAP, meta)
                .unwrap()
                .0
        })
        .collect();
    let mut shared = Accounting::default();
    base.account(&mut shared);
    let base_nodes = shared.unique_nodes;
    let mut separate = 0;
    for b in &branches {
        b.account(&mut shared);
        let mut alone = Accounting::default();
        b.account(&mut alone);
        separate += alone.bytes;
    }
    // Path copying: each one-cell edit adds at most one root-to-leaf path
    // (at most 33 nodes for 32-bit keys) and shares everything else with the base.
    assert!(shared.unique_nodes - base_nodes <= branches.len() * 33);
    assert!(
        shared.bytes * 2 < separate,
        "shared {} separate {separate}",
        shared.bytes
    );
    for (i, b) in branches.iter().enumerate() {
        assert_eq!(b.heap_cell(i as u32), Some(V::I64(-1)));
        assert_eq!(base.heap_cell(i as u32), Some(V::I64(i as i64 + 1)));
    }
}

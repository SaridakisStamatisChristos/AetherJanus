use janus_history::{
    persistent::{
        archive::{Archive, ArchiveError, ArchiveLimits},
        PersistentHistory,
    },
    Edit, Limits, Schedule, Selector, Target,
};
use janus_ir::{assembly, sha256, Value};
use janus_ref::{Machine, Status};
use std::collections::BTreeMap;
fn fixture() -> Archive {
    let m=Machine::new(assembly::compile(".reg a i64\n.reg b i64\n.reg c bool\n.heap i64 0 0\nconst a, 10\nconst b, 2\nlt c, a, b\nassert c\nhalt").unwrap(),vec![]).unwrap();
    let mut a = Archive::single(
        PersistentHistory::new(m, None, BTreeMap::new(), 10, Limits::default()).unwrap(),
    )
    .unwrap();
    a.step("main").unwrap();
    let shared = a.step("main").unwrap();
    a.pin(shared).unwrap();
    a.fork("main", shared, "alternative").unwrap();
    a.edit(
        "alternative",
        &[Edit {
            target: Target::Register(1),
            value: Value::I64(11),
        }],
    )
    .unwrap();
    a.run("main", &Schedule::new()).unwrap();
    a.run("alternative", &Schedule::new()).unwrap();
    a
}
#[test]
fn roundtrip_and_branch_identity() {
    let a = fixture();
    let bytes = a.encode(ArchiveLimits::default()).unwrap();
    let b = Archive::decode(&bytes, ArchiveLimits::default(), Limits::default()).unwrap();
    assert_eq!(b.encode(ArchiveLimits::default()).unwrap(), bytes);
    for name in a.names().keys() {
        let x = a.history().ancestry(a.branch(name).unwrap()).unwrap();
        let y = b.history().ancestry(b.branch(name).unwrap()).unwrap();
        assert_eq!(x, y);
        for id in x {
            assert_eq!(
                a.history().state(id).unwrap(),
                b.history().state(id).unwrap()
            );
            assert_eq!(
                a.history().event(id).unwrap(),
                b.history().event(id).unwrap()
            );
        }
    }
    let h = b.history();
    let main = b.branch("main").unwrap();
    let alt = b.branch("alternative").unwrap();
    assert_eq!(
        h.state(h.head(main).unwrap()).unwrap().status,
        Status::AssertFailed
    );
    assert_eq!(
        h.state(h.head(alt).unwrap()).unwrap().status,
        Status::Halted
    );
    assert!(h.seek_step(alt, 2, Selector::Unique).is_err());
    let before = h.seek_step(alt, 2, Selector::BeforeIntervention).unwrap();
    let after = h.seek_step(alt, 2, Selector::AfterIntervention).unwrap();
    assert_ne!(before, after);
    assert_eq!(h.state(before).unwrap().registers[1], Value::I64(2));
    assert_eq!(h.state(after).unwrap().registers[1], Value::I64(11));
    assert_eq!(h.common_ancestor(main, alt).unwrap(), Some(before));
}
fn rehash(b: &mut [u8]) {
    let n = b.len() - 32;
    let h = sha256(&b[..n]);
    b[n..].copy_from_slice(&h);
}
#[test]
fn corruptions_and_limits() {
    let a = fixture();
    let bytes = a.encode(ArchiveLimits::default()).unwrap();
    for n in 0..bytes.len() {
        assert!(Archive::decode(&bytes[..n], ArchiveLimits::default(), Limits::default()).is_err());
    }
    let mut seed = 42u64;
    for _ in 0..512 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        let mut b = bytes.clone();
        let i = (seed as usize) % (b.len() - 32);
        b[i] ^= 1;
        assert!(Archive::decode(&b, ArchiveLimits::default(), Limits::default()).is_err());
        rehash(&mut b);
        if let Ok(x) = Archive::decode(&b, ArchiveLimits::default(), Limits::default()) {
            assert_eq!(x.encode(ArchiveLimits::default()).unwrap(), b);
        }
    }
    assert!(matches!(
        Archive::decode(
            &bytes,
            ArchiveLimits {
                max_bytes: 1,
                ..ArchiveLimits::default()
            },
            Limits::default()
        ),
        Err(ArchiveError::Limit)
    ));
    assert!(Archive::decode(
        &bytes,
        ArchiveLimits {
            max_objects: 1,
            ..ArchiveLimits::default()
        },
        Limits::default()
    )
    .is_err());
    assert!(matches!(
        Archive::decode(
            &bytes,
            ArchiveLimits {
                max_replay: 0,
                ..ArchiveLimits::default()
            },
            Limits::default()
        ),
        Err(ArchiveError::Limit)
    ));
    assert!(Archive::decode(
        &bytes,
        ArchiveLimits::default(),
        Limits {
            logical_bytes: 1,
            ..Limits::default()
        }
    )
    .is_err());
}
#[test]
fn failed_edit_is_atomic_and_resume_after_import() {
    let mut a = fixture();
    let bytes = a.encode(ArchiveLimits::default()).unwrap();
    assert!(a
        .edit(
            "alternative",
            &[Edit {
                target: Target::Register(1),
                value: Value::I64(99)
            }]
        )
        .is_err());
    assert_eq!(a.encode(ArchiveLimits::default()).unwrap(), bytes);
    let mut b = Archive::decode(&bytes, ArchiveLimits::default(), Limits::default()).unwrap();
    let id = b
        .history()
        .seek_step(b.branch("main").unwrap(), 2, Selector::Unique)
        .unwrap();
    b.fork("main", id, "recovered").unwrap();
    b.edit(
        "recovered",
        &[Edit {
            target: Target::Register(1),
            value: Value::I64(12),
        }],
    )
    .unwrap();
    assert_eq!(
        b.run("recovered", &Schedule::new()).unwrap().status,
        Status::Halted
    );
    let x = b.encode(ArchiveLimits::default()).unwrap();
    assert_eq!(
        Archive::decode(&x, ArchiveLimits::default(), Limits::default())
            .unwrap()
            .encode(ArchiveLimits::default())
            .unwrap(),
        x
    );
}

#[test]
fn forged_transition_with_valid_checksum_and_content_id_is_rejected() {
    // A one-step history lets us replace the child state and recompute every
    // relevant cryptographic identifier. Only semantic replay detects the lie.
    let m = Machine::new(
        assembly::compile(".reg a i64\n.heap i64 0 0\nconst a, 7\nhalt").unwrap(),
        vec![],
    )
    .unwrap();
    let mut a = Archive::single(
        PersistentHistory::new(m, None, BTreeMap::new(), 2, Limits::default()).unwrap(),
    )
    .unwrap();
    let child = a.step("main").unwrap();
    let mut bytes = a.encode(ArchiveLimits::default()).unwrap();
    fn length(bytes: &[u8], at: &mut usize) -> usize {
        let n = u64::from_be_bytes(bytes[*at..*at + 8].try_into().unwrap()) as usize;
        *at += 8;
        n
    }
    let mut at = b"janus:archive:v1\0".len();
    for _ in 0..2 {
        let n = length(&bytes, &mut at);
        at += n;
    }
    assert_eq!(length(&bytes, &mut at), 2);
    let root_len = length(&bytes, &mut at);
    at += root_len;
    let _child_len = length(&bytes, &mut at);
    let id_at = at;
    assert_eq!(&bytes[at..at + 32], &child.0);
    at += 32;
    assert_eq!(bytes[at], 1);
    let parent = bytes[at + 1..at + 33].to_vec();
    at += 33;
    let state_len = length(&bytes, &mut at);
    let mut forged = a.history().state(child).unwrap();
    forged.registers[0] = Value::I64(999);
    let state = forged.canonical_bytes();
    assert_eq!(state.len(), state_len);
    bytes[at..at + state_len].copy_from_slice(&state);
    at += state_len;
    let event_len = length(&bytes, &mut at);
    let mut id_payload = b"janus:history:v1\0".to_vec();
    id_payload.push(1);
    id_payload.extend(parent);
    id_payload.extend(forged.digest());
    id_payload.extend(&bytes[at..at + event_len]);
    let forged_id = sha256(&id_payload);
    bytes[id_at..id_at + 32].copy_from_slice(&forged_id);
    at += event_len;
    assert_eq!(length(&bytes, &mut at), 1);
    let name_len = length(&bytes, &mut at);
    at += name_len;
    assert_eq!(&bytes[at..at + 32], &child.0);
    bytes[at..at + 32].copy_from_slice(&forged_id);
    rehash(&mut bytes);
    assert!(matches!(
        Archive::decode(&bytes, ArchiveLimits::default(), Limits::default()),
        Err(ArchiveError::Invalid)
    ));
}

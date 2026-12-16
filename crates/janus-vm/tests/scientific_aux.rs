use janus_cert::{self as cert, Claim};
use janus_history::{
    persistent::{
        archive::{Archive, ArchiveLimits},
        PersistentHistory,
    },
    Limits, Schedule,
};
use janus_ir::{assembly, Heap, Instr, Program, Ty, Value, VerifiedProgram, VERSION};
use janus_ref::{Location, Machine, State, Status};
use janus_vm::{certificates, inverse, reuse};
use std::{collections::BTreeMap, mem::size_of, sync::atomic::AtomicBool, time::Instant};

#[test]
#[ignore = "scientific auxiliary experiments"]
fn storage_archive_seek_trials() {
    let n = 4096;
    let steps = 256;
    let mut instructions: Vec<_> = (0..steps)
        .map(|i| Instr::Const {
            dst: 0,
            value: Value::I64(i + 1),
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
    let m = Machine::new(p.clone(), vec![]).unwrap();
    let initial = m.initial(None, BTreeMap::new(), 257).unwrap();
    for trial in 0..10 {
        let start = Instant::now();
        let t = m.run(initial.clone()).unwrap();
        let snapshot_ns = start.elapsed().as_nanos();
        let snapshot_bytes: usize = t
            .states
            .iter()
            .map(|s| size_of::<State>() + s.registers.capacity() * size_of::<Value>())
            .sum();
        let start = Instant::now();
        let mut h = PersistentHistory::new(
            Machine::new(p.clone(), vec![]).unwrap(),
            None,
            BTreeMap::new(),
            257,
            Limits::default(),
        )
        .unwrap();
        let b = h.root_branch();
        let report = h.run(b, &Schedule::new()).unwrap();
        assert_eq!(report.error, None);
        let persistent_ns = start.elapsed().as_nanos();
        let stats = h.stats();
        assert!(stats.retained_bytes * 2 <= snapshot_bytes);
        let path = h.ancestry(b).unwrap();
        assert_eq!(path.len(), t.states.len());
        for (i, id) in path.iter().enumerate() {
            assert_eq!(h.state(*id).unwrap(), t.states[i]);
            if i > 0 {
                assert_eq!(
                    h.event(*id).unwrap(),
                    Some(&janus_history::HistoryEvent::Guest(t.events[i - 1].clone()))
                );
            }
        }
        let start = Instant::now();
        let mut seed = 42u64;
        for _ in 0..1000 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            let i = (seed % path.len() as u64) as usize;
            assert_eq!(h.seek(b, path[i]).unwrap(), t.states[i]);
        }
        let seek_ns = start.elapsed().as_nanos();
        let a = Archive::single(h).unwrap();
        let start = Instant::now();
        let bytes = a.encode(ArchiveLimits::default()).unwrap();
        let encode_ns = start.elapsed().as_nanos();
        let start = Instant::now();
        let decoded = Archive::decode(&bytes, ArchiveLimits::default(), Limits::default()).unwrap();
        let decode_ns = start.elapsed().as_nanos();
        assert_eq!(decoded.encode(ArchiveLimits::default()).unwrap(), bytes);
        println!("L3_STORAGE trial={trial} registers={n} instructions=257 snapshot_bytes={snapshot_bytes} persistent_bytes={} nodes={} objects={} snapshot_ns={snapshot_ns} persistent_ns={persistent_ns} seeks=1000 seek_ns={seek_ns} archive_bytes={} encode_ns={encode_ns} decode_ns={decode_ns}",stats.retained_bytes,stats.unique_trie_nodes,stats.objects,bytes.len());
    }
}

#[test]
#[ignore = "scientific auxiliary experiments"]
fn certified_search_trials() {
    let mut code = String::new();
    for i in 0..12 {
        code.push_str(&format!(".reg x{i} i64\n"));
    }
    code.push_str(
        ".reg sum i64\n.reg threshold i64\n.reg ok bool\n.heap i64 0 0\nconst threshold, 6\n",
    );
    for i in 0..12 {
        code.push_str(&format!("add sum, sum, x{i}\n"));
    }
    code.push_str("ge ok, sum, threshold\nassert ok\nhalt");
    let m = Machine::new(assembly::compile(&code).unwrap(), vec![]).unwrap();
    let root = m.initial(None, BTreeMap::new(), 32).unwrap();
    let domains = (0..12)
        .map(|i| inverse::Domain {
            step: 0,
            target: Location::Register(i),
            choices: vec![
                inverse::Choice::NoChange,
                inverse::Choice::Set {
                    value: Value::I64(1),
                    cost: 1,
                },
            ],
        })
        .collect();
    let p = inverse::Problem::new(
        &m,
        &root,
        inverse::Manifest {
            domains,
            ..Default::default()
        },
        inverse::SchemaLimits::default(),
    )
    .unwrap();
    assert_eq!(p.cardinality(), 4096);
    let binding = certificates::inverse_binding(&p, &root, vec![]);
    let budget = inverse::SearchLimits::default();
    let names = [
        "reference",
        "serial-off",
        "serial-footprint",
        "parallel-2",
        "parallel-4",
    ];
    for trial in 0..10 {
        for j in 0..5 {
            let mode = names[(trial + j) % 5];
            let start = Instant::now();
            let report = match mode {
                "reference" => inverse::solve_reference(&p, budget),
                "serial-off" => inverse::solve(
                    &p,
                    reuse::Config {
                        policy: reuse::Policy::Off,
                        ..Default::default()
                    },
                    budget,
                ),
                "serial-footprint" => inverse::solve(&p, reuse::Config::default(), budget),
                "parallel-2" => inverse::solve_parallel(
                    &p,
                    Some(reuse::Config::default()),
                    budget,
                    2,
                    &AtomicBool::new(false),
                ),
                "parallel-4" => inverse::solve_parallel(
                    &p,
                    Some(reuse::Config::default()),
                    budget,
                    4,
                    &AtomicBool::new(false),
                ),
                _ => unreachable!(),
            }
            .unwrap();
            let solve_ns = start.elapsed().as_nanos();
            assert_eq!(report.verdict, inverse::Verdict::Optimal);
            assert_eq!(
                report.witness.as_ref().unwrap().key,
                inverse::Key { cost: 6, rank: 63 }
            );
            let start = Instant::now();
            let proof =
                certificates::write_inverse(Vec::new(), &p, &binding, &report, false).unwrap();
            let produce_ns = start.elapsed().as_nanos();
            let start = Instant::now();
            let verdict = cert::verify(proof.as_slice(), cert::Limits::default(), Some(&binding));
            let verify_ns = start.elapsed().as_nanos();
            assert!(matches!(verdict,cert::Verdict::Verified(v) if v.claim==Claim::Optimal));
            println!("L3_SEARCH trial={trial} mode={mode} candidates={} nodes={} interpreted={} reused={} proof_bytes={} solve_ns={solve_ns} produce_ns={produce_ns} verify_ns={verify_ns} cost=6 rank=63",report.stats.considered,report.stats.nodes,report.stats.reuse.interpreted,report.stats.reuse.reused,proof.len());
        }
    }
    assert_eq!(
        m.run(root).unwrap().states.last().unwrap().status,
        Status::AssertFailed
    );
}

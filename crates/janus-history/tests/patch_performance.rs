use janus_history::{
    persistent::{
        archive::{Archive, ArchiveLimits},
        PersistentHistory,
    },
    Limits, Schedule,
};
use janus_ir::{Heap, Instr, Program, Ty, Value, VerifiedProgram, VERSION};
use janus_ref::Machine;
use std::{collections::BTreeMap, time::Instant};

#[test]
#[ignore = "paired scientific performance measurements"]
fn persistent_patch_trials() {
    for registers in [64, 4096] {
        let mut instructions: Vec<_> = (0..256)
            .map(|i| Instr::Const {
                dst: 0,
                value: Value::I64(i + 1),
            })
            .collect();
        instructions.push(Instr::Halt {});
        let p = VerifiedProgram::verify(Program {
            format: VERSION.into(),
            registers: vec![Ty::I64; registers],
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
        let oracle = m.run(initial).unwrap();
        for trial in 0..10 {
            let mut reference = None;
            for j in 0..2 {
                let scan = (trial + j) % 2 == 0;
                let start = Instant::now();
                let machine = Machine::new(p.clone(), vec![]).unwrap();
                let mut h = if scan {
                    PersistentHistory::new_scan_baseline(
                        machine,
                        None,
                        BTreeMap::new(),
                        257,
                        Limits::default(),
                    )
                } else {
                    PersistentHistory::new(machine, None, BTreeMap::new(), 257, Limits::default())
                }
                .unwrap();
                let b = h.root_branch();
                let report = h.run(b, &Schedule::new()).unwrap();
                assert_eq!(report.error, None);
                let build_ns = start.elapsed().as_nanos();
                let stats = h.stats();
                let ancestry = h.ancestry(b).unwrap();
                assert_eq!(ancestry.len(), oracle.states.len());
                for (i, id) in ancestry.iter().enumerate() {
                    assert_eq!(h.state(*id).unwrap(), oracle.states[i]);
                    if i > 0 {
                        assert_eq!(
                            h.event(*id).unwrap(),
                            Some(&janus_history::HistoryEvent::Guest(
                                oracle.events[i - 1].clone()
                            ))
                        );
                    }
                }
                let archive = Archive::single(h)
                    .unwrap()
                    .encode(ArchiveLimits::default())
                    .unwrap();
                let bytes = archive.len();
                let digest = janus_ir::sha256(&archive);
                if let Some((old, ids)) = reference.take() {
                    assert_eq!(archive, old);
                    assert_eq!(ancestry, ids);
                } else {
                    reference = Some((archive, ancestry));
                }
                println!("PATCH_PERF registers={registers} trial={trial} scan={scan} build_ns={build_ns} retained_bytes={} charged_bytes={} archive_bytes={bytes} digest={digest:?}",stats.retained_bytes,stats.charged_bytes);
            }
        }
    }
}

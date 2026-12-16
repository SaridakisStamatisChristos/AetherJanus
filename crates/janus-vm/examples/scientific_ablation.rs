//! Reduced-size secondary ablation; preserve the primary benchmark unchanged.
use janus_ir::{assembly, Value as V};
use janus_ref::{Location, Machine, Status};
use janus_vm::{
    reuse::{Boundary, Config, Engine, HistoryLimits, Policy, Schedule},
    Vm,
};
use std::{collections::BTreeMap, time::Instant};

const PREFIX: &str = ".reg variant i64\n.reg a i64\n.reg b i64\n.reg count i64\n.reg zero i64\n.reg addr u64\n.reg cond bool\n.heap i64 8 0\n.channel x i64\n";
fn source(kind: &str, count: u64) -> String {
    let mut s = PREFIX.to_owned();
    s.push_str(&format!(
        "const a, 1\nconst b, 2\nconst count, {count}\nconst addr, 3\nloop:\n"
    ));
    s.push_str(match kind {
        "arithmetic" => "add a, a, b\nxor b, a, b\nand b, b, count\n",
        "memory" => "store addr, a\nload b, addr\nadd a, a, count\n",
        "branching" => "lt cond, a, count\nbr cond, low, high\nlow:\nadd a, a, b\njmp join\nhigh:\nsub a, a, b\njoin:\n",
        _ => panic!("invalid workload"),
    });
    s.push_str("const b, 2\nsub count, count, b\ngt cond, count, zero\nbr cond, loop, done\ndone:\nemit x, a\nhalt");
    s
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    assert_eq!(args.len(), 8, "kind regime policy forks count trial cap");
    let (kind, regime, policy_name) = (&args[1], &args[2], &args[3]);
    let policy = match policy_name.as_str() {
        "off" => Policy::Off,
        "exact" => Policy::Exact,
        "footprint" | "block" => Policy::Footprint,
        "adaptive" => Policy::Adaptive,
        "stable" => Policy::AdaptiveStable,
        "adaptive" => Policy::Adaptive,
        _ => panic!("policy"),
    };
    let forks: usize = args[4].parse().unwrap();
    let count: u64 = args[5].parse().unwrap();
    let trial: i32 = args[6].parse().unwrap();
    let cap: usize = args[7].parse().unwrap();
    assert!((1..=1000).contains(&forks) && (2..=10_000).contains(&count) && count % 2 == 0);
    let loc = match regime.as_str() {
        "localized" => Location::Register(0),
        "dense" => Location::Register(1),
        _ => panic!("regime"),
    };
    let p = assembly::compile(&source(kind, count)).unwrap();
    let reference = Machine::new(p.clone(), vec![]).unwrap();
    let mut checkpoint = reference
        .initial(None, BTreeMap::new(), count * 8 + 32)
        .unwrap();
    for _ in 0..4 {
        checkpoint = reference.step(&checkpoint).unwrap().0;
    }
    let mut expected = Vec::new();
    let mut digests = Vec::new();
    let mut total = 0u64;
    let mut min_suffix = u64::MAX;
    let verify_start = Instant::now();
    for i in 0..forks {
        let start = reference
            .intervene(&checkpoint, &[(loc, V::I64(i as i64))])
            .unwrap();
        let terminal = reference.run(start).unwrap().states.pop().unwrap();
        assert_eq!(terminal.status, Status::Halted);
        let suffix = terminal.step - checkpoint.step;
        if count == 4096 {
            assert!(suffix >= 10_000);
        }
        total += suffix;
        min_suffix = min_suffix.min(suffix);
        digests.extend(terminal.digest());
        expected.push(terminal);
    }
    let oracle_ns = verify_start.elapsed().as_nanos();
    let digest = janus_ir::sha256(&digests)
        .iter()
        .fold(String::with_capacity(64), |mut out, b| {
            use std::fmt::Write;
            write!(&mut out, "{b:02x}").expect("writing to String cannot fail");
            out
        });
    let start = Instant::now();
    let vm = Vm::new(p, vec![]).unwrap();
    let cfg = Config {
        policy,
        segment_cap: cap,
        ..Config::default()
    };
    let mut engine = if policy_name == "block" {
        Engine::new_block_memo(vm, cfg)
    } else {
        Engine::new(vm, cfg)
    }
    .unwrap();
    let root = engine.vm().import(&checkpoint).unwrap();
    let mut retained = None;
    let mut history_peak = 0usize;
    for (i, want) in expected.iter().enumerate() {
        let entry = engine
            .vm()
            .intervene(&root, &[(loc, V::I64(i as i64))])
            .unwrap();
        let h = engine
            .run(&entry, &Schedule::new(), HistoryLimits::default())
            .unwrap();
        assert_eq!(h.error, None);
        assert_eq!(h.unreachable, None);
        assert_eq!(h.end().snapshot(), *want);
        history_peak = history_peak.max(h.logical_bytes);
        if i + 1 == forks {
            retained = Some(h);
        }
    }
    let elapsed_ns = start.elapsed().as_nanos();
    let stats = engine.stats();
    assert_eq!(stats.interpreted + stats.reused, total);
    let h = retained.unwrap();
    let start = Instant::now();
    let last_start = reference
        .intervene(&checkpoint, &[(loc, V::I64((forks - 1) as i64))])
        .unwrap();
    let oracle = reference.run(last_start).unwrap();
    let oracle_expansion_ns = start.elapsed().as_nanos();
    let expand_start = Instant::now();
    let mut at = 0;
    for b in h.boundaries() {
        let Boundary::Guest(span) = b else {
            panic!("unexpected intervention");
        };
        for (next, event) in span.expand(engine.vm()).unwrap() {
            assert_eq!(event, oracle.events[at]);
            at += 1;
            assert_eq!(next.snapshot(), oracle.states[at]);
        }
    }
    let expansion_ns = expand_start.elapsed().as_nanos();
    assert_eq!(at, oracle.events.len());
    println!("L4 kind={kind} regime={regime} policy={policy_name} trial={trial} forks={forks} count={count} cap={cap} min_suffix={min_suffix} logical={total} interpreted={} reused={} hits={} misses={} cache_bytes={} probes={} candidates={} evictions={} history_peak_bytes={history_peak} elapsed_ns={elapsed_ns} oracle_ns={oracle_ns} expansion_ns={expansion_ns} oracle_expansion_ns={oracle_expansion_ns} digest={digest}",stats.interpreted,stats.reused,stats.hits,stats.misses,stats.bytes,stats.shape_probes,stats.candidates,stats.evictions);
}

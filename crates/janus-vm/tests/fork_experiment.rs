use janus_ir::{assembly, Value as V};
use janus_ref::{Location, Machine, State, Status};
use janus_vm::{
    reuse::{Config, Engine, Policy},
    Vm,
};
use std::{collections::BTreeMap, time::Instant};

const PREFIX:&str=".reg variant i64\n.reg a i64\n.reg b i64\n.reg count i64\n.reg zero i64\n.reg addr u64\n.reg cond bool\n.heap i64 8 0\n.channel x i64\n";
fn source(kind: &str) -> String {
    let mut s = PREFIX.to_owned();
    s.push_str("const a, 1\nconst b, 2\nconst count, 64\nconst addr, 3\n");
    s.push_str("loop:\n");
    s.push_str(match kind{
        "arithmetic"=>"add a, a, b\nxor b, a, b\nand b, b, count\n",
        "memory"=>"store addr, a\nload b, addr\nadd a, a, count\n",
        "branching"=>"lt cond, a, count\nbr cond, low, high\nlow:\nadd a, a, b\njmp join\nhigh:\nsub a, a, b\njoin:\n",
        _=>panic!("invalid workload"),
    });
    s.push_str("const b, 2\nsub count, count, b\ngt cond, count, zero\nbr cond, loop, done\ndone:\nemit x, a\nhalt");
    s
}
fn checked(s: &State, expected: &State) {
    assert_eq!(s, expected);
    assert_eq!(s.status, Status::Halted);
}
#[test]
#[ignore = "release-mode benchmark, run explicitly"]
fn thousand_forks_each_workload() {
    const N: usize = 1000;
    for kind in ["arithmetic", "memory", "branching"] {
        let p = assembly::compile(&source(kind)).unwrap();
        let reference = Machine::new(p.clone(), vec![]).unwrap();
        let initial = reference.initial(None, BTreeMap::new(), 1024).unwrap();
        let mut checkpoint = initial.clone();
        for _ in 0..4 {
            checkpoint = reference.step(&checkpoint).unwrap().0;
        }
        let expected = reference
            .run(checkpoint.clone())
            .unwrap()
            .states
            .pop()
            .unwrap();
        let output = match kind {
            "arithmetic" => 65,
            "memory" => 1057,
            "branching" => 1,
            _ => unreachable!(),
        };
        assert_eq!(expected.output.len(), 1);
        assert_eq!(expected.output[0].channel, 0);
        assert_eq!(expected.output[0].value, V::I64(output));
        println!("F5 oracle workload={kind} output_i64={output} status=Halted");
        let suffix = expected.step - checkpoint.step;
        let begin = Instant::now();
        for i in 0..N {
            let s = reference
                .intervene(&initial, &[(Location::Register(0), V::I64(i as i64))])
                .unwrap();
            let end = reference.run(s).unwrap().states.pop().unwrap();
            let mut want = expected.clone();
            want.registers[0] = V::I64(i as i64);
            checked(&end, &want);
        }
        let fresh = begin.elapsed().as_nanos();
        let begin = Instant::now();
        for i in 0..N {
            let s = reference
                .intervene(&checkpoint, &[(Location::Register(0), V::I64(i as i64))])
                .unwrap();
            let end = reference.run(s).unwrap().states.pop().unwrap();
            let mut want = expected.clone();
            want.registers[0] = V::I64(i as i64);
            checked(&end, &want);
        }
        let checkpoint_time = begin.elapsed().as_nanos();
        println!("F5 workload={kind} policy=fresh forks={N} logical={} interpreted={} reused=0 elapsed_ns={fresh}",expected.step*N as u64,expected.step*N as u64);
        println!("F5 workload={kind} policy=checkpoint forks={N} logical={} interpreted={} reused=0 elapsed_ns={checkpoint_time}",suffix*N as u64,suffix*N as u64);
        for policy in [
            Policy::Off,
            Policy::Exact,
            Policy::Footprint,
            Policy::Adaptive,
        ] {
            let mut e = Engine::new(
                Vm::new(p.clone(), vec![]).unwrap(),
                Config {
                    policy,
                    segment_cap: 256,
                    ..Config::default()
                },
            )
            .unwrap();
            let root = e.vm().import(&checkpoint).unwrap();
            let begin = Instant::now();
            let mut retained = Vec::new();
            for i in 0..N {
                let mut r = e
                    .vm()
                    .intervene(&root, &[(Location::Register(0), V::I64(i as i64))])
                    .unwrap();
                // Retain compact spans for this fork until terminal validation, then drop;
                // same history mode across all optimized policies.
                let mut spans = Vec::new();
                while r.status() == Status::Running {
                    let span = e.advance(&r, 1024).unwrap();
                    r = span.end().clone();
                    spans.push(span);
                }
                let mut want = expected.clone();
                want.registers[0] = V::I64(i as i64);
                checked(&r.snapshot(), &want);
                if i == N - 1 {
                    retained = spans;
                }
            }
            let elapsed = begin.elapsed().as_nanos();
            let stats = e.stats();
            assert_eq!(stats.interpreted + stats.reused, suffix * N as u64);
            if matches!(policy, Policy::Footprint | Policy::Adaptive) {
                assert!(stats.reused >= suffix * (N as u64 - 1));
            } else {
                assert_eq!(stats.reused, 0);
            }
            let mut expanded = 0;
            for span in retained {
                let trace = span.expand(e.vm()).unwrap();
                assert_eq!(trace.last().unwrap().0.snapshot(), span.end().snapshot());
                expanded += trace.len();
            }
            assert_eq!(expanded as u64, suffix);
            println!("F5 workload={kind} policy={policy:?} forks={N} logical={} interpreted={} reused={} hits={} misses={} cache_bytes={} probes={} candidates={} elapsed_ns={elapsed}",suffix*N as u64,stats.interpreted,stats.reused,stats.hits,stats.misses,stats.bytes,stats.shape_probes,stats.candidates);
        }
    }
}

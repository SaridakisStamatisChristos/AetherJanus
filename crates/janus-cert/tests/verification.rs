use janus_cert::*;
use janus_ir::{assembly, Value as V};
use janus_ref::{encode_tape, Location as L, Machine, Status};
use std::{
    collections::BTreeMap,
    io::{self, Read},
};
fn fixture() -> (Binding, Header, Vec<Record>) {
    let p=assembly::compile(".reg a i64\n.reg b i64\n.reg c bool\n.heap i64 0 0\nconst a, 10\nconst b, 2\nlt c, a, b\nassert c\nhalt").unwrap();
    let m = Machine::new(p, vec![]).unwrap();
    let s = m.initial(None, BTreeMap::new(), 10).unwrap();
    let mut root = s.clone();
    for _ in 0..2 {
        root = m.step(&root).unwrap().0;
    }
    let assignments = vec![(L::Register(1), V::I64(11))];
    let end = m
        .run(m.intervene(&root, &assignments).unwrap())
        .unwrap()
        .states
        .pop()
        .unwrap();
    let b = Binding {
        program: m.program().canonical_bytes(),
        tape: encode_tape(m.tape()),
        initial: s.canonical_bytes(),
        anchor: root.canonical_bytes(),
        manifest: Manifest {
            prefix: vec![Prefix::Advance(2)],
            domains: vec![Domain {
                step: 2,
                target: L::Register(1),
                choices: vec![
                    Choice::NoChange,
                    Choice::Set {
                        value: V::I64(3),
                        cost: 1,
                    },
                    Choice::Set {
                        value: V::I64(11),
                        cost: 1,
                    },
                    Choice::Set {
                        value: V::I64(12),
                        cost: 1,
                    },
                ],
            }],
            allowed: vec![Status::Halted],
            goal: vec![Expr::Bool(true)],
        },
    };
    let h = Header {
        claim: Claim::Optimal,
        witness: Some(Witness {
            choices: vec![2],
            key: Key { cost: 1, rank: 2 },
            edits: vec![Edit {
                step: 2,
                assignments,
            }],
            outcome_digest: end.digest(),
        }),
    };
    let mut records = Vec::new();
    for (i, cost) in [(0, 0), (1, 1)] {
        let r = if i == 0 {
            root.clone()
        } else {
            m.intervene(&root, &[(L::Register(1), V::I64(3))]).unwrap()
        };
        let e = m.run(r).unwrap().states.pop().unwrap();
        records.push(Record {
            prefix: vec![i],
            bound: Key {
                cost,
                rank: u128::from(i),
            },
            leaf: Leaf::Evaluated(Outcome::Rejected {
                digest: e.digest(),
                status: e.status,
            }),
        });
    }
    records.push(Record {
        prefix: vec![2],
        bound: Key { cost: 1, rank: 2 },
        leaf: Leaf::Evaluated(Outcome::Goal(end.digest())),
    });
    records.push(Record {
        prefix: vec![3],
        bound: Key { cost: 1, rank: 3 },
        leaf: Leaf::CostPruned,
    });
    (b, h, records)
}
fn wire(b: &Binding, h: &Header, r: &[Record]) -> Vec<u8> {
    let mut w = Writer::new(Vec::new(), b, h).unwrap();
    for r in r {
        w.record(r).unwrap();
    }
    w.finish().unwrap()
}
fn rejected(b: &Binding, h: &Header, r: &[Record]) {
    assert!(matches!(
        verify(wire(b, h, r).as_slice(), Limits::default(), None),
        Verdict::Rejected(_)
    ));
}
#[test]
fn witness_optimal_partial_and_expected_binding() {
    let (b, h, r) = fixture();
    let bytes = wire(&b, &h, &r);
    let Verdict::Verified(v) = verify(bytes.as_slice(), Limits::default(), Some(&b)) else {
        panic!("optimal proof rejected")
    };
    assert_eq!(v.claim, Claim::Optimal);
    assert_eq!(v.cardinality, 4);
    assert_eq!(v.evaluated, 3);
    assert_eq!(v.pruned, 1);
    assert_eq!(v.witness, Some(Key { cost: 1, rank: 2 }));
    let mut w = h.clone();
    w.claim = Claim::Witness;
    assert!(matches!(
        verify(wire(&b, &w, &[]).as_slice(), Limits::default(), Some(&b)),
        Verdict::Verified(_)
    ));
    rejected(&b, &w, &r);
    let partial = Header {
        claim: Claim::Partial,
        witness: h.witness.clone(),
    };
    let open = Record {
        prefix: vec![],
        bound: Key { cost: 0, rank: 0 },
        leaf: Leaf::Open,
    };
    let Verdict::Verified(v) = verify(
        wire(&b, &partial, &[open]).as_slice(),
        Limits::default(),
        None,
    ) else {
        panic!("partial rejected")
    };
    assert_eq!(v.claim, Claim::Partial);
    assert_eq!(v.open, 4);
    let mut wrong = b.clone();
    wrong.manifest.goal = vec![Expr::Bool(false)];
    assert!(matches!(
        verify(bytes.as_slice(), Limits::default(), Some(&wrong)),
        Verdict::Rejected(_)
    ));
}
#[test]
fn all_claimed_fields_are_recomputed() {
    let (b, h, r) = fixture();
    for mutate in 0..6 {
        let mut x = h.clone();
        let w = x.witness.as_mut().unwrap();
        match mutate {
            0 => w.key.cost = 0,
            1 => w.key.rank = 3,
            2 => w.choices[0] = 3,
            3 => w.edits.clear(),
            4 => w.outcome_digest[0] ^= 1,
            _ => w.edits[0].assignments[0].1 = V::I64(12),
        }
        rejected(&b, &x, &r);
    }
    let mut x = b.clone();
    x.manifest.prefix.clear();
    rejected(&x, &h, &r);
    let mut x = b.clone();
    x.anchor[0] ^= 1;
    rejected(&x, &h, &r);
    let mut x = b.clone();
    x.tape[0] ^= 1;
    rejected(&x, &h, &r);
    let mut x = b.clone();
    x.program[0] ^= 1;
    rejected(&x, &h, &r);
    let mut x = b.clone();
    x.initial[0] ^= 1;
    rejected(&x, &h, &r);
    let mut x = b.clone();
    x.manifest.domains[0].choices[2] = Choice::Set {
        value: V::I64(11),
        cost: 2,
    };
    rejected(&x, &h, &r);
    let mut x = b.clone();
    x.manifest.goal = vec![Expr::Not];
    rejected(&x, &h, &r);
    let mut x = b.clone();
    x.manifest.goal = vec![Expr::Bool(false)];
    rejected(&x, &h, &r);
}
#[test]
fn missing_duplicate_reordered_and_falsified_partitions() {
    let (b, h, r) = fixture();
    let mut x = r.clone();
    x.remove(1);
    rejected(&b, &h, &x);
    let mut x = r.clone();
    x.insert(1, x[0].clone());
    rejected(&b, &h, &x);
    let mut x = r.clone();
    x.swap(0, 1);
    rejected(&b, &h, &x);
    let mut x = r.clone();
    x[1].bound.cost = 0;
    rejected(&b, &h, &x);
    let mut x = r.clone();
    x[1].leaf = Leaf::CostPruned;
    rejected(&b, &h, &x);
    let mut x = r.clone();
    x[0].leaf = Leaf::Evaluated(Outcome::Unknown);
    rejected(&b, &h, &x);
    let mut x = r.clone();
    x[0].leaf = Leaf::Evaluated(Outcome::Unreachable(99));
    rejected(&b, &h, &x);
    let mut x = r.clone();
    x[0].leaf = Leaf::Evaluated(Outcome::Goal([0; 32]));
    rejected(&b, &h, &x);
    let mut x = r.clone();
    x[2].leaf = Leaf::Evaluated(Outcome::Unknown);
    rejected(&b, &h, &x);
    let mut x = r.clone();
    x[3].leaf = Leaf::Evaluated(Outcome::Unknown);
    assert!(matches!(
        verify(wire(&b, &h, &x).as_slice(), Limits::default(), None),
        Verdict::Verified(_)
    ));
    let m = Machine::new(
        janus_ir::VerifiedProgram::from_canonical(&b.program).unwrap(),
        vec![],
    )
    .unwrap();
    let root = m.decode_state(&b.anchor).unwrap();
    let e = m
        .run(m.intervene(&root, &[(L::Register(1), V::I64(12))]).unwrap())
        .unwrap()
        .states
        .pop()
        .unwrap();
    let mut tied = h.clone();
    let w = tied.witness.as_mut().unwrap();
    w.choices = vec![3];
    w.key.rank = 3;
    w.edits[0].assignments[0].1 = V::I64(12);
    w.outcome_digest = e.digest();
    let mut x = r.clone();
    x[3].leaf = Leaf::Evaluated(Outcome::Goal(e.digest()));
    rejected(&b, &tied, &x);
}
#[test]
fn infeasible_requires_full_negative_evidence() {
    let (mut b, _, mut r) = fixture();
    b.manifest.domains[0].choices.truncate(2);
    r.truncate(2);
    let h = Header {
        claim: Claim::Infeasible,
        witness: None,
    };
    assert!(matches!(
        verify(wire(&b, &h, &r).as_slice(), Limits::default(), None),
        Verdict::Verified(_)
    ));
    let mut x = r.clone();
    x[1].leaf = Leaf::CostPruned;
    rejected(&b, &h, &x);
    let mut x = r.clone();
    x[1].leaf = Leaf::Evaluated(Outcome::Unknown);
    rejected(&b, &h, &x);
}
struct ByteReader<'a>(&'a [u8]);
impl Read for ByteReader<'_> {
    fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
        if self.0.is_empty() || out.is_empty() {
            return Ok(0);
        }
        out[0] = self.0[0];
        self.0 = &self.0[1..];
        Ok(1)
    }
}
#[test]
fn incremental_stream_and_resource_exhaustion() {
    let (b, h, r) = fixture();
    let bytes = wire(&b, &h, &r);
    assert!(matches!(
        verify(ByteReader(&bytes), Limits::default(), Some(&b)),
        Verdict::Verified(_)
    ));
    for limit in [
        Limits {
            max_bytes: 1,
            ..Limits::default()
        },
        Limits {
            max_frame: 1,
            ..Limits::default()
        },
        Limits {
            max_records: 1,
            ..Limits::default()
        },
        Limits {
            max_domains: 0,
            ..Limits::default()
        },
        Limits {
            max_guest_steps: 1,
            ..Limits::default()
        },
        Limits {
            max_prefix_actions: 0,
            ..Limits::default()
        },
    ] {
        assert_eq!(verify(bytes.as_slice(), limit, None), Verdict::Unknown);
    }
    for n in 0..bytes.len() {
        assert!(
            matches!(
                verify(&bytes[..n], Limits::default(), None),
                Verdict::Rejected(_)
            ),
            "truncation {n}"
        );
    }
    let mut extra = bytes.clone();
    extra.push(1);
    assert!(matches!(
        verify(extra.as_slice(), Limits::default(), None),
        Verdict::Rejected(_)
    ));
    let mut wrong = bytes.clone();
    wrong[0] ^= 1;
    assert!(matches!(
        verify(wrong.as_slice(), Limits::default(), None),
        Verdict::Rejected(_)
    ));
    let mut large = bytes.clone();
    large[MAGIC.len()..MAGIC.len() + 4].fill(255);
    assert_eq!(
        verify(large.as_slice(), Limits::default(), None),
        Verdict::Unknown
    );
}
#[test]
fn deterministic_mutation_smoke_never_accepts_wrong_problem() {
    let (b, h, r) = fixture();
    let bytes = wire(&b, &h, &r);
    let mut seed = 9u64;
    let mut accepted = 0;
    for _ in 0..4096 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        let mut x = bytes.clone();
        let at = (seed as usize) % x.len();
        x[at] ^= ((seed >> 32) as u8) | 1;
        if let Verdict::Verified(v) = verify(x.as_slice(), Limits::default(), Some(&b)) {
            assert_eq!(v.claim, Claim::Optimal);
            assert_eq!(v.witness, Some(Key { cost: 1, rank: 2 }));
            accepted += 1;
        }
    }
    println!("I4 mutations=4096 valid_semantic_variants={accepted}");
}
#[test]
fn prefix_intervention_and_large_exact_cost() {
    let (mut b, mut h, mut r) = fixture();
    let m = Machine::new(
        janus_ir::VerifiedProgram::from_canonical(&b.program).unwrap(),
        vec![],
    )
    .unwrap();
    let root = m.decode_state(&b.anchor).unwrap();
    let root = m.intervene(&root, &[(L::Register(0), V::I64(9))]).unwrap();
    b.manifest.prefix.push(Prefix::Edit(Edit {
        step: 2,
        assignments: vec![(L::Register(0), V::I64(9))],
    }));
    b.anchor = root.canonical_bytes();
    let big = u128::MAX - 5;
    b.manifest.domains[0].choices[2] = Choice::Set {
        value: V::I64(11),
        cost: big,
    };
    b.manifest.domains[0].choices[3] = Choice::Set {
        value: V::I64(12),
        cost: big,
    };
    let w = h.witness.as_mut().unwrap();
    w.key.cost = big;
    w.outcome_digest = m
        .run(m.intervene(&root, &w.edits[0].assignments).unwrap())
        .unwrap()
        .states
        .pop()
        .unwrap()
        .digest();
    for (i, rec) in r.iter_mut().enumerate() {
        if i < 2 {
            let s = if i == 0 {
                root.clone()
            } else {
                m.intervene(&root, &[(L::Register(1), V::I64(3))]).unwrap()
            };
            let e = m.run(s).unwrap().states.pop().unwrap();
            rec.leaf = Leaf::Evaluated(Outcome::Rejected {
                digest: e.digest(),
                status: e.status,
            });
        } else {
            rec.bound.cost = big;
            if i == 2 {
                rec.leaf = Leaf::Evaluated(Outcome::Goal(w.outcome_digest));
            }
        }
    }
    assert!(matches!(
        verify(wire(&b, &h, &r).as_slice(), Limits::default(), Some(&b)),
        Verdict::Verified(_)
    ));
}

#[test]
fn streamed_large_partition_and_standalone_binary() {
    use std::{fs, io::BufReader, process::Command, time::Instant};
    let mut src = String::new();
    for i in 0..12 {
        src.push_str(&format!(".reg r{i} i64\n"));
    }
    src.push_str(".heap i64 0 0\nhalt");
    let m = Machine::new(assembly::compile(&src).unwrap(), vec![]).unwrap();
    let root = m.initial(None, BTreeMap::new(), 1).unwrap();
    let b = Binding {
        program: m.program().canonical_bytes(),
        tape: encode_tape(m.tape()),
        initial: root.canonical_bytes(),
        anchor: root.canonical_bytes(),
        manifest: Manifest {
            prefix: vec![],
            domains: (0..12)
                .map(|i| Domain {
                    step: 0,
                    target: L::Register(i),
                    choices: vec![
                        Choice::NoChange,
                        Choice::Set {
                            value: V::I64(1),
                            cost: 1,
                        },
                    ],
                })
                .collect(),
            allowed: vec![Status::Halted],
            goal: vec![Expr::Bool(false)],
        },
    };
    let path = std::env::temp_dir().join(format!("janus-cert-stream-{}.bin", std::process::id()));
    let file = fs::File::create(&path).unwrap();
    let begin = Instant::now();
    let mut writer = Writer::new(
        std::io::BufWriter::new(file),
        &b,
        &Header {
            claim: Claim::Infeasible,
            witness: None,
        },
    )
    .unwrap();
    for rank in 0..4096u32 {
        let prefix: Vec<_> = (0..12).rev().map(|j| (rank >> j) & 1).collect();
        let assignments: Vec<_> = prefix
            .iter()
            .enumerate()
            .filter(|(_, &v)| v == 1)
            .map(|(i, _)| (L::Register(i as u32), V::I64(1)))
            .collect();
        let s = if assignments.is_empty() {
            root.clone()
        } else {
            m.intervene(&root, &assignments).unwrap()
        };
        let end = m.step(&s).unwrap().0;
        writer
            .record(&Record {
                prefix,
                bound: Key {
                    cost: u128::from(rank.count_ones()),
                    rank: u128::from(rank),
                },
                leaf: Leaf::Evaluated(Outcome::Rejected {
                    digest: end.digest(),
                    status: end.status,
                }),
            })
            .unwrap();
    }
    drop(writer.finish().unwrap());
    let generation_ns = begin.elapsed().as_nanos();
    let bytes = fs::metadata(&path).unwrap().len();
    let begin = Instant::now();
    let result = verify(
        BufReader::new(fs::File::open(&path).unwrap()),
        Limits::default(),
        Some(&b),
    );
    let verification_ns = begin.elapsed().as_nanos();
    let output = Command::new(env!("CARGO_BIN_EXE_janus-verify"))
        .arg(&path)
        .output()
        .unwrap();
    fs::remove_file(&path).unwrap();
    let Verdict::Verified(v) = result else {
        panic!("streamed certificate rejected");
    };
    assert_eq!(v.records, 4096);
    assert_eq!(v.evaluated, 4096);
    assert_eq!(v.guest_steps, 4096);
    assert!(output.status.success());
    assert!(String::from_utf8_lossy(&output.stdout).contains("verified Infeasible"));
    println!("I5 records=4096 bytes={bytes} generation_ns={generation_ns} verification_ns={verification_ns}");
}

#[test]
fn enormous_product_has_compact_exact_partition() {
    let mut src = String::new();
    for i in 0..80 {
        src.push_str(&format!(".reg r{i} i64\n"));
    }
    src.push_str(".heap i64 0 0\nhalt");
    let m = Machine::new(assembly::compile(&src).unwrap(), vec![]).unwrap();
    let root = m.initial(None, BTreeMap::new(), 1).unwrap();
    let end = m.step(&root).unwrap().0;
    let b = Binding {
        program: m.program().canonical_bytes(),
        tape: encode_tape(m.tape()),
        initial: root.canonical_bytes(),
        anchor: root.canonical_bytes(),
        manifest: Manifest {
            prefix: vec![],
            domains: (0..80)
                .map(|i| Domain {
                    step: 0,
                    target: L::Register(i),
                    choices: vec![
                        Choice::NoChange,
                        Choice::Set {
                            value: V::I64(1),
                            cost: 1,
                        },
                    ],
                })
                .collect(),
            allowed: vec![Status::Halted],
            goal: vec![Expr::Bool(true)],
        },
    };
    let key = Key { cost: 0, rank: 0 };
    let h = Header {
        claim: Claim::Optimal,
        witness: Some(Witness {
            choices: vec![0; 80],
            key,
            edits: vec![],
            outcome_digest: end.digest(),
        }),
    };
    let mut records = vec![Record {
        prefix: vec![0; 80],
        bound: key,
        leaf: Leaf::Evaluated(Outcome::Goal(end.digest())),
    }];
    for depth in (0..80).rev() {
        let mut prefix = vec![0; depth];
        prefix.push(1);
        records.push(Record {
            prefix,
            bound: Key {
                cost: 1,
                rank: 1u128 << (79 - depth),
            },
            leaf: Leaf::CostPruned,
        });
    }
    let bytes = wire(&b, &h, &records);
    let Verdict::Verified(v) = verify(bytes.as_slice(), Limits::default(), Some(&b)) else {
        panic!("compact enormous-domain proof rejected");
    };
    assert_eq!(v.cardinality, 1u128 << 80);
    assert_eq!(v.records, 81);
    assert_eq!(v.evaluated, 1);
    assert_eq!(v.pruned, (1u128 << 80) - 1);
    assert_eq!(v.guest_steps, 2);
    println!(
        "I5 compact_cardinality={} records=81 bytes={}",
        v.cardinality,
        bytes.len()
    );
}

#[test]
fn standalone_binary_binds_expected_problem_digest() {
    use std::{fs, process::Command};
    let (b, h, r) = fixture();
    let Verdict::Verified(v) = verify(wire(&b, &h, &r).as_slice(), Limits::default(), None) else {
        panic!("fixture rejected");
    };
    let hex = v
        .problem_digest
        .iter()
        .fold(String::with_capacity(64), |mut s, x| {
            use std::fmt::Write;
            write!(s, "{x:02x}").unwrap();
            s
        });
    // A valid certificate for a different problem: the cost-pruned choice's
    // value changed, which no record depends on.
    let mut other = b.clone();
    other.manifest.domains[0].choices[3] = Choice::Set {
        value: V::I64(13),
        cost: 1,
    };
    let dir = std::env::temp_dir();
    let id = std::process::id();
    let good = dir.join(format!("janus-expect-{id}.jcert"));
    let swapped = dir.join(format!("janus-expect-other-{id}.jcert"));
    fs::write(&good, wire(&b, &h, &r)).unwrap();
    fs::write(&swapped, wire(&other, &h, &r)).unwrap();
    let run = |args: &[&std::ffi::OsStr]| {
        Command::new(env!("CARGO_BIN_EXE_janus-verify"))
            .args(args)
            .output()
            .unwrap()
    };
    let flag = std::ffi::OsStr::new("--expect-digest");
    let digest = std::ffi::OsStr::new(&hex);

    let plain = run(&[swapped.as_os_str()]);
    assert!(
        plain.status.success(),
        "unbound check verifies the embedded problem"
    );

    let ok = run(&[good.as_os_str(), flag, digest]);
    assert_eq!(ok.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&ok.stdout).contains(&format!("problem_digest={hex}")));
    let ok_first = run(&[flag, digest, good.as_os_str()]);
    assert_eq!(ok_first.status.code(), Some(0));

    let mismatch = run(&[swapped.as_os_str(), flag, digest]);
    assert_eq!(mismatch.status.code(), Some(1));
    assert!(!String::from_utf8_lossy(&mismatch.stdout).contains("verified"));
    assert!(String::from_utf8_lossy(&mismatch.stderr).contains("digest mismatch"));

    let upper = hex.to_uppercase();
    let ok_upper = run(&[good.as_os_str(), flag, std::ffi::OsStr::new(&upper)]);
    assert_eq!(ok_upper.status.code(), Some(0));
    for bad in [&hex[..63], "zz", ""] {
        let malformed = run(&[good.as_os_str(), flag, std::ffi::OsStr::new(bad)]);
        assert_eq!(malformed.status.code(), Some(2), "malformed digest {bad:?}");
    }
    assert_eq!(run(&[good.as_os_str(), flag]).status.code(), Some(2));
    fs::remove_file(&good).unwrap();
    fs::remove_file(&swapped).unwrap();
}
#[test]
fn missing_tail_records_are_rejected() {
    let (b, h, r) = fixture();
    for keep in 0..r.len() {
        assert_eq!(
            verify(wire(&b, &h, &r[..keep]).as_slice(), Limits::default(), None),
            Verdict::Rejected(VerifyError::Invalid("incomplete partition"))
        );
    }
}

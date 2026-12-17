//! Deterministic hostile-input tests: decoders must reject or round-trip every
//! mutated input without panicking, and both interpreters must treat arbitrary
//! imported states identically.
use janus_history::{
    persistent::{
        archive::{Archive, ArchiveLimits},
        PersistentHistory,
    },
    Edit, Limits, Schedule, Target,
};
use janus_ir::{assembly, exact, sha256, Value, VerifiedProgram};
use janus_ref::{Machine, State, Status};
use janus_vm::Vm;
use std::collections::BTreeMap;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

/// Overwrites, inserts, deletes or duplicates a few spans, including bytes that
/// look like small lengths, maximal lengths and type tags.
fn mutate(rng: &mut Rng, input: &[u8], keep_tail: usize) -> Vec<u8> {
    let mut b = input.to_vec();
    for _ in 0..1 + rng.below(4) {
        let body = b.len().saturating_sub(keep_tail).max(1);
        let at = rng.below(body);
        let byte = match rng.below(4) {
            0 => 0,
            1 => 0xff,
            2 => rng.below(8) as u8,
            _ => rng.next() as u8,
        };
        match rng.below(5) {
            0 | 1 => {
                if at < b.len() {
                    b[at] = byte;
                }
            }
            2 => b.insert(at.min(b.len()), byte),
            3 => {
                let end = (at + 1 + rng.below(8)).min(b.len());
                b.drain(at.min(end)..end);
            }
            _ => {
                let end = (at + 1 + rng.below(16)).min(b.len());
                let span = b[at.min(end)..end].to_vec();
                let to = rng.below(b.len() + 1);
                b.splice(to..to, span);
            }
        }
    }
    b
}

fn archive_bytes() -> Vec<u8> {
    let m = Machine::new(
        assembly::compile(".reg a i64\n.reg b i64\n.reg c bool\n.heap i64 4 0\n.channel x i64\nconst a, 10\nconst b, 2\nemit x, a\nlt c, a, b\nassert c\nhalt").unwrap(),
        vec![],
    )
    .unwrap();
    let mut a = Archive::single(
        PersistentHistory::new(m, None, BTreeMap::new(), 12, Limits::default()).unwrap(),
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
    a.encode(ArchiveLimits::default()).unwrap()
}

#[test]
fn mutated_archives_reject_or_reencode_exactly() {
    let bytes = archive_bytes();
    let mut rng = Rng(0x5eed_a7c1);
    let mut decoded = 0;
    for _ in 0..3000 {
        let mut b = mutate(&mut rng, &bytes, 32);
        if b.len() < 32 {
            assert!(Archive::decode(&b, ArchiveLimits::default(), Limits::default()).is_err());
            continue;
        }
        // Fix the trailing checksum so mutations reach the structural decoder.
        let n = b.len() - 32;
        let h = sha256(&b[..n]);
        b[n..].copy_from_slice(&h);
        if let Ok(a) = Archive::decode(&b, ArchiveLimits::default(), Limits::default()) {
            decoded += 1;
            assert_eq!(a.encode(ArchiveLimits::default()).unwrap(), b);
        }
    }
    println!("archive mutants=3000 accepted_canonical_variants={decoded}");
}

#[test]
fn mutated_programs_reject_or_reencode_exactly() {
    let p = assembly::compile(".reg a bigint\n.reg b rational\n.reg c i64\n.reg addr u64\n.reg ok bool\n.heap i64 8 0\n.channel x i64\nconst a, 340282366920938463463374607431768211456\nconst b, 1/3\nload c, addr\nemit x, c\nlt ok, c, c\nbr ok, done, done\ndone:\nhalt").unwrap();
    let canonical = p.canonical_bytes();
    let json = include_bytes!("../../../examples/assertion.json");
    let mut rng = Rng(0xc0de);
    for _ in 0..3000 {
        let b = mutate(&mut rng, &canonical, 0);
        if let Ok(q) = VerifiedProgram::from_canonical(&b) {
            assert_eq!(q.canonical_bytes(), b);
        }
        let j = mutate(&mut rng, json, 0);
        if let Ok(q) = VerifiedProgram::parse(&j) {
            // Whatever parses must be a program that survives its own encoding.
            let again = VerifiedProgram::from_canonical(&q.canonical_bytes()).unwrap();
            assert_eq!(again.canonical_bytes(), q.canonical_bytes());
        }
    }
}

fn exact_value(rng: &mut Rng, rational: bool) -> Value {
    let loose = exact::Limits {
        max_bits: 1 << 20,
        max_work: u64::MAX,
    };
    // Mostly small, sometimes near the guest limit, occasionally beyond it.
    let digits = match rng.below(40) {
        0 => 19_700 + rng.below(600),
        1..=3 => 2_000 + rng.below(3_000),
        _ => 1 + rng.below(30),
    };
    let mut text = String::with_capacity(digits + 1);
    text.push(char::from(b'1' + (rng.next() % 9) as u8));
    for _ in 1..digits {
        text.push(char::from(b'0' + (rng.next() % 10) as u8));
    }
    if rng.below(3) == 0 {
        text.insert(0, '-');
    }
    if rational {
        let d = 1 + rng.below(1_000_000);
        let n = exact::Int::parse(&text, loose).unwrap();
        let d = exact::Int::parse(&d.to_string(), loose).unwrap();
        Value::Rational(exact::Rational::new(n, d, loose).unwrap())
    } else {
        Value::Bigint(exact::Int::parse(&text, loose).unwrap())
    }
}

fn random_state(rng: &mut Rng, base: &State, len: usize) -> State {
    let mut s = base.clone();
    for (i, v) in s.registers.iter_mut().enumerate() {
        *v = match (i, rng.below(60)) {
            (_, 0) => Value::Bool(true), // ill-typed for most registers
            (0..=2, _) => exact_value(rng, false),
            (3..=4, _) => exact_value(rng, true),
            (5, _) => Value::U64(rng.below(12) as u64),
            _ => Value::Bool(rng.below(2) == 1),
        };
    }
    for _ in 0..rng.below(4) {
        let key = rng.below(9) as u32; // capacity is 8
                                       // An explicit default entry is non-canonical and must be rejected.
        let value = if rng.below(20) == 0 {
            Value::Bigint(exact::Int::parse("0", janus_ir::EXACT_LIMITS).unwrap())
        } else {
            exact_value(rng, false)
        };
        s.heap.insert(key, value);
    }
    s.pc = rng.below(len + 1) as u32;
    s.fuel = rng.below(12) as u64;
    // The tape is empty, so any nonzero cursor is invalid.
    s.cursor = u64::from(rng.below(20) == 0);
    s.status = match rng.below(8) {
        0 => Status::Halted,
        1 => Status::AssertFailed,
        _ => Status::Running,
    };
    s
}

#[test]
fn imported_states_validate_and_step_identically() {
    let src = ".reg a bigint\n.reg b bigint\n.reg c bigint\n.reg p rational\n.reg q rational\n.reg addr u64\n.reg ok bool\n.heap bigint 8 0\n.channel x bigint\nadd c, a, b\nmul c, c, a\nsub c, c, b\ndiv p, p, q\nadd q, p, q\nstore addr, c\nload a, addr\nlt ok, a, b\nemit x, c\nassert ok\nhalt";
    let program = assembly::compile(src).unwrap();
    let len = program.program().instructions.len();
    let m = Machine::new(program.clone(), vec![]).unwrap();
    let vm = Vm::new(program, vec![]).unwrap();
    let base = m.initial(None, BTreeMap::new(), 10).unwrap();
    let mut rng = Rng(0xfeed_beef);
    let (mut valid, mut steps) = (0, 0);
    for case in 0..3000 {
        let s = random_state(&mut rng, &base, len);
        let accepted = m.validate(&s);
        let imported = vm.import(&s);
        assert_eq!(
            accepted.is_ok(),
            imported.is_ok(),
            "case {case}: validate/import disagree"
        );
        let Ok(mut root) = imported else {
            assert_eq!(accepted.err(), imported.err());
            continue;
        };
        valid += 1;
        let mut state = s;
        for _ in 0..len + 1 {
            let reference = m.step(&state);
            let optimized = vm.step(&root);
            match (reference, optimized) {
                (Ok((next, event)), Ok((next_root, next_event))) => {
                    assert_eq!(next_root.snapshot(), next, "case {case}");
                    assert_eq!(next_event, event, "case {case}");
                    steps += 1;
                    let running = next.status == Status::Running;
                    state = next;
                    root = next_root;
                    if !running {
                        break;
                    }
                }
                (Err(a), Err(b)) => {
                    assert_eq!(a, b, "case {case}");
                    break;
                }
                (a, b) => panic!(
                    "case {case}: reference {:?} vs optimized {:?}",
                    a.err(),
                    b.err()
                ),
            }
        }
    }
    assert!(valid > 800 && steps > 3000, "valid {valid} steps {steps}");
    println!("imported states={valid} compared steps={steps}");
}

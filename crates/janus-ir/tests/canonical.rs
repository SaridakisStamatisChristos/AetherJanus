use janus_ir::{assembly, decode::Reader, Value, VerifiedProgram};
#[test]
fn all_opcodes_roundtrip() {
    let src=".reg a i64\n.reg b i64\n.reg u u64\n.reg c bool\n.heap i64 8 0\n.channel x i64\nstart:\nnop\nconst a, -9223372036854775808\nmov b, a\nadd a, a, b\nsub a, a, b\nmul a, a, b\ndiv a, a, b\nrem a, a, b\nneg a, b\nand a, a, b\nor a, a, b\nxor a, a, b\nnot a, b\nshl a, b, u\nshr a, b, u\neq c, a, b\nne c, a, b\nlt c, a, b\nle c, a, b\ngt c, a, b\nge c, a, b\nselect a, c, a, b\nload a, u\nstore u, a\nread a, x\nemit x, a\njmp done\nbr c, start, done\nassert c\ndone:\nhalt";
    let p = assembly::compile(src).unwrap();
    assert_eq!(p.program().instructions.len(), 30);
    let bytes = p.canonical_bytes();
    assert_eq!(VerifiedProgram::from_canonical(&bytes).unwrap(), p);
    for n in 0..bytes.len() {
        assert!(VerifiedProgram::from_canonical(&bytes[..n]).is_err());
    }
    let mut extra = bytes.clone();
    extra.push(0);
    assert!(VerifiedProgram::from_canonical(&extra).is_err());
    let mut wrong = bytes.clone();
    wrong[0] ^= 1;
    assert!(VerifiedProgram::from_canonical(&wrong).is_err());
    let mut oversized = bytes.clone();
    oversized[17..21].fill(255);
    assert!(VerifiedProgram::from_canonical(&oversized).is_err());
}
#[test]
fn typed_value_bytes() {
    for v in [
        Value::Bool(false),
        Value::Bool(true),
        Value::I64(i64::MIN),
        Value::I64(i64::MAX),
        Value::U64(u64::MAX),
    ] {
        let mut b = Vec::new();
        v.encode(&mut b);
        let mut r = Reader::new(&b).unwrap();
        assert_eq!(r.value().unwrap(), v);
        r.finish().unwrap();
    }
    assert!(Reader::new(&[0, 2]).unwrap().value().is_err());
    assert!(Reader::new(&[3]).unwrap().value().is_err());
}
#[test]
fn malformed_json_and_assembly() {
    let base = r#"{"format":"janus-program-v1","registers":["i64"],"heap":{"type":"i64","capacity":0,"default":{"i64":"0"}},"channels":[],"instructions":[{"op":"CONST","dst":0,"value":{"i64":"1"}},{"op":"HALT"}]}"#;
    assert!(VerifiedProgram::parse(base.as_bytes()).is_ok());
    for x in [
        base.replace("\"dst\":0", "\"dst\":0,\"dst\":0"),
        base.replace("\"op\":\"CONST\"", "\"op\":\"CONST\",\"op\":\"CONST\""),
        base.replace("\"i64\":\"1\"", "\"i64\":\"1\",\"i64\":\"1\""),
        base.replace("\"i64\":\"1\"", "\"i64\":1"),
        base.replace("\"i64\":\"1\"", "\"i64\":\"01\""),
        base.replace("\"i64\":\"1\"", "\"i64\":\"+1\""),
        base.replace("\"i64\":\"1\"", "\"i64\":\"9223372036854775808\""),
        base.replace("\"i64\":\"1\"", "\"u64\":\"1\""),
        base.replace("\"dst\":0", "\"dst\":4294967296"),
        base.replace("\"dst\":0", "\"dst\":1"),
        base.replace("\"HALT\"", "\"NOPE\""),
        base.replace("\"channels\":[]", "\"channels\":[],\"channels\":[]"),
        base.replace("\"capacity\":0", "\"capacity\":1000001"),
        base.replace("\"registers\":[\"i64\"]", "\"registers\":[\"bool\"]"),
    ] {
        assert!(VerifiedProgram::parse(x.as_bytes()).is_err(), "{x}");
    }
    for x in [
        ".heap i64 0 0\nHALT\nNOP",
        ".heap i64 0 0\nJMP missing",
        ".reg a i64\n.reg a i64\n.heap i64 0 0\nhalt",
        ".heap i64 0 0\nCONST a, 1",
        ".heap i64 0 0\nhalt,",
    ] {
        assert!(assembly::compile(x).is_err(), "{x}");
    }
}
#[test]
fn bounded_parser_mutation_smoke() {
    let p = assembly::compile(".reg a i64\n.heap i64 8 0\nconst a, 5\nhalt").unwrap();
    let b = p.canonical_bytes();
    let j = serde_json::to_vec(p.program()).unwrap();
    let mut seed = 99u64;
    for _ in 0..8192 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        for src in [&b, &j] {
            let mut x = src.clone();
            let at = (seed as usize) % x.len();
            x[at] ^= (seed >> 32) as u8;
            if src == &b {
                if let Ok(q) = VerifiedProgram::from_canonical(&x) {
                    assert_eq!(q.canonical_bytes(), x);
                }
            } else if let Ok(q) = VerifiedProgram::parse(&x) {
                assert_eq!(
                    VerifiedProgram::from_canonical(&q.canonical_bytes()).unwrap(),
                    q
                );
            }
        }
    }
}

use janus_exact::{Error, Int, Limits, Op, Path, Rational, Scalar};
use std::cmp::Ordering;

fn int(s: &str) -> Int {
    Int::parse(s, Limits::default()).unwrap()
}
fn rat(n: &str, d: &str) -> Rational {
    Rational::new(int(n), int(d), Limits::default()).unwrap()
}
#[test]
fn integer_signed_division_and_arbitrary_precision() {
    let l = Limits::default();
    let a = int("340282366920938463463374607431768211456");
    assert_eq!(a.bits(), 129);
    assert_eq!(
        a.binary(&a, Op::Mul, l).unwrap().decimal(),
        "115792089237316195423570985008687907853269984665640564039457584007913129639936"
    );
    for (a, b, q, r) in [
        ("-17", "5", "-3", "-2"),
        ("17", "-5", "-3", "2"),
        ("-17", "-5", "3", "-2"),
    ] {
        assert_eq!(int(a).binary(&int(b), Op::Div, l).unwrap(), int(q));
        assert_eq!(int(a).binary(&int(b), Op::Rem, l).unwrap(), int(r));
    }
    assert_eq!(
        int("1").binary(&int("0"), Op::Div, l),
        Err(Error::DivideByZero)
    );
    assert_eq!(
        int("0").binary(&int("0"), Op::Rem, l),
        Err(Error::DivideByZero)
    );
}
#[test]
fn rational_normalization_and_faults() {
    let l = Limits::default();
    assert_eq!(rat("6", "-8"), rat("-3", "4"));
    assert_eq!(rat("0", "-999"), rat("0", "1"));
    assert_eq!(
        rat("1", "3")
            .binary(&rat("1", "6"), Op::Add, Path::Reference, l)
            .unwrap(),
        rat("1", "2")
    );
    assert_eq!(
        rat("-7", "3")
            .binary(&rat("-14", "9"), Op::Div, Path::Reduced, l)
            .unwrap(),
        rat("3", "2")
    );
    assert_eq!(
        rat("-1", "3").compare(&rat("-1", "4"), l).unwrap(),
        Ordering::Less
    );
    assert_eq!(
        rat("1", "1").binary(&rat("0", "1"), Op::Div, Path::Reduced, l),
        Err(Error::DivideByZero)
    );
    assert_eq!(
        rat("1", "1").binary(&rat("1", "1"), Op::Rem, Path::Reference, l),
        Err(Error::Type)
    );
    assert_eq!(Rational::parse("2", "4", l), Err(Error::Invalid));
    assert_eq!(Rational::parse("0", "2", l), Err(Error::Invalid));
}
#[test]
fn canonical_codec_rejects_noncanonical_values() {
    let l = Limits::default();
    let cases = [
        (Scalar::Bigint(int("0")), vec![3, 0, 0, 0, 0, 0]),
        (Scalar::Bigint(int("-256")), vec![3, 2, 0, 0, 0, 2, 1, 0]),
        (
            Scalar::Rational(rat("-1", "2")),
            vec![4, 2, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 2],
        ),
    ];
    for (value, expected) in cases {
        let mut b = Vec::new();
        value.encode(&mut b);
        assert_eq!(b, expected);
        assert_eq!(Scalar::decode(&b, l).unwrap(), value);
        for n in 0..b.len() {
            assert!(Scalar::decode(&b[..n], l).is_err());
        }
        b.push(0);
        assert!(Scalar::decode(&b, l).is_err());
        let json = serde_json::to_string(&value).unwrap();
        assert_eq!(serde_json::from_str::<Scalar>(&json).unwrap(), value);
    }
    for bad in [
        vec![3, 1, 0, 0, 0, 1, 0],
        vec![3, 2, 0, 0, 0, 0],
        vec![3, 1, 255, 255, 255, 255],
        vec![4, 1, 0, 0, 0, 1, 2, 1, 0, 0, 0, 1, 4],
    ] {
        assert!(Scalar::decode(&bad, l).is_err());
    }
    for bad in ["+1", "01", "-0", " 1", "1 ", ""] {
        assert!(Int::parse(bad, l).is_err());
    }
    assert!(
        serde_json::from_str::<Scalar>(r#"{"rational":{"numerator":"2","denominator":"4"}}"#)
            .is_err()
    );
}
#[test]
fn checked_work_and_width_budgets_are_host_errors() {
    let l = Limits {
        max_bits: 8,
        max_work: 100_000,
    };
    let x = Int::parse("255", l).unwrap();
    assert_eq!(x.binary(&int("1"), Op::Add, l), Err(Error::Limit));
    assert_eq!(x.binary(&x, Op::Sub, l).unwrap(), int("0"));
    assert_eq!(Int::parse("256", l), Err(Error::Limit));
    let limited = Limits {
        max_bits: 8,
        max_work: 0,
    };
    assert_eq!(x.binary(&x, Op::Mul, limited), Err(Error::Limit));
    assert_eq!(
        rat("3", "7").binary(&rat("5", "11"), Op::Mul, Path::Reference, limited),
        Err(Error::Limit)
    );
}
#[test]
fn direct_and_cross_cancelled_paths_agree() {
    let mut seed = 123u64;
    let mut next = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        (seed >> 32) as i32
    };
    let l = Limits::default();
    for _ in 0..2048 {
        let a = rat(
            &next().to_string(),
            &(i64::from(next()).abs() + 1).to_string(),
        );
        let b = rat(
            &next().to_string(),
            &(i64::from(next()).abs() + 1).to_string(),
        );
        for op in [Op::Add, Op::Sub, Op::Mul, Op::Div] {
            assert_eq!(
                a.binary(&b, op, Path::Reference, l),
                a.binary(&b, op, Path::Reduced, l)
            );
        }
    }
}

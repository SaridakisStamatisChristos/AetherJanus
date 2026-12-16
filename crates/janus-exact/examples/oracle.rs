use janus_exact::{Int, Limits, Op, Path, Rational, Scalar};
use std::io::{self, BufRead};
fn main() {
    let limits = Limits::default();
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let data: Vec<String> = serde_json::from_str(&line).unwrap();
        let op = match data[0].as_str() {
            "add" => Op::Add,
            "sub" => Op::Sub,
            "mul" => Op::Mul,
            "div" => Op::Div,
            "rem" => Op::Rem,
            _ => panic!("invalid oracle op"),
        };
        let result = if data.len() == 3 {
            let a = Int::parse(&data[1], limits).unwrap();
            let b = Int::parse(&data[2], limits).unwrap();
            a.binary(&b, op, limits).map(Scalar::Bigint)
        } else {
            let a = Rational::parse(&data[1], &data[2], limits).unwrap();
            let b = Rational::parse(&data[3], &data[4], limits).unwrap();
            let r = a.binary(&b, op, Path::Reference, limits);
            assert_eq!(r, a.binary(&b, op, Path::Reduced, limits));
            r.map(Scalar::Rational)
        };
        println!(
            "{}",
            match result {
                Ok(v) => serde_json::to_string(&v).unwrap(),
                Err(e) => serde_json::json!({"error":format!("{e:?}")}).to_string(),
            }
        );
    }
}

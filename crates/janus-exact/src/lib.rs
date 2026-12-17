#![forbid(unsafe_code)]
//! Exact scalar foundations. Integration into the guest Value/trace model is separate.
use num_bigint::{BigInt, Sign};
use num_integer::Integer;
use num_traits::Zero;
use serde::{de::Error as _, Deserialize, Deserializer, Serialize, Serializer};
use std::{cmp::Ordering, sync::Arc};

pub const MAX_BITS: u64 = 1_048_576;
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Limits {
    pub max_bits: u64,
    pub max_work: u64,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            max_bits: 65_536,
            max_work: 1 << 34,
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    Invalid,
    Limit,
    DivideByZero,
    Type,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Path {
    Reference,
    Reduced,
}
type Result<T> = std::result::Result<T, Error>;
fn valid_bit_limit(max_bits: u64) -> bool {
    max_bits != 0 && max_bits <= MAX_BITS
}

fn within_work_budget(a: u64, b: u64, factor: u64, max_work: u64) -> bool {
    let a = if a == 0 { 1 } else { a };
    let b = if b == 0 { 1 } else { b };
    let pair = match a.checked_mul(b) {
        Some(n) => n,
        None => return false,
    };
    match pair.checked_mul(factor) {
        Some(work) => work <= max_work,
        None => false,
    }
}

fn bigint_work_shape(a: u64, b: u64, op: Op) -> (u64, u64) {
    match op {
        Op::Add | Op::Sub => (if a >= b { a } else { b }, 1),
        Op::Mul | Op::Div | Op::Rem => (a, b),
    }
}

fn magnitude_bits(length: u32, first: u8) -> u64 {
    if length == 0 || first == 0 {
        return 0;
    }
    let top = if first >= 128 {
        8
    } else if first >= 64 {
        7
    } else if first >= 32 {
        6
    } else if first >= 16 {
        5
    } else if first >= 8 {
        4
    } else if first >= 4 {
        3
    } else if first >= 2 {
        2
    } else {
        1
    };
    (u64::from(length) - 1) * 8 + top
}

impl Limits {
    fn check(self) -> Result<()> {
        if !valid_bit_limit(self.max_bits) {
            Err(Error::Limit)
        } else {
            Ok(())
        }
    }
    fn value(self, x: &BigInt) -> Result<()> {
        self.check()?;
        if x.bits() > self.max_bits {
            Err(Error::Limit)
        } else {
            Ok(())
        }
    }
    fn work(self, a: u64, b: u64, factor: u64) -> Result<()> {
        self.check()?;
        if !within_work_budget(a, b, factor, self.max_work) {
            Err(Error::Limit)
        } else {
            Ok(())
        }
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Int(Arc<BigInt>);
impl Int {
    pub fn zero() -> Self {
        Self(Arc::new(BigInt::zero()))
    }
    pub fn one() -> Self {
        Self(Arc::new(BigInt::from(1u8)))
    }
    pub fn from_bigint(x: BigInt, limits: Limits) -> Result<Self> {
        limits.value(&x)?;
        Ok(Self(Arc::new(x)))
    }
    pub fn parse(s: &str, limits: Limits) -> Result<Self> {
        limits.check()?;
        // A decimal digit contributes at least one binary bit, except the sign.
        if s.len() as u64 > limits.max_bits + 2 {
            return Err(Error::Limit);
        }
        let x: BigInt = s.parse().map_err(|_| Error::Invalid)?;
        if x.to_string() != s {
            return Err(Error::Invalid);
        }
        Self::from_bigint(x, limits)
    }
    pub fn bits(&self) -> u64 {
        self.0.bits()
    }
    pub fn decimal(&self) -> String {
        self.0.to_string()
    }
    pub fn is_zero(&self) -> bool {
        self.0.is_zero()
    }
    pub fn compare(&self, rhs: &Self) -> Ordering {
        self.0.cmp(&rhs.0)
    }
    pub fn neg(&self, limits: Limits) -> Result<Self> {
        limits.value(&self.0)?;
        Self::from_bigint(-self.0.as_ref(), limits)
    }
    pub fn binary(&self, rhs: &Self, op: Op, limits: Limits) -> Result<Self> {
        let (a, b) = (self.0.as_ref(), rhs.0.as_ref());
        limits.value(a)?;
        limits.value(b)?;
        if matches!(op, Op::Div | Op::Rem) && b.is_zero() {
            return Err(Error::DivideByZero);
        }
        let (left, right) = bigint_work_shape(a.bits(), b.bits(), op);
        limits.work(left, right, 1)?;
        let x = match op {
            Op::Add => a + b,
            Op::Sub => a - b,
            Op::Mul => a * b,
            Op::Div => a / b,
            Op::Rem => a % b,
        };
        Self::from_bigint(x, limits)
    }
}
impl Serialize for Int {
    fn serialize<S: Serializer>(&self, s: S) -> std::result::Result<S::Ok, S::Error> {
        s.serialize_str(&self.decimal())
    }
}
impl<'de> Deserialize<'de> for Int {
    fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
        let s = String::deserialize(d)?;
        Self::parse(
            &s,
            Limits {
                max_bits: MAX_BITS,
                max_work: u64::MAX,
            },
        )
        .map_err(|e| D::Error::custom(format!("{e:?}")))
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Rational {
    numerator: Int,
    denominator: Int,
}
impl Rational {
    pub fn zero() -> Self {
        Self {
            numerator: Int::zero(),
            denominator: Int::one(),
        }
    }
    /// Normalize sign, reduce by gcd, and canonicalize zero to 0/1.
    pub fn new(n: Int, d: Int, limits: Limits) -> Result<Self> {
        limits.value(&n.0)?;
        limits.value(&d.0)?;
        Self::normalize(n.0.as_ref().clone(), d.0.as_ref().clone(), limits)
    }
    fn normalize(mut n: BigInt, mut d: BigInt, limits: Limits) -> Result<Self> {
        limits.check()?;
        // Products from validated inputs have at most 2*max_bits+1 bits.
        if n.bits() > 2 * limits.max_bits + 1 || d.bits() > 2 * limits.max_bits + 1 {
            return Err(Error::Limit);
        }
        if d.is_zero() {
            return Err(Error::DivideByZero);
        }
        limits.work(n.bits(), d.bits(), 4)?;
        if d.sign() == Sign::Minus {
            n = -n;
            d = -d;
        }
        let g = n.gcd(&d);
        n /= &g;
        d /= g;
        Ok(Self {
            numerator: Int::from_bigint(n, limits)?,
            denominator: Int::from_bigint(d, limits)?,
        })
    }
    pub fn numerator(&self) -> &Int {
        &self.numerator
    }
    pub fn denominator(&self) -> &Int {
        &self.denominator
    }
    pub fn is_zero(&self) -> bool {
        self.numerator.is_zero()
    }
    fn validate(&self, limits: Limits) -> Result<()> {
        limits.value(&self.numerator.0)?;
        limits.value(&self.denominator.0)
    }
    pub fn parse(n: &str, d: &str, limits: Limits) -> Result<Self> {
        let n = Int::parse(n, limits)?;
        let d = Int::parse(d, limits)?;
        let result = Self::new(n.clone(), d.clone(), limits)?;
        if result.numerator != n || result.denominator != d {
            return Err(Error::Invalid);
        }
        Ok(result)
    }
    pub fn neg(&self, limits: Limits) -> Result<Self> {
        self.validate(limits)?;
        Ok(Self {
            numerator: self.numerator.neg(limits)?,
            denominator: self.denominator.clone(),
        })
    }
    pub fn compare(&self, rhs: &Self, limits: Limits) -> Result<Ordering> {
        self.validate(limits)?;
        rhs.validate(limits)?;
        let (a, b, c, d) = (
            self.numerator.0.as_ref(),
            self.denominator.0.as_ref(),
            rhs.numerator.0.as_ref(),
            rhs.denominator.0.as_ref(),
        );
        limits.work(a.bits().max(b.bits()), c.bits().max(d.bits()), 2)?;
        Ok((a * d).cmp(&(c * b)))
    }
    /// Reference uses direct cross products; reduced path uses cancellation before multiplication.
    /// Both enforce the same conservative per-operation preflight and final result limits.
    pub fn binary(&self, rhs: &Self, op: Op, path: Path, limits: Limits) -> Result<Self> {
        self.validate(limits)?;
        rhs.validate(limits)?;
        if op == Op::Rem {
            return Err(Error::Type);
        }
        if op == Op::Div && rhs.is_zero() {
            return Err(Error::DivideByZero);
        }
        let (a, b, c, d) = (
            self.numerator.0.as_ref(),
            self.denominator.0.as_ref(),
            rhs.numerator.0.as_ref(),
            rhs.denominator.0.as_ref(),
        );
        // Shared conservative preflight bounds the direct-path intermediates even in the reduced path.
        let width = a.bits().max(b.bits()).max(c.bits()).max(d.bits()).max(1);
        limits.work(width, width, 64)?;
        let (n, den) = match (path, op) {
            (Path::Reference, Op::Add) => (a * d + c * b, b * d),
            (Path::Reference, Op::Sub) => (a * d - c * b, b * d),
            (Path::Reference, Op::Mul) => (a * c, b * d),
            (Path::Reference, Op::Div) => (a * d, b * c),
            (Path::Reduced, Op::Add | Op::Sub) => {
                let g = b.gcd(d);
                let bd = b / &g;
                let dd = d / &g;
                let n = if op == Op::Add {
                    a * &dd + c * &bd
                } else {
                    a * &dd - c * &bd
                };
                (n, &bd * d)
            }
            (Path::Reduced, Op::Mul | Op::Div) => {
                let (c, d) = if op == Op::Div { (d, c) } else { (c, d) };
                let g = a.gcd(d);
                let h = c.gcd(b);
                ((a / &g) * (c / &h), (b / &h) * (d / &g))
            }
            (_, Op::Rem) => return Err(Error::Type),
        };
        Self::normalize(n, den, limits)
    }
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct RationalWire {
    numerator: Int,
    denominator: Int,
}
impl Serialize for Rational {
    fn serialize<S: Serializer>(&self, s: S) -> std::result::Result<S::Ok, S::Error> {
        RationalWire {
            numerator: self.numerator.clone(),
            denominator: self.denominator.clone(),
        }
        .serialize(s)
    }
}
impl<'de> Deserialize<'de> for Rational {
    fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
        let w = RationalWire::deserialize(d)?;
        let q = Self::new(
            w.numerator.clone(),
            w.denominator.clone(),
            Limits {
                max_bits: MAX_BITS,
                max_work: u64::MAX,
            },
        )
        .map_err(|e| D::Error::custom(format!("{e:?}")))?;
        if q.numerator != w.numerator || q.denominator != w.denominator {
            return Err(D::Error::custom("noncanonical rational"));
        }
        Ok(q)
    }
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Scalar {
    Bigint(Int),
    Rational(Rational),
}
fn put(x: &Int, b: &mut Vec<u8>) {
    let (sign, mag) = x.0.to_bytes_be();
    b.push(match sign {
        Sign::NoSign => 0,
        Sign::Plus => 1,
        Sign::Minus => 2,
    });
    // num-bigint represents zero with a zero byte; canonical format uses empty magnitude.
    let mag = if sign == Sign::NoSign {
        &[][..]
    } else {
        &mag[..]
    };
    b.extend((mag.len() as u32).to_be_bytes());
    b.extend(mag);
}
fn take<'a>(b: &mut &'a [u8], n: usize) -> Result<&'a [u8]> {
    if n > b.len() {
        return Err(Error::Invalid);
    }
    let (h, t) = b.split_at(n);
    *b = t;
    Ok(h)
}
fn get(b: &mut &[u8], limits: Limits) -> Result<Int> {
    limits.check()?;
    let tag = take(b, 1)?[0];
    let n = u32::from_be_bytes(take(b, 4)?.try_into().map_err(|_| Error::Invalid)?) as usize;
    if n as u64 > limits.max_bits.div_ceil(8) {
        return Err(Error::Limit);
    }
    let mag = take(b, n)?;
    let sign = match (tag, mag.first()) {
        (0, None) => Sign::NoSign,
        (1, Some(&x)) if x != 0 => Sign::Plus,
        (2, Some(&x)) if x != 0 => Sign::Minus,
        _ => return Err(Error::Invalid),
    };
    if let Some(&first) = mag.first() {
        if magnitude_bits(n as u32, first) > limits.max_bits {
            return Err(Error::Limit);
        }
    }
    Int::from_bigint(BigInt::from_bytes_be(sign, mag), limits)
}
impl Scalar {
    pub fn encode(&self, b: &mut Vec<u8>) {
        match self {
            Self::Bigint(x) => {
                b.push(3);
                put(x, b);
            }
            Self::Rational(q) => {
                b.push(4);
                put(q.numerator(), b);
                put(q.denominator(), b);
            }
        }
    }
    /// Decode one self-delimiting canonical scalar from a larger buffer.
    pub fn decode_prefix(b: &mut &[u8], limits: Limits) -> Result<Self> {
        let result = match take(b, 1)?[0] {
            3 => Self::Bigint(get(b, limits)?),
            4 => {
                let n = get(b, limits)?;
                let d = get(b, limits)?;
                let q = Rational::new(n.clone(), d.clone(), limits)?;
                if q.numerator != n || q.denominator != d {
                    return Err(Error::Invalid);
                }
                Self::Rational(q)
            }
            _ => return Err(Error::Invalid),
        };
        Ok(result)
    }
    /// Decode exactly one canonical scalar; trailing bytes rejected.
    pub fn decode(mut b: &[u8], limits: Limits) -> Result<Self> {
        let result = Self::decode_prefix(&mut b, limits)?;
        if !b.is_empty() {
            return Err(Error::Invalid);
        }
        Ok(result)
    }
}

#[cfg(test)]
mod omega_dependency_tests {
    use super::*;

    #[test]
    fn canonical_magnitude_width_matches_dependency() {
        for length in [1u32, 2, 4, 33, 257] {
            for first in 1u8..=255 {
                let mut bytes = vec![0; length as usize];
                bytes[0] = first;
                let x = BigInt::from_bytes_be(Sign::Plus, &bytes);
                assert_eq!(magnitude_bits(length, first), x.bits());
                assert_eq!(magnitude_bits(length, first), (-x).bits());
            }
        }
    }

    #[test]
    fn signed_bigint_operations_match_bounded_integer_oracle() {
        let limits = Limits::default();
        for a in -32i128..=32 {
            for b in -32i128..=32 {
                let x = Int::from_bigint(BigInt::from(a), limits).unwrap();
                let y = Int::from_bigint(BigInt::from(b), limits).unwrap();
                for op in [Op::Add, Op::Sub, Op::Mul, Op::Div, Op::Rem] {
                    let actual = x.binary(&y, op, limits);
                    let expected = match op {
                        Op::Add => Some(a + b),
                        Op::Sub => Some(a - b),
                        Op::Mul => Some(a * b),
                        Op::Div => a.checked_div(b),
                        Op::Rem => a.checked_rem(b),
                    };
                    match expected {
                        Some(value) => {
                            assert_eq!(actual.unwrap().decimal(), value.to_string());
                        }
                        None => assert_eq!(actual, Err(Error::DivideByZero)),
                    }
                }
            }
        }
    }

    #[test]
    fn rational_paths_agree_at_work_and_result_boundaries() {
        let make = |n: i64, d: i64| {
            let limits = Limits::default();
            let int = |x: i64| Int::from_bigint(BigInt::from(x), limits).unwrap();
            Rational::new(int(n), int(d), limits).unwrap()
        };
        let values = [
            make(0, 1),
            make(1, 1),
            make(-1, 1),
            make(-7, 12),
            make(5, 18),
            make(12, 7),
            make(255, 256),
            make(256, 255),
            make(i64::MAX, 2),
            make(i64::MIN, 3),
        ];
        for x in &values {
            for y in &values {
                let w = [
                    x.numerator.0.bits(),
                    x.denominator.0.bits(),
                    y.numerator.0.bits(),
                    y.denominator.0.bits(),
                ]
                .into_iter()
                .max()
                .unwrap();
                let cost = w * w * 64;
                for op in [Op::Add, Op::Sub, Op::Mul, Op::Div, Op::Rem] {
                    for max_bits in [w, 2 * w + 1] {
                        for max_work in [cost - 1, cost, cost + 1] {
                            let limits = Limits { max_bits, max_work };
                            let direct = x.binary(y, op, Path::Reference, limits);
                            let reduced = x.binary(y, op, Path::Reduced, limits);
                            assert_eq!(direct, reduced, "{x:?} {op:?} {y:?} {limits:?}");
                            if op == Op::Rem {
                                assert_eq!(direct, Err(Error::Type));
                            } else if op == Op::Div && y.is_zero() {
                                assert_eq!(direct, Err(Error::DivideByZero));
                            } else if max_work < cost {
                                assert_eq!(direct, Err(Error::Limit));
                            } else if max_bits > w {
                                assert!(direct.is_ok());
                            }
                        }
                    }
                }
            }
        }
    }
}

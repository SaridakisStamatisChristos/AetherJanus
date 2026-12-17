#![forbid(unsafe_code)]
//! Typed guest programs: values, instructions, validation and canonical encodings.
//!
//! A program is a fixed set of typed registers, one typed heap with a capacity
//! and default value, typed output channels and a list of instructions.
//! [`VerifiedProgram`] is the only way to obtain an executable program: it is
//! produced by [`VerifiedProgram::parse`] (JSON), [`VerifiedProgram::from_canonical`]
//! (the canonical binary encoding) or [`assembly::compile`] (text assembly),
//! and each of these checks types, register and channel references and jump
//! targets before returning.
//!
//! Every program and value has exactly one canonical byte encoding, and
//! decoding accepts only that encoding, so equal bytes mean equal programs.
//! Digests used elsewhere (state identity, problem identity) are SHA-256 over
//! these encodings. Exact `bigint` and `rational` values come from
//! [`exact`] (re-exported `janus-exact`) and are bounded by [`EXACT_LIMITS`].
pub mod assembly;
pub mod decode;
pub use janus_exact as exact;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

pub fn sha256(bytes: &[u8]) -> [u8; 32] {
    Sha256::digest(bytes).into()
}

pub const VERSION: &str = "janus-program-v1";
pub const EXACT_VERSION: &str = "janus-program-v2";
/// Fixed exact-guest policy; changing it requires a new semantic version.
pub const EXACT_LIMITS: exact::Limits = exact::Limits {
    max_bits: 65_536,
    max_work: 1 << 34,
};
pub const MAX_JSON: usize = 16 * 1024 * 1024;
pub const MAX_REGISTERS: usize = 65536;
pub const MAX_INSTRUCTIONS: usize = 1_000_000;
pub const MAX_HEAP: u32 = 1_000_000;
pub const MAX_CHANNELS: usize = 65536;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Ty {
    Bool,
    I64,
    U64,
    Bigint,
    Rational,
}
impl Ty {
    pub fn zero(self) -> Value {
        match self {
            Self::Bool => Value::Bool(false),
            Self::I64 => Value::I64(0),
            Self::U64 => Value::U64(0),
            Self::Bigint => Value::Bigint(exact::Int::zero()),
            Self::Rational => Value::Rational(exact::Rational::zero()),
        }
    }
    fn tag(self) -> u8 {
        match self {
            Self::Bool => 0,
            Self::I64 => 1,
            Self::U64 => 2,
            Self::Bigint => 3,
            Self::Rational => 4,
        }
    }
    fn numeric(self) -> bool {
        self != Self::Bool
    }
    pub fn is_exact(self) -> bool {
        matches!(self, Self::Bigint | Self::Rational)
    }
    fn bitwise(self) -> bool {
        matches!(self, Self::Bool | Self::I64 | Self::U64)
    }
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Value {
    Bool(bool),
    #[serde(with = "signed")]
    I64(i64),
    #[serde(with = "unsigned")]
    U64(u64),
    Bigint(exact::Int),
    Rational(exact::Rational),
}
macro_rules! decimal {
    ($module:ident, $ty:ty) => {
        mod $module {
            use serde::{de::Error, Deserialize, Deserializer, Serializer};
            pub fn serialize<S: Serializer>(v: &$ty, s: S) -> Result<S::Ok, S::Error> {
                s.serialize_str(&v.to_string())
            }
            pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<$ty, D::Error> {
                let s = String::deserialize(d)?;
                let v: $ty = s.parse().map_err(D::Error::custom)?;
                if v.to_string() != s {
                    return Err(D::Error::custom("noncanonical decimal"));
                }
                Ok(v)
            }
        }
    };
}
decimal!(signed, i64);
decimal!(unsigned, u64);
impl Value {
    pub fn ty(&self) -> Ty {
        match self {
            Self::Bool(_) => Ty::Bool,
            Self::I64(_) => Ty::I64,
            Self::U64(_) => Ty::U64,
            Self::Bigint(_) => Ty::Bigint,
            Self::Rational(_) => Ty::Rational,
        }
    }
    pub fn encode(&self, b: &mut Vec<u8>) {
        match self {
            Self::Bigint(x) => exact::Scalar::Bigint(x.clone()).encode(b),
            Self::Rational(x) => exact::Scalar::Rational(x.clone()).encode(b),
            _ => {
                b.push(self.ty().tag());
                match self {
                    Self::Bool(x) => b.push(u8::from(*x)),
                    Self::I64(x) => b.extend(x.to_be_bytes()),
                    Self::U64(x) => b.extend(x.to_be_bytes()),
                    _ => unreachable!(),
                }
            }
        }
    }
    /// Conservative payload charge, deliberately counts shared magnitudes repeatedly.
    pub fn dynamic_bytes(&self) -> usize {
        match self {
            Self::Bigint(x) => 64 + x.bits().div_ceil(8) as usize,
            Self::Rational(x) => {
                128 + (x.numerator().bits().div_ceil(8) + x.denominator().bits().div_ceil(8))
                    as usize
            }
            _ => 0,
        }
    }
    pub fn within_guest_limits(&self) -> bool {
        match self {
            Self::Bigint(x) => x.bits() <= EXACT_LIMITS.max_bits,
            Self::Rational(x) => {
                x.numerator().bits() <= EXACT_LIMITS.max_bits
                    && x.denominator().bits() <= EXACT_LIMITS.max_bits
            }
            _ => true,
        }
    }
    pub fn compare(&self, rhs: &Self) -> Result<std::cmp::Ordering, exact::Error> {
        Ok(match (self, rhs) {
            (Self::Bool(a), Self::Bool(b)) => a.cmp(b),
            (Self::I64(a), Self::I64(b)) => a.cmp(b),
            (Self::U64(a), Self::U64(b)) => a.cmp(b),
            (Self::Bigint(a), Self::Bigint(b)) => a.compare(b),
            (Self::Rational(a), Self::Rational(b)) => a.compare(b, EXACT_LIMITS)?,
            _ => return Err(exact::Error::Type),
        })
    }
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Heap {
    #[serde(rename = "type")]
    pub ty: Ty,
    pub capacity: u32,
    pub default: Value,
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Channel {
    pub name: String,
    #[serde(rename = "type")]
    pub ty: Ty,
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields, tag = "op", rename_all = "UPPERCASE")]
pub enum Instr {
    Nop {},
    Const {
        dst: u32,
        value: Value,
    },
    Mov {
        dst: u32,
        src: u32,
    },
    Add {
        dst: u32,
        lhs: u32,
        rhs: u32,
    },
    Sub {
        dst: u32,
        lhs: u32,
        rhs: u32,
    },
    Mul {
        dst: u32,
        lhs: u32,
        rhs: u32,
    },
    Div {
        dst: u32,
        lhs: u32,
        rhs: u32,
    },
    Rem {
        dst: u32,
        lhs: u32,
        rhs: u32,
    },
    Neg {
        dst: u32,
        src: u32,
    },
    And {
        dst: u32,
        lhs: u32,
        rhs: u32,
    },
    Or {
        dst: u32,
        lhs: u32,
        rhs: u32,
    },
    Xor {
        dst: u32,
        lhs: u32,
        rhs: u32,
    },
    Not {
        dst: u32,
        src: u32,
    },
    Shl {
        dst: u32,
        value: u32,
        count: u32,
    },
    Shr {
        dst: u32,
        value: u32,
        count: u32,
    },
    Eq {
        dst: u32,
        lhs: u32,
        rhs: u32,
    },
    Ne {
        dst: u32,
        lhs: u32,
        rhs: u32,
    },
    Lt {
        dst: u32,
        lhs: u32,
        rhs: u32,
    },
    Le {
        dst: u32,
        lhs: u32,
        rhs: u32,
    },
    Gt {
        dst: u32,
        lhs: u32,
        rhs: u32,
    },
    Ge {
        dst: u32,
        lhs: u32,
        rhs: u32,
    },
    Select {
        dst: u32,
        cond: u32,
        yes: u32,
        no: u32,
    },
    Load {
        dst: u32,
        index: u32,
    },
    Store {
        index: u32,
        src: u32,
    },
    Read {
        dst: u32,
        channel: u32,
    },
    Emit {
        channel: u32,
        src: u32,
    },
    Jmp {
        target: u32,
    },
    Br {
        cond: u32,
        yes: u32,
        no: u32,
    },
    Assert {
        cond: u32,
    },
    Halt {},
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Program {
    pub format: String,
    pub registers: Vec<Ty>,
    pub heap: Heap,
    pub channels: Vec<Channel>,
    pub instructions: Vec<Instr>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VerifiedProgram {
    program: Program,
    digest: [u8; 32],
}
impl VerifiedProgram {
    pub fn from_canonical(bytes: &[u8]) -> decode::Result<Self> {
        decode::program(bytes)
    }
    pub fn parse(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() > MAX_JSON {
            return Err("program input limit".into());
        }
        let p: Program = serde_json::from_slice(bytes).map_err(|e| e.to_string())?;
        Self::verify(p)
    }
    pub fn verify(p: Program) -> Result<Self, String> {
        if !matches!(p.format.as_str(), VERSION | EXACT_VERSION)
            || (p.format == VERSION
                && (p.registers.iter().any(|t| t.is_exact())
                    || p.heap.ty.is_exact()
                    || p.channels.iter().any(|c| c.ty.is_exact())))
            || !p.heap.default.within_guest_limits()
            || p.registers.len() > MAX_REGISTERS
            || p.instructions.is_empty()
            || p.instructions.len() > MAX_INSTRUCTIONS
            || p.heap.capacity > MAX_HEAP
            || p.heap.default.ty() != p.heap.ty
            || p.channels.len() > MAX_CHANNELS
        {
            return Err("invalid program manifest".into());
        }
        let mut names = std::collections::BTreeSet::new();
        for ch in &p.channels {
            if ch.name.is_empty() || ch.name.len() > 256 || !names.insert(&ch.name) {
                return Err("invalid or duplicate channel".into());
            }
        }
        for (pc, ins) in p.instructions.iter().enumerate() {
            if !matches!(
                ins,
                Instr::Halt { .. } | Instr::Jmp { .. } | Instr::Br { .. }
            ) && pc + 1 == p.instructions.len()
            {
                return Err(format!("invalid fallthrough at {pc}"));
            }
            check(&p, ins).map_err(|e| format!("pc {pc}: {e}"))?;
        }
        let dynamic = p
            .instructions
            .iter()
            .filter_map(|i| {
                if let Instr::Const { value, .. } = i {
                    Some(value.dynamic_bytes())
                } else {
                    None
                }
            })
            .try_fold(p.heap.default.dynamic_bytes(), usize::checked_add)
            .ok_or("exact program payload overflow")?;
        if dynamic > 16 * 1024 * 1024 {
            return Err("exact program payload limit".into());
        }
        let canonical = p.canonical_bytes();
        if canonical.len() > decode::MAX_BINARY {
            return Err("canonical program limit".into());
        }
        let digest = Sha256::digest(canonical).into();
        Ok(Self { program: p, digest })
    }
    pub fn program(&self) -> &Program {
        &self.program
    }
    pub fn digest(&self) -> [u8; 32] {
        self.digest
    }
    pub fn canonical_bytes(&self) -> Vec<u8> {
        self.program.canonical_bytes()
    }
    pub fn digest_hex(&self) -> String {
        self.digest
            .iter()
            .fold(String::with_capacity(64), |mut out, b| {
                use std::fmt::Write;
                write!(&mut out, "{b:02x}").expect("writing to String cannot fail");
                out
            })
    }
}
fn check(p: &Program, i: &Instr) -> Result<(), String> {
    use Instr::*;
    let r = |n: u32| {
        p.registers
            .get(n as usize)
            .copied()
            .ok_or_else(|| format!("invalid register {n}"))
    };
    let c = |n: u32| {
        p.channels
            .get(n as usize)
            .map(|c| c.ty)
            .ok_or_else(|| format!("invalid channel {n}"))
    };
    let target = |n: u32| (n as usize) < p.instructions.len();
    let same3 = |a, b, d| -> Result<bool, String> { Ok(r(a)? == r(b)? && r(b)? == r(d)?) };
    let valid = match i.clone() {
        Nop { .. } | Halt { .. } => true,
        Const { dst, value } => r(dst)? == value.ty() && value.within_guest_limits(),
        Mov { dst, src } => r(dst)? == r(src)?,
        Not { dst, src } => r(dst)? == r(src)? && r(dst)?.bitwise(),
        Neg { dst, src } => {
            r(dst)? == r(src)? && matches!(r(dst)?, Ty::I64 | Ty::Bigint | Ty::Rational)
        }
        Add { dst, lhs, rhs }
        | Sub { dst, lhs, rhs }
        | Mul { dst, lhs, rhs }
        | Div { dst, lhs, rhs } => same3(dst, lhs, rhs)? && r(dst)?.numeric(),
        Rem { dst, lhs, rhs } => {
            same3(dst, lhs, rhs)? && matches!(r(dst)?, Ty::I64 | Ty::U64 | Ty::Bigint)
        }
        And { dst, lhs, rhs } | Or { dst, lhs, rhs } | Xor { dst, lhs, rhs } => {
            same3(dst, lhs, rhs)? && r(dst)?.bitwise()
        }
        Shl { dst, value, count } | Shr { dst, value, count } => {
            r(dst)? == r(value)? && matches!(r(dst)?, Ty::I64 | Ty::U64) && r(count)? == Ty::U64
        }
        Eq { dst, lhs, rhs } | Ne { dst, lhs, rhs } => r(dst)? == Ty::Bool && r(lhs)? == r(rhs)?,
        Lt { dst, lhs, rhs }
        | Le { dst, lhs, rhs }
        | Gt { dst, lhs, rhs }
        | Ge { dst, lhs, rhs } => r(dst)? == Ty::Bool && r(lhs)? == r(rhs)? && r(lhs)?.numeric(),
        Select { dst, cond, yes, no } => r(cond)? == Ty::Bool && same3(dst, yes, no)?,
        Load { dst, index } => r(dst)? == p.heap.ty && r(index)? == Ty::U64,
        Store { index, src } => r(index)? == Ty::U64 && r(src)? == p.heap.ty,
        Read { dst, channel } => r(dst)? == c(channel)?,
        Emit { channel, src } => c(channel)? == r(src)?,
        Jmp { target: t } => target(t),
        Br { cond, yes, no } => r(cond)? == Ty::Bool && target(yes) && target(no),
        Assert { cond } => r(cond)? == Ty::Bool,
    };
    if valid {
        Ok(())
    } else {
        Err("type or control target mismatch".into())
    }
}
fn word(b: &mut Vec<u8>, x: u32) {
    b.extend(x.to_be_bytes());
}
impl Program {
    // Call only on verified/bounded program data when computing semantic identity.
    fn canonical_bytes(&self) -> Vec<u8> {
        let mut b = if self.format == EXACT_VERSION {
            b"janus:program:v2\0".to_vec()
        } else {
            b"janus:program:v1\0".to_vec()
        };
        word(&mut b, self.registers.len() as u32);
        b.extend(self.registers.iter().map(|t| t.tag()));
        b.push(self.heap.ty.tag());
        word(&mut b, self.heap.capacity);
        self.heap.default.encode(&mut b);
        word(&mut b, self.channels.len() as u32);
        for c in &self.channels {
            word(&mut b, c.name.len() as u32);
            b.extend(c.name.as_bytes());
            b.push(c.ty.tag());
        }
        word(&mut b, self.instructions.len() as u32);
        for i in &self.instructions {
            i.encode(&mut b);
        }
        b
    }
}
impl Instr {
    fn encode(&self, b: &mut Vec<u8>) {
        use Instr::*;
        let (tag, args): (u8, Vec<u32>) = match self {
            Nop { .. } => (0, vec![]),
            Const { dst, value } => {
                b.push(1);
                word(b, *dst);
                value.encode(b);
                return;
            }
            Mov { dst, src } => (2, vec![*dst, *src]),
            Add { dst, lhs, rhs } => (3, vec![*dst, *lhs, *rhs]),
            Sub { dst, lhs, rhs } => (4, vec![*dst, *lhs, *rhs]),
            Mul { dst, lhs, rhs } => (5, vec![*dst, *lhs, *rhs]),
            Div { dst, lhs, rhs } => (6, vec![*dst, *lhs, *rhs]),
            Rem { dst, lhs, rhs } => (7, vec![*dst, *lhs, *rhs]),
            Neg { dst, src } => (8, vec![*dst, *src]),
            And { dst, lhs, rhs } => (9, vec![*dst, *lhs, *rhs]),
            Or { dst, lhs, rhs } => (10, vec![*dst, *lhs, *rhs]),
            Xor { dst, lhs, rhs } => (11, vec![*dst, *lhs, *rhs]),
            Not { dst, src } => (12, vec![*dst, *src]),
            Shl { dst, value, count } => (13, vec![*dst, *value, *count]),
            Shr { dst, value, count } => (14, vec![*dst, *value, *count]),
            Eq { dst, lhs, rhs } => (15, vec![*dst, *lhs, *rhs]),
            Ne { dst, lhs, rhs } => (16, vec![*dst, *lhs, *rhs]),
            Lt { dst, lhs, rhs } => (17, vec![*dst, *lhs, *rhs]),
            Le { dst, lhs, rhs } => (18, vec![*dst, *lhs, *rhs]),
            Gt { dst, lhs, rhs } => (19, vec![*dst, *lhs, *rhs]),
            Ge { dst, lhs, rhs } => (20, vec![*dst, *lhs, *rhs]),
            Select { dst, cond, yes, no } => (21, vec![*dst, *cond, *yes, *no]),
            Load { dst, index } => (22, vec![*dst, *index]),
            Store { index, src } => (23, vec![*index, *src]),
            Read { dst, channel } => (24, vec![*dst, *channel]),
            Emit { channel, src } => (25, vec![*channel, *src]),
            Jmp { target } => (26, vec![*target]),
            Br { cond, yes, no } => (27, vec![*cond, *yes, *no]),
            Assert { cond } => (28, vec![*cond]),
            Halt { .. } => (29, vec![]),
        };
        b.push(tag);
        for a in args {
            word(b, a);
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    const P: &str = r#"{"format":"janus-program-v1","registers":["i64"],"heap":{"type":"i64","capacity":0,"default":{"i64":"0"}},"channels":[],"instructions":[{"op":"HALT"}]}"#;
    #[test]
    fn strict_json() {
        assert!(VerifiedProgram::parse(P.as_bytes()).is_ok());
        for q in [
            P.replace("\"HALT\"", "\"NOP\""),
            P.replace("\"HALT\"", "\"HALT\",\"extra\":1"),
            P.replace("\"0\"", "\"-0\""),
            P.replace("\"capacity\":0", "\"capacity\":0,\"capacity\":0"),
            P.replace("\"HALT\"", "\"JMP\",\"target\":1"),
        ] {
            assert!(VerifiedProgram::parse(q.as_bytes()).is_err(), "{q}");
        }
    }
    #[test]
    fn identity_is_not_raw_json() {
        let a = VerifiedProgram::parse(P.as_bytes()).unwrap();
        let b = VerifiedProgram::parse(format!(" \n {P}").as_bytes()).unwrap();
        assert_eq!(a.digest(), b.digest());
        assert_eq!(
            a.digest_hex(),
            "8842e887540201df13e54f4819883e6bff64c1b91d248086b6afb2541012beac"
        );
        let c = VerifiedProgram::parse(P.replace("\"capacity\":0", "\"capacity\":1").as_bytes())
            .unwrap();
        assert_ne!(a.digest(), c.digest());
    }
}

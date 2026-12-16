//! Canonical v1 byte reader. Counts are bounded before allocations.
use super::{
    exact, Channel, Heap, Instr, Program, Ty, Value, VerifiedProgram, EXACT_LIMITS, EXACT_VERSION,
    MAX_CHANNELS, MAX_HEAP, MAX_INSTRUCTIONS, MAX_REGISTERS, VERSION,
};
pub const MAX_BINARY: usize = 64 * 1024 * 1024;
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DecodeError(pub &'static str);
pub type Result<T> = std::result::Result<T, DecodeError>;
pub struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}
impl<'a> Reader<'a> {
    pub fn new(bytes: &'a [u8]) -> Result<Self> {
        if bytes.len() > MAX_BINARY {
            return Err(DecodeError("binary limit"));
        }
        Ok(Self { bytes, at: 0 })
    }
    pub fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        let end = self
            .at
            .checked_add(n)
            .ok_or(DecodeError("offset overflow"))?;
        let v = self
            .bytes
            .get(self.at..end)
            .ok_or(DecodeError("truncated binary"))?;
        self.at = end;
        Ok(v)
    }
    pub fn array<const N: usize>(&mut self) -> Result<[u8; N]> {
        self.take(N)?.try_into().map_err(|_| DecodeError("length"))
    }
    pub fn tag(&mut self) -> Result<u8> {
        Ok(self.array::<1>()?[0])
    }
    pub fn u32(&mut self) -> Result<u32> {
        Ok(u32::from_be_bytes(self.array()?))
    }
    pub fn u64(&mut self) -> Result<u64> {
        Ok(u64::from_be_bytes(self.array()?))
    }
    pub fn prefix(&mut self, p: &[u8]) -> Result<()> {
        if self.take(p.len())? != p {
            return Err(DecodeError("domain/version"));
        }
        Ok(())
    }
    pub fn finish(self) -> Result<()> {
        if self.at != self.bytes.len() {
            return Err(DecodeError("trailing bytes"));
        }
        Ok(())
    }
    pub fn count(&self, n: u64, max: usize, min_bytes: usize) -> Result<usize> {
        let n = usize::try_from(n).map_err(|_| DecodeError("count overflow"))?;
        if n > max
            || n.checked_mul(min_bytes)
                .ok_or(DecodeError("length overflow"))?
                > self.bytes.len() - self.at
        {
            return Err(DecodeError("count/length limit"));
        }
        Ok(n)
    }
    pub fn count32(&mut self, max: usize, min_bytes: usize) -> Result<usize> {
        let n = self.u32()?;
        self.count(u64::from(n), max, min_bytes)
    }
    pub fn count64(&mut self, max: usize, min_bytes: usize) -> Result<usize> {
        let n = self.u64()?;
        self.count(n, max, min_bytes)
    }
    pub fn ty(&mut self) -> Result<Ty> {
        match self.tag()? {
            0 => Ok(Ty::Bool),
            1 => Ok(Ty::I64),
            2 => Ok(Ty::U64),
            3 => Ok(Ty::Bigint),
            4 => Ok(Ty::Rational),
            _ => Err(DecodeError("type tag")),
        }
    }
    pub fn value(&mut self) -> Result<Value> {
        if matches!(self.bytes.get(self.at), Some(3 | 4)) {
            let start = &self.bytes[self.at..];
            let mut rest = start;
            let x = exact::Scalar::decode_prefix(&mut rest, EXACT_LIMITS)
                .map_err(|_| DecodeError("exact scalar"))?;
            self.at += start.len() - rest.len();
            return Ok(match x {
                exact::Scalar::Bigint(x) => Value::Bigint(x),
                exact::Scalar::Rational(x) => Value::Rational(x),
            });
        }
        match self.ty()? {
            Ty::Bool => match self.tag()? {
                0 => Ok(Value::Bool(false)),
                1 => Ok(Value::Bool(true)),
                _ => Err(DecodeError("boolean tag")),
            },
            Ty::I64 => Ok(Value::I64(i64::from_be_bytes(self.array()?))),
            Ty::U64 => Ok(Value::U64(self.u64()?)),
            _ => Err(DecodeError("exact scalar tag")),
        }
    }
    fn instr(&mut self) -> Result<Instr> {
        use Instr::*;
        let tag = self.tag()?;
        macro_rules! unary {
            ($op:ident) => {
                $op {
                    dst: self.u32()?,
                    src: self.u32()?,
                }
            };
        }
        macro_rules! binary {
            ($op:ident) => {
                $op {
                    dst: self.u32()?,
                    lhs: self.u32()?,
                    rhs: self.u32()?,
                }
            };
        }
        macro_rules! shift {
            ($op:ident) => {
                $op {
                    dst: self.u32()?,
                    value: self.u32()?,
                    count: self.u32()?,
                }
            };
        }
        Ok(match tag {
            0 => Nop {},
            1 => Const {
                dst: self.u32()?,
                value: self.value()?,
            },
            2 => unary!(Mov),
            3 => binary!(Add),
            4 => binary!(Sub),
            5 => binary!(Mul),
            6 => binary!(Div),
            7 => binary!(Rem),
            8 => unary!(Neg),
            9 => binary!(And),
            10 => binary!(Or),
            11 => binary!(Xor),
            12 => unary!(Not),
            13 => shift!(Shl),
            14 => shift!(Shr),
            15 => binary!(Eq),
            16 => binary!(Ne),
            17 => binary!(Lt),
            18 => binary!(Le),
            19 => binary!(Gt),
            20 => binary!(Ge),
            21 => Select {
                dst: self.u32()?,
                cond: self.u32()?,
                yes: self.u32()?,
                no: self.u32()?,
            },
            22 => Load {
                dst: self.u32()?,
                index: self.u32()?,
            },
            23 => Store {
                index: self.u32()?,
                src: self.u32()?,
            },
            24 => Read {
                dst: self.u32()?,
                channel: self.u32()?,
            },
            25 => Emit {
                channel: self.u32()?,
                src: self.u32()?,
            },
            26 => Jmp {
                target: self.u32()?,
            },
            27 => Br {
                cond: self.u32()?,
                yes: self.u32()?,
                no: self.u32()?,
            },
            28 => Assert { cond: self.u32()? },
            29 => Halt {},
            _ => return Err(DecodeError("opcode tag")),
        })
    }
}
pub fn program(bytes: &[u8]) -> Result<VerifiedProgram> {
    let mut r = Reader::new(bytes)?;
    let version = if bytes.starts_with(b"janus:program:v2\0") {
        r.prefix(b"janus:program:v2\0")?;
        EXACT_VERSION
    } else {
        r.prefix(b"janus:program:v1\0")?;
        VERSION
    };
    let n = r.count32(MAX_REGISTERS, 1)?;
    let mut registers = Vec::with_capacity(n);
    for _ in 0..n {
        registers.push(r.ty()?);
    }
    let ty = r.ty()?;
    let capacity = r.u32()?;
    if capacity > MAX_HEAP {
        return Err(DecodeError("heap capacity"));
    }
    let heap = Heap {
        ty,
        capacity,
        default: r.value()?,
    };
    let n = r.count32(MAX_CHANNELS, 5)?;
    let mut channels = Vec::with_capacity(n);
    for _ in 0..n {
        let len = r.count32(256, 1)?;
        let name = std::str::from_utf8(r.take(len)?)
            .map_err(|_| DecodeError("channel utf8"))?
            .to_owned();
        channels.push(Channel { name, ty: r.ty()? });
    }
    let n = r.count32(MAX_INSTRUCTIONS, 1)?;
    let mut instructions = Vec::with_capacity(n);
    for _ in 0..n {
        instructions.push(r.instr()?);
    }
    r.finish()?;
    let p = VerifiedProgram::verify(Program {
        format: version.into(),
        registers,
        heap,
        channels,
        instructions,
    })
    .map_err(|_| DecodeError("invalid verified IR"))?;
    if p.canonical_bytes() != bytes {
        return Err(DecodeError("noncanonical encoding"));
    }
    Ok(p)
}

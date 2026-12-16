use crate::fixed_width::{arithmetic_i64, arithmetic_u64, Arithmetic};
use crate::metadata::fixed_fault;
use janus_ref::{Error, Fault, Status};
use janus_ir::{Instr, Value};

#[derive(Clone, Copy)]
pub(crate) enum Bit {
    And,
    Or,
    Xor,
}

#[derive(Clone, Copy)]
pub(crate) enum Compare {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Clone, Copy)]
pub(crate) enum BinaryOp {
    Arithmetic(Arithmetic),
    Bit(Bit),
    Shift(bool),
    Compare(Compare),
}

#[derive(Clone, Copy)]
pub(crate) enum UnaryOp {
    Neg,
    Not,
}

pub(crate) fn decode_binary(i: &Instr) -> Result<(BinaryOp, u32, u32, u32), Error> {
    Ok(match i {
        Instr::Add { dst, lhs, rhs } => (BinaryOp::Arithmetic(Arithmetic::Add), *dst, *lhs, *rhs),
        Instr::Sub { dst, lhs, rhs } => (BinaryOp::Arithmetic(Arithmetic::Sub), *dst, *lhs, *rhs),
        Instr::Mul { dst, lhs, rhs } => (BinaryOp::Arithmetic(Arithmetic::Mul), *dst, *lhs, *rhs),
        Instr::Div { dst, lhs, rhs } => (BinaryOp::Arithmetic(Arithmetic::Div), *dst, *lhs, *rhs),
        Instr::Rem { dst, lhs, rhs } => (BinaryOp::Arithmetic(Arithmetic::Rem), *dst, *lhs, *rhs),
        Instr::And { dst, lhs, rhs } => (BinaryOp::Bit(Bit::And), *dst, *lhs, *rhs),
        Instr::Or { dst, lhs, rhs } => (BinaryOp::Bit(Bit::Or), *dst, *lhs, *rhs),
        Instr::Xor { dst, lhs, rhs } => (BinaryOp::Bit(Bit::Xor), *dst, *lhs, *rhs),
        Instr::Shl { dst, value, count } => (BinaryOp::Shift(true), *dst, *value, *count),
        Instr::Shr { dst, value, count } => (BinaryOp::Shift(false), *dst, *value, *count),
        Instr::Eq { dst, lhs, rhs } => (BinaryOp::Compare(Compare::Eq), *dst, *lhs, *rhs),
        Instr::Ne { dst, lhs, rhs } => (BinaryOp::Compare(Compare::Ne), *dst, *lhs, *rhs),
        Instr::Lt { dst, lhs, rhs } => (BinaryOp::Compare(Compare::Lt), *dst, *lhs, *rhs),
        Instr::Le { dst, lhs, rhs } => (BinaryOp::Compare(Compare::Le), *dst, *lhs, *rhs),
        Instr::Gt { dst, lhs, rhs } => (BinaryOp::Compare(Compare::Gt), *dst, *lhs, *rhs),
        Instr::Ge { dst, lhs, rhs } => (BinaryOp::Compare(Compare::Ge), *dst, *lhs, *rhs),
        _ => return Err(Error::Invariant),
    })
}

pub(crate) fn decode_unary(i: &Instr) -> Result<(UnaryOp, u32, u32), Error> {
    Ok(match i {
        Instr::Neg { dst, src } => (UnaryOp::Neg, *dst, *src),
        Instr::Not { dst, src } => (UnaryOp::Not, *dst, *src),
        _ => return Err(Error::Invariant),
    })
}

pub(crate) fn bit_bool(op: Bit, a: bool, b: bool) -> bool {
    match op {
        Bit::And => a && b,
        Bit::Or => a || b,
        Bit::Xor => a != b,
    }
}

pub(crate) fn bit_i64(op: Bit, a: i64, b: i64) -> i64 {
    match op {
        Bit::And => a & b,
        Bit::Or => a | b,
        Bit::Xor => a ^ b,
    }
}

pub(crate) fn bit_u64(op: Bit, a: u64, b: u64) -> u64 {
    match op {
        Bit::And => a & b,
        Bit::Or => a | b,
        Bit::Xor => a ^ b,
    }
}

pub(crate) fn compare_order(op: Compare, less: bool, equal: bool) -> bool {
    match op {
        Compare::Eq => equal,
        Compare::Ne => !equal,
        Compare::Lt => less,
        Compare::Le => less || equal,
        Compare::Gt => !less && !equal,
        Compare::Ge => !less,
    }
}

pub(crate) fn compare_bool(op: Compare, a: bool, b: bool) -> bool {
    compare_order(op, !a && b, a == b)
}

pub(crate) fn compare_i64(op: Compare, a: i64, b: i64) -> bool {
    match op {
        Compare::Eq => a == b,
        Compare::Ne => a != b,
        Compare::Lt => a < b,
        Compare::Le => a <= b,
        Compare::Gt => a > b,
        Compare::Ge => a >= b,
    }
}

pub(crate) fn compare_u64(op: Compare, a: u64, b: u64) -> bool {
    match op {
        Compare::Eq => a == b,
        Compare::Ne => a != b,
        Compare::Lt => a < b,
        Compare::Le => a <= b,
        Compare::Gt => a > b,
        Compare::Ge => a >= b,
    }
}

pub(crate) fn shift_i64(left: bool, a: i64, n: u64) -> Result<i64, Fault> {
    if n >= 64 {
        Err(Fault::InvalidShift)
    } else if left {
        Ok(((a as u64) << n) as i64)
    } else {
        Ok(a >> n)
    }
}

pub(crate) fn shift_u64(left: bool, a: u64, n: u64) -> Result<u64, Fault> {
    if n >= 64 {
        Err(Fault::InvalidShift)
    } else if left {
        Ok(a << n)
    } else {
        Ok(a >> n)
    }
}

pub(crate) fn neg_i64(a: i64) -> Result<i64, Fault> {
    if a != i64::MIN {
        Ok(-a)
    } else {
        Err(Fault::Overflow)
    }
}

pub(crate) fn binary_value(op: BinaryOp, a: &Value, b: &Value) -> Option<Result<Value, Fault>> {
    match op {
        BinaryOp::Arithmetic(op) => match (a, b) {
            (Value::I64(a), Value::I64(b)) => Some(match arithmetic_i64(op, *a, *b) {
                Ok(v) => Ok(Value::I64(v)),
                Err(f) => Err(fixed_fault(f)),
            }),
            (Value::U64(a), Value::U64(b)) => Some(match arithmetic_u64(op, *a, *b) {
                Ok(v) => Ok(Value::U64(v)),
                Err(f) => Err(fixed_fault(f)),
            }),
            _ => None,
        },
        BinaryOp::Bit(op) => match (a, b) {
            (Value::Bool(a), Value::Bool(b)) => Some(Ok(Value::Bool(bit_bool(op, *a, *b)))),
            (Value::I64(a), Value::I64(b)) => Some(Ok(Value::I64(bit_i64(op, *a, *b)))),
            (Value::U64(a), Value::U64(b)) => Some(Ok(Value::U64(bit_u64(op, *a, *b)))),
            _ => None,
        },
        BinaryOp::Compare(op) => match (a, b) {
            (Value::Bool(a), Value::Bool(b)) => Some(Ok(Value::Bool(compare_bool(op, *a, *b)))),
            (Value::I64(a), Value::I64(b)) => Some(Ok(Value::Bool(compare_i64(op, *a, *b)))),
            (Value::U64(a), Value::U64(b)) => Some(Ok(Value::Bool(compare_u64(op, *a, *b)))),
            _ => None,
        },
        BinaryOp::Shift(left) => match (a, b) {
            (Value::I64(a), Value::U64(n)) => Some(match shift_i64(left, *a, *n) {
                Ok(v) => Ok(Value::I64(v)),
                Err(f) => Err(f),
            }),
            (Value::U64(a), Value::U64(n)) => Some(match shift_u64(left, *a, *n) {
                Ok(v) => Ok(Value::U64(v)),
                Err(f) => Err(f),
            }),
            (_, Value::U64(n)) if *n >= 64 => Some(Err(Fault::InvalidShift)),
            _ => None,
        },
    }
}

pub(crate) fn unary_value(op: UnaryOp, a: &Value) -> Option<Result<Value, Fault>> {
    match (op, a) {
        (UnaryOp::Neg, Value::I64(a)) => Some(match neg_i64(*a) {
            Ok(v) => Ok(Value::I64(v)),
            Err(f) => Err(f),
        }),
        (UnaryOp::Not, Value::Bool(a)) => Some(Ok(Value::Bool(!*a))),
        (UnaryOp::Not, Value::I64(a)) => Some(Ok(Value::I64(!*a))),
        (UnaryOp::Not, Value::U64(a)) => Some(Ok(Value::U64(!*a))),
        _ => None,
    }
}

pub(crate) fn effect<T>(dst: u32, result: Result<T, Fault>) -> (Option<(u32, T)>, Status) {
    match result {
        Ok(value) => (Some((dst, value)), Status::Running),
        Err(fault) => (None, Status::Fault(fault)),
    }
}

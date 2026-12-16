// Production scalar helpers. Verification inserts contracts into these exact bodies.
#[derive(Clone, Copy)]
pub(crate) enum Arithmetic {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

pub(crate) enum ArithmeticFault {
    DivideByZero,
    Overflow,
}

pub(crate) fn checked_add_u64(a: u64, b: u64) -> Option<u64> {
    a.checked_add(b)
}

pub(crate) fn checked_add_i64(a: i64, b: i64) -> Option<i64> {
    a.checked_add(b)
}

pub(crate) fn checked_sub_u64(a: u64, b: u64) -> Option<u64> {
    a.checked_sub(b)
}

pub(crate) fn checked_sub_i64(a: i64, b: i64) -> Option<i64> {
    a.checked_sub(b)
}

pub(crate) fn checked_mul_u64(a: u64, b: u64) -> Option<u64> {
    a.checked_mul(b)
}

pub(crate) fn checked_mul_i64(a: i64, b: i64) -> Option<i64> {
    a.checked_mul(b)
}

pub(crate) fn checked_div_u64(a: u64, b: u64) -> Option<u64> {
    a.checked_div(b)
}

pub(crate) fn checked_div_i64(a: i64, b: i64) -> Option<i64> {
    a.checked_div(b)
}

pub(crate) fn checked_rem_u64(a: u64, b: u64) -> Option<u64> {
    a.checked_rem(b)
}

pub(crate) fn checked_rem_i64(a: i64, b: i64) -> Option<i64> {
    a.checked_rem(b)
}

pub(crate) fn arithmetic_u64(op: Arithmetic, a: u64, b: u64) -> Result<u64, ArithmeticFault> {
    if b == 0 {
        match op {
            Arithmetic::Div | Arithmetic::Rem => return Err(ArithmeticFault::DivideByZero),
            _ => {}
        }
    }
    let value = match op {
        Arithmetic::Add => checked_add_u64(a, b),
        Arithmetic::Sub => checked_sub_u64(a, b),
        Arithmetic::Mul => checked_mul_u64(a, b),
        Arithmetic::Div => checked_div_u64(a, b),
        Arithmetic::Rem => checked_rem_u64(a, b),
    };
    match value {
        Some(v) => Ok(v),
        None => Err(ArithmeticFault::Overflow),
    }
}

pub(crate) fn arithmetic_i64(op: Arithmetic, a: i64, b: i64) -> Result<i64, ArithmeticFault> {
    if b == 0 {
        match op {
            Arithmetic::Div | Arithmetic::Rem => return Err(ArithmeticFault::DivideByZero),
            _ => {}
        }
    }
    let value = match op {
        Arithmetic::Add => checked_add_i64(a, b),
        Arithmetic::Sub => checked_sub_i64(a, b),
        Arithmetic::Mul => checked_mul_i64(a, b),
        Arithmetic::Div => checked_div_i64(a, b),
        Arithmetic::Rem => checked_rem_i64(a, b),
    };
    match value {
        Some(v) => Ok(v),
        None => Err(ArithmeticFault::Overflow),
    }
}

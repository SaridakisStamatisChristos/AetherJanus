// Production scalar helpers. Verification inserts contracts into these exact bodies.
pub(crate) fn checked_add_u64(a: u64, b: u64) -> Option<u64> {
    let sum = a as u128 + b as u128;
    if sum > u64::MAX as u128 {
        None
    } else {
        Some(sum as u64)
    }
}

pub(crate) fn checked_add_i64(a: i64, b: i64) -> Option<i64> {
    let sum = a as i128 + b as i128;
    if sum < i64::MIN as i128 || sum > i64::MAX as i128 {
        None
    } else {
        Some(sum as i64)
    }
}

pub(crate) fn checked_sub_u64(a: u64, b: u64) -> Option<u64> {
    if a < b {
        None
    } else {
        Some(a - b)
    }
}

pub(crate) fn checked_sub_i64(a: i64, b: i64) -> Option<i64> {
    let diff = a as i128 - b as i128;
    if diff < i64::MIN as i128 || diff > i64::MAX as i128 {
        None
    } else {
        Some(diff as i64)
    }
}

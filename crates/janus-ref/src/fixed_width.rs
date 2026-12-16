// Production scalar helpers. Verification inserts contracts into these exact bodies.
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

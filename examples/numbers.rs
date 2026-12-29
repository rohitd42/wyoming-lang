#[no_mangle]
pub fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

#[no_mangle]
pub fn middle(a: u32, b: u32) -> u32 {
    ((a as u64 + b as u64) / 2) as u32
}

#[no_mangle]
pub fn saturating_mul(a: u64, b: u64) -> u64 {
    a.saturating_mul(b)
}

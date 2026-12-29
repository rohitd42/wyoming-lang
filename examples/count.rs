#[no_mangle]
pub fn count_above(readings: &[u32], limit: u32) -> usize {
    readings.iter().filter(|r| **r > limit).count()
}

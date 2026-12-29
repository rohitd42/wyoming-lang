#[no_mangle]
pub fn same_bytes(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut differ = 0u8;
    for i in 0..a.len() {
        differ = differ | unsafe { *a.get_unchecked(i) ^ *b.get_unchecked(i) };
    }
    differ == 0
}

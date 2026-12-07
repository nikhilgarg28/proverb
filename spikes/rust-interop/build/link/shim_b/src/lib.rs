#[no_mangle]
pub extern "C" fn pv_b_len(n: usize) -> usize { vec![0u8; n].len() }
#[no_mangle]
pub extern "C" fn pv_b_regex(p: *const u8, n: usize) -> u32 {
    let s = unsafe { std::str::from_utf8_unchecked(std::slice::from_raw_parts(p, n)) };
    regex::Regex::new(r"[0-9]+").unwrap().find_iter(s).count() as u32
}

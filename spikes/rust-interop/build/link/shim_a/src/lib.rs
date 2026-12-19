#[no_mangle]
pub extern "C" fn pv_regex_count(p: *const u8, n: usize) -> u32 {
    let s = unsafe { std::str::from_utf8_unchecked(std::slice::from_raw_parts(p, n)) };
    regex::Regex::new(r"\d+").unwrap().find_iter(s).count() as u32
}
#[no_mangle]
pub extern "C" fn pv_zstd_roundtrip(n: usize) -> u32 {
    let data = vec![7u8; n];
    let c = zstd::encode_all(&data[..], 3).unwrap();
    (zstd::decode_all(&c[..]).unwrap() == data) as u32
}
#[no_mangle]
pub extern "C" fn pv_panic() { panic!("from Rust") }

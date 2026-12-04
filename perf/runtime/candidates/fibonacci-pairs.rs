#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    assert!(n <= 46);
    let (mut a, mut b) = (0u32, 1u32);
    for _ in 0..n / 2 { a += b; b += a; }
    if n & 1 != 0 { b } else { a }
}

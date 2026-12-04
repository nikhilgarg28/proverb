fn pair(n: u32) -> (u32, u32) {
    if n == 0 { return (0, 1); }
    let (a, b) = pair(n / 2);
    let c = a * (2 * b - a);
    let d = a * a + b * b;
    if n & 1 == 0 { (c, d) } else { (d, c + d) }
}
#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    assert!(n <= 46);
    pair(n).0
}

fn ack(m: u32, n: u32) -> u32 {
    match (m, n) {
        (0, _) => n + 1,
        (_, 0) => ack(m - 1, 1),
        _ => ack(m - 1, ack(m, n - 1)),
    }
}
#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    assert!(n <= 12);
    ack(3, n)
}

#[unsafe(no_mangle)]
pub extern "C" fn bench(mut seed: u32) -> u32 {
    let (mut tokens, mut sent) = (256, 0);
    for _ in 0..8192 {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        let size = seed >> 24;
        if tokens >= size {
            tokens -= size;
            sent += size;
        }
        tokens = (tokens + 97).min(512);
    }
    sent
}

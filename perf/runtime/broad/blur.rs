#[unsafe(no_mangle)]
pub extern "C" fn bench(mut seed: u32) -> u32 {
    let mut data = [0u32; 8192];
    for v in &mut data {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        *v = seed >> 24;
    }
    data.windows(5)
        .map(|w| (w[0] + w[4] + 4 * (w[1] + w[3]) + 6 * w[2]) >> 4)
        .sum()
}

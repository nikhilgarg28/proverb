// Seven-tap symmetric image filter.
#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    let mut data = [0u32; 6144];
    for (i, v) in data.iter_mut().enumerate() {
        let x = (i as u32).wrapping_mul(n);
        *v = (x ^ (x >> 13)) >> 24;
    }
    data.windows(7)
        .map(|w| (w[0] + w[6] + 2 * (w[1] + w[5]) + 3 * (w[2] + w[4]) + 4 * w[3]) >> 4)
        .sum()
}

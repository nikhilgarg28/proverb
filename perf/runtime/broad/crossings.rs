// Count threshold crossings in both directions.
#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    let mut data = [0u32; 4096];
    let mut seed = n;
    for v in &mut data {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        *v = seed >> 24;
    }
    data.windows(2)
        .filter(|w| (w[0] < 128) != (w[1] < 128))
        .count() as u32
}

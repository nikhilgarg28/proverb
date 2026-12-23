// Categorize a stream of readings against three thresholds.
#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    let mut data = [0u32; 12288];
    let mut seed = n;
    for v in &mut data {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        *v = seed >> 24;
    }
    data.iter()
        .map(|&v| match v {
            0..=63 => 1,
            64..=127 => 3,
            128..=191 => 9,
            _ => 27,
        })
        .sum()
}

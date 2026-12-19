// Count local peaks, choosing the first point of a plateau.
#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    let mut data = [0u32; 16384];
    let mut seed = n;
    for v in &mut data {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        *v = seed >> 24;
    }
    data.windows(3)
        .filter(|w| w[1] > w[0] && w[1] >= w[2])
        .count() as u32
}

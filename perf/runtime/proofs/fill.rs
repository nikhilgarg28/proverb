#[unsafe(no_mangle)]
pub extern "C" fn bench(mut seed: u32) -> u32 {
    let mut bins = [seed as u8; 4096];
    for _ in 0..1024 {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        let index = (seed >> 20) as usize;
        bins[index] = bins[index].wrapping_add(1);
    }
    bins.into_iter().map(u32::from).sum()
}

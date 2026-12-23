#[unsafe(no_mangle)]
pub extern "C" fn bench(mut seed: u32) -> u32 {
    let mut cost = [u32::MAX; 128];
    cost[0] = 0;
    for _ in 0..128 {
        let mut left = u32::MAX;
        for cell in &mut cost {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            left = left.min(*cell) + (seed >> 24);
            *cell = left;
        }
    }
    cost[127]
}

// Longest consecutive run of readings above a varying cutoff.
#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    let cutoff = n >> 24;
    let (mut seed, mut run, mut best) = (n, 0, 0);
    for _ in 0..32768 {
        seed = seed.wrapping_mul(22695477).wrapping_add(1);
        if (seed >> 24) > cutoff {
            run += 1;
            best = best.max(run);
        } else {
            run = 0;
        }
    }
    best
}

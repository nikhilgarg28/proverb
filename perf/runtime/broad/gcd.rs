#[unsafe(no_mangle)]
pub extern "C" fn bench(mut seed: u32) -> u32 {
    let mut sum = 0;
    for _ in 0..1024 {
        let mut a = seed >> 16;
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        let mut b = seed >> 16;
        while b != 0 {
            (a, b) = (b, a % b);
        }
        sum += a;
    }
    sum
}

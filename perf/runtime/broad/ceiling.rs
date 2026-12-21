// Upper bound with random, ascending or repeated queries.
#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    let mut table = [0u32; 2048];
    for (i, entry) in table.iter_mut().enumerate() {
        *entry = i as u32 * (n % 3 + 2);
    }
    let mut total = 0;
    let mut seed = n;
    for i in 0..4096 {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        let key = match n >> 24 {
            1 => i * 2,
            2 => n % 4096,
            _ => seed >> 19,
        };
        total += table.partition_point(|&x| x <= key) as u32;
    }
    total
}

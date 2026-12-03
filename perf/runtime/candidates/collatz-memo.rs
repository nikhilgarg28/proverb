#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    assert!(n <= 100000);
    if n < 2 { return 0; }
    let mut cache = Vec::with_capacity(n as usize + 1);
    cache.extend([0u32, 0]);
    let mut total = 0;
    for start in 2..=n {
        let mut x = start;
        let mut steps = 0;
        while x >= start {
            if x % 2 == 0 { x /= 2; steps += 1; }
            else { x = x + x / 2 + 1; steps += 2; }
        }
        let length = steps + cache[x as usize];
        cache.push(length);
        total += length;
    }
    total
}

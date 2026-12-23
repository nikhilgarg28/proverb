#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    assert!(n <= 100000);
    if n < 2 { return 0; }
    let mut cache = [0u32; 100001];
    let mut total = 0u32;
    for start in 2..=n {
        let mut x = start;
        let mut steps = 0u32;
        while x >= start {
            if x & 1 == 0 {
                x >>= 1;
                steps += 1;
            } else {
                x += (x >> 1) + 1;
                steps += 2;
            }
        }
        let length = steps + cache[x as usize];
        cache[start as usize] = length;
        total += length;
    }
    total
}

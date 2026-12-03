#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    assert!(n <= 100000);
    let mut total = 0;
    for start in 1..=n {
        let mut x = start;
        while x > 1 {
            let zeros = x.trailing_zeros();
            x >>= zeros;
            total += zeros;
            if x == 1 { break; }
            x = x + x / 2 + 1;
            total += 2;
        }
    }
    total
}

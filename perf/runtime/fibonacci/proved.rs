#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    if n > 46 {
        return u32::MAX;
    }
    let (mut a, mut b) = (0u32, 1u32);
    let mut remaining = n >> 1;
    while remaining > 0 {
        if a > u32::MAX / 3 || b > u32::MAX / 3 {
            return u32::MAX;
        }
        a += b;
        b += a;
        remaining -= 1;
    }
    if (n & 1) == 0 { a } else { b }
}

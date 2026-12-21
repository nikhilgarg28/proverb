#[unsafe(no_mangle)]
pub extern "C" fn bench(mut seed: u32) -> u32 {
    let mut data = [0u8; 8192];
    for c in &mut data {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        *c = (seed >> 28) as u8 + 44;
    }
    let (mut sum, mut value) = (0u32, 0u32);
    for c in data {
        if c.is_ascii_digit() {
            value = value.wrapping_mul(10).wrapping_add((c - b'0') as u32);
        } else {
            sum = sum.wrapping_add(value);
            value = 0;
        }
    }
    sum.wrapping_add(value)
}

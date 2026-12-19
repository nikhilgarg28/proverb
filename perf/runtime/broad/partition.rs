// One in-place partition around the midpoint, then an order-sensitive checksum.
#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    let mut data = [0u32; 8192];
    let mut seed = n;
    for (i, x) in data.iter_mut().enumerate() {
        seed = seed.wrapping_mul(22695477).wrapping_add(1);
        *x = match n >> 24 {
            1 => i as u32,
            2 if seed & 3 != 0 => 4096,
            _ => seed >> 19,
        };
    }
    let mut slot = 0;
    for i in 0..data.len() {
        if data[i] < 4096 {
            data.swap(i, slot);
            slot += 1;
        }
    }
    data.iter().enumerate().fold(slot as u32, |sum, (i, x)| {
        sum.wrapping_add(*x * i as u32)
    })
}

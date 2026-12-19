fn bump(bins: &mut [u32; 256], word: u32) {
    let slot = word as u8 as usize;
    bins[slot] = bins[slot].wrapping_add(1);
}

#[unsafe(no_mangle)]
pub extern "C" fn bench(mut seed: u32) -> u32 {
    let mut a = [0u32; 256];
    let mut b = [0u32; 256];
    let mut c = [0u32; 256];
    let mut d = [0u32; 256];
    for _ in 0..4096 {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        bump(&mut a, seed);
        bump(&mut b, seed >> 8);
        bump(&mut c, seed >> 16);
        bump(&mut d, seed >> 24);
    }
    let mut sum = 0u32;
    for i in 0..256 {
        let ab = a[i].wrapping_add(b[i]);
        let cd = c[i].wrapping_add(d[i]);
        sum = sum.wrapping_mul(31).wrapping_add(ab.wrapping_add(cd));
    }
    sum
}

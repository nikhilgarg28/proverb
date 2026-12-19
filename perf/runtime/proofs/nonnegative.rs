fn pack(x: u32) -> u32 {
    ((x as i32) / 3) as u32
}

#[unsafe(no_mangle)]
pub extern "C" fn bench(mut seed: u32) -> u32 {
    let mut cursor = 0;
    let mut total = 0u32;
    for _ in 0..60000 {
        total = total.wrapping_add(pack(cursor));
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        if seed < 2147483648 {
            cursor += 1;
        }
    }
    total
}

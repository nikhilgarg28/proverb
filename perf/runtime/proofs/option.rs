fn encode(slot: usize) -> Option<u32> {
    if slot < 256 { Some(slot as u32) } else { None }
}

#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    let mut i = 0usize;
    let mut slot = 0usize;
    let mut seed = n;
    let mut total = 0u32;
    while i < 256 {
        let index = encode(slot).unwrap();
        total = total.wrapping_add(index);
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        if seed < 2147483648 {
            slot += 1;
        }
        i += 1;
    }
    total
}

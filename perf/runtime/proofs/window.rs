fn circular_slot(i: usize, len: usize) -> usize {
    if len == 0 { 0 } else { i % len }
}

fn scan(xs: &[u32], mut seed: u32) -> u32 {
    let mut slot = 0;
    let mut total = 0u32;
    for _ in 0..xs.len() {
        let data = xs[slot];
        let tag = circular_slot(slot, xs.len());
        total = total.wrapping_add(data ^ tag as u32);
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        if seed < 2147483648 {
            slot += 1;
        }
    }
    total
}

#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    let mut xs = [0u32; 1024];
    let len = (n & 1023) as usize;
    for i in 0..len {
        xs[i] = (i as u32).wrapping_mul(n);
    }
    scan(&xs[..len], n)
}

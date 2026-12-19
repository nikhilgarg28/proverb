#[unsafe(no_mangle)]
// Count the four bytes of each generated word in one histogram.
pub extern "C" fn bench(n: u32) -> u32 {
    let mut bins = [0u32; 256];
    let mut seed = n;
    let mut i = 0usize;
    while i < 4096 {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        let mut word = seed;
        let mut j = 0usize;
        while j < 4 {
            let slot = word as u8 as usize;
            bins[slot] = bins[slot].wrapping_add(1);
            word >>= 8;
            j = j + 1;
        }
        i = i + 1;
    }
    let mut sum = 0u32;
    i = 0;
    while i < 256 {
        sum = sum.wrapping_mul(31).wrapping_add(bins[i]);
        i = i + 1;
    }
    sum
}

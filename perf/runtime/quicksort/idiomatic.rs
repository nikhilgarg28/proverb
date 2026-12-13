fn sort(a: &mut [u32; 512], lo: usize, hi: usize) {
    if hi <= 512 {
        if lo < hi {
            let end = hi - 1;
            if lo >= end {
                return;
            }
            let pivot = a[end];
            let mut slot = lo;
            let mut i = lo;
            while i < end {
                let x = a[i];
                if x < pivot {
                    if slot < 512 {
                        let y = a[slot];
                        a[i] = y;
                        a[slot] = x;
                        slot = slot + 1;
                    }
                }
                i = i + 1;
            }
            if slot < 512 {
                let y = a[slot];
                a[end] = y;
                a[slot] = pivot;
                sort(a, lo, slot);
                sort(a, slot + 1, hi);
            }
        }
    }
}
#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    let mut a = [0u32; 512];
    let mut seed = n;
    let mut i = 0usize;
    while i < 512 {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        a[i] = seed >> 16;
        i = i + 1;
    }
    sort(&mut a, 0, 512);
    let mut total = 0u32;
    i = 0;
    while i < 512 {
        total = total.wrapping_mul(31).wrapping_add(a[i]);
        i = i + 1;
    }
    total
}

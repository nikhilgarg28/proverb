#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    let mut a = [0u32; 1024];
    let mut b = [0u32; 1024];
    let mut seed = n;
    let mut i = 0usize;
    while i < 1024 {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        a[i] = seed >> 16;
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        b[i] = seed >> 16;
        i = i + 1;
    }
    let mut c = [0u32; 1024];
    i = 0;
    while i < 31 {
        let mut k = 0usize;
        while k < 32 {
            let x = a[i * 32 + k];
            let y = a[(i + 1) * 32 + k];
            let mut j = 0usize;
            while j < 32 {
                let idx = i * 32 + j;
                let v = b[k * 32 + j];
                c[idx] = c[idx].wrapping_add(x.wrapping_mul(v));
                c[idx + 32] = c[idx + 32].wrapping_add(y.wrapping_mul(v));
                j = j + 1;
            }
            k = k + 1;
        }
        i = i + 2;
    }
    let mut total = 0u32;
    i = 0;
    while i < 1024 {
        total = total.wrapping_mul(31).wrapping_add(c[i]);
        i = i + 1;
    }
    total
}

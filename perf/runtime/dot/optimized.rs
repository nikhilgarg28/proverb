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
    let mut s0 = 0u32;
    let mut s1 = 0u32;
    i = 0;
    while i < 1023 {
        let v0 = a[i + 0].wrapping_mul(b[i + 0]);
        s0 = s0.wrapping_add(v0);
        let v1 = a[i + 1].wrapping_mul(b[i + 1]);
        s1 = s1.wrapping_add(v1);
        i = i + 2;
    }
    let sum = s0.wrapping_add(s1);
    sum
}

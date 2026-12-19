#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    let mut a = [0u32; 1024];
    let mut i = 0usize;
    while i < 1024 {
        a[i] = (i as u32).wrapping_mul(3);
        i = i + 1;
    }
    let mut total = 0u32;
    let mut seed = n;
    i = 0;
    while i < 512 {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        let key = seed >> 20;
        let mut left = 0usize;
        let mut step = 1024usize;
        while step > 0 {
            let next = left.wrapping_add(step);
            if next > 0 {
                if next <= 1024 {
                    if a[next - 1] < key {
                        left = next;
                    }
                }
            }
            step = step >> 1;
        }
        total = total.wrapping_add(left as u32);
        i = i + 1;
    }
    total
}

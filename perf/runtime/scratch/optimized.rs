use std::mem::MaybeUninit;

#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    assert!(n <= 4096);
    let mut a = [MaybeUninit::uninit(); 1024];
    let mut x = n;
    for i in 0..1024 {
        a[i].write(x);
        x = x.wrapping_mul(33).wrapping_add(1);
    }
    let mut sum = 0u32;
    for i in 0..1024 {
        // SAFETY: the fill loop wrote every element in this range.
        let value = unsafe { a[i].assume_init() };
        sum = sum.wrapping_mul(31).wrapping_add(value);
    }
    sum
}

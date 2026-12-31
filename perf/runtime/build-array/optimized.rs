use std::mem::MaybeUninit;

fn make(n: u32) -> [MaybeUninit<u32>; 1024] {
    let mut a = [MaybeUninit::uninit(); 1024];
    let mut x = n;
    for i in 0..1024 {
        a[1023 - i].write(x);
        x = x.wrapping_mul(33).wrapping_add(1);
    }
    a
}

#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    assert!(n <= 4096);
    let a = make(n);
    let mut sum = 0u32;
    for i in 0..1024 {
        // SAFETY: the fill loop wrote every element in this range.
        let value = unsafe { a[i].assume_init() };
        sum = sum.wrapping_mul(31).wrapping_add(value);
    }
    sum
}

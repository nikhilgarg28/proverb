fn length(mut x: u32) -> u32 {
    let mut count = 0u32;
    while x > 1 {
        let odd = x % 2;
        let base = if odd == 0 { 0 } else { x };
        if base > 1431655764 {
            return u32::MAX;
        }
        let triple = 3 * base + 1;
        if odd != 0 {
            x = triple;
        }
        x >>= 1;
        let Some(next) = count.checked_add(1 + odd) else {
            return u32::MAX;
        };
        count = next;
    }
    count
}

#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    if n > 100000 {
        return u32::MAX;
    }
    (2..=n)
        .try_fold(0u32, |total, i| total.checked_add(length(i)))
        .unwrap_or(u32::MAX)
}

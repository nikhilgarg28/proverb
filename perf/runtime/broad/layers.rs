fn apply(n: u32, level: u32) -> u32 {
    if level == 0 {
        return n + 2;
    }
    if n == 0 {
        return 1;
    }
    apply(apply(n - 1, level), level - 1)
}
#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    if n > 16 { u32::MAX } else { apply(n, 2) }
}

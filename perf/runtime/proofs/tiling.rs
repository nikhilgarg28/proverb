fn ways(n: u32) -> u32 {
    if n < 3 { 1 } else { ways(n - 1) + ways(n - 3) }
}

#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    if n > 40 { u32::MAX } else { ways(n) }
}

fn charges(n: u32, fee: u32) -> u32 {
    if n < 3 {
        return fee;
    }

    charges(n - 1, fee) + charges(n - 3, fee)
}
#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    if n > 40 { u32::MAX } else { charges(n, n + 7) }
}

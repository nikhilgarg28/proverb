fn credit(value: u32, days: u32) -> u32 {
    if days < 4 {
        return value * days;
    }

    credit(value, days - 1) + credit(value, days - 4)
}
#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    if n > 48 { u32::MAX } else { credit(n + 1, n) }
}

// Sum absolute deviations from the stream mean.
#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    let mut data = [0u32; 3072];
    let mut seed = n;
    for v in &mut data {
        seed = seed.wrapping_mul(214013).wrapping_add(2531011);
        *v = seed >> 17;
    }
    let mean = data.iter().sum::<u32>() / 3072;
    data.iter().map(|v| v.abs_diff(mean)).sum()
}

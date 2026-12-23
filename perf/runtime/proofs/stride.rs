#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    let mut samples = [0u32; 32768];
    let step = n % 256 + 1;
    let mut j = n >> 24;
    while j < 32768 {
        samples[j as usize] = 1;
        j += step;
    }
    samples.into_iter().sum()
}

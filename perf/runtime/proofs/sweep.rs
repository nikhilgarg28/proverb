#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    if n > 32768 {
        return u32::MAX;
    }
    let mut samples = [0u32; 32768];
    for step in 101..=n {
        let mut j = step;
        while j < 32768 {
            samples[j as usize] = 1;
            j += step;
        }
    }
    samples.into_iter().sum()
}

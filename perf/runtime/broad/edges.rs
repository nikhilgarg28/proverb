// Total variation between adjacent samples.
#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    let mut data = [0u32; 8192];
    for (i, v) in data.iter_mut().enumerate() {
        let x = (i as u32).wrapping_mul(n);
        *v = (x ^ (x >> 13)) >> 24;
    }
    data.windows(2).map(|w| w[0].abs_diff(w[1])).sum()
}

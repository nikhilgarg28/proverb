// Eight rounds of a three-point diffusion step with fixed zero boundaries.
#[unsafe(no_mangle)]
pub extern "C" fn bench(n: u32) -> u32 {
    let mut data = [0u32; 4096];
    for (i, v) in data.iter_mut().enumerate() {
        let x = (i as u32).wrapping_mul(n);
        *v = (x ^ (x >> 13)) >> 24;
    }
    let mut scratch = [0u32; 4096];
    data[0] = 0;
    data[4095] = 0;
    for _ in 0..8 {
        for (v, w) in scratch[1..].iter_mut().zip(data.windows(3)) {
            *v = (w[0] + 2 * w[1] + w[2]) >> 2;
        }
        for (v, w) in data[1..].iter_mut().zip(scratch.windows(3)) {
            *v = (w[0] + 2 * w[1] + w[2]) >> 2;
        }
    }
    data.into_iter().sum()
}

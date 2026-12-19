#[cfg(any(distance, product))]
type Sample = u8;
#[cfg(not(any(distance, product)))]
type Sample = u32;

fn project(x: Sample) -> u32 {
    let x = u32::from(x);
    if cfg!(any(distance, product)) {
        x
    } else if cfg!(low) {
        x & 255
    } else if cfg!(wide) {
        x >> 23
    } else {
        x >> 24
    }
}

#[cfg(adjacent)]
#[unsafe(no_mangle)]
pub extern "C" fn bench(x: &[Sample; 8192]) -> u32 {
    let mut data = [0u32; 8192];
    for (a, &b) in data.iter_mut().zip(x) {
        *a = project(b);
    }
    data.windows(2).map(|ab| ab[0].abs_diff(ab[1])).sum()
}

#[cfg(not(adjacent))]
#[unsafe(no_mangle)]
pub extern "C" fn bench(x: &[Sample; 8192], y: &[Sample; 8192]) -> u32 {
    x.iter()
        .zip(y)
        .map(|(&a, &b)| {
            if cfg!(product) {
                project(a) * project(b)
            } else {
                project(a).abs_diff(project(b))
            }
        })
        .sum()
}

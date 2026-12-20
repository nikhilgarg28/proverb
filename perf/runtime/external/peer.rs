#[cfg(any(distance, product))]
type Sample = u8;
#[cfg(not(any(distance, product)))]
type Sample = u32;

#[cfg(not(any(changes, classify)))]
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

#[cfg(not(any(adjacent, changes, classify, crest, taps)))]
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

#[cfg(changes)]
#[unsafe(no_mangle)]
pub extern "C" fn bench(x: &[Sample; 8192]) -> u32 {
    x.windows(2)
        .filter(|p| (p[0] < 1700000000) != (p[1] < 1700000000))
        .count() as u32
}

#[cfg(classify)]
#[unsafe(no_mangle)]
pub extern "C" fn bench(x: &[Sample; 8192]) -> u32 {
    x.iter()
        .map(|&v| {
            if v < 536870912 {
                17
            } else if v < 2147483648 {
                4294967291
            } else if v < 3758096384 {
                53
            } else {
                9
            }
        })
        .sum()
}

#[cfg(crest)]
#[unsafe(no_mangle)]
pub extern "C" fn bench(x: &[Sample; 8192]) -> u32 {
    x.windows(3)
        .filter(|p| {
            let b = project(p[1]);
            b > project(p[0]) && b >= project(p[2])
        })
        .count() as u32
}

#[cfg(taps)]
#[unsafe(no_mangle)]
pub extern "C" fn bench(x: &[Sample; 8192]) -> u32 {
    x.windows(4)
        .map(|p| (project(p[0]) + 2 * project(p[1]) + 3 * project(p[2]) + 2 * project(p[3])) >> 3)
        .sum()
}

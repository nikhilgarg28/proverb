#[cfg(ridge)]
#[unsafe(no_mangle)]
pub extern "C" fn bench(x: &[u8; 8193]) -> u32 {
    x.windows(3).filter(|p| p[1] > p[0] && p[1] >= p[2]).count() as u32
}

#[cfg(triad)]
#[unsafe(no_mangle)]
pub extern "C" fn bench(x: &[u8; 4114]) -> u32 {
    x.windows(3)
        .map(|p| (2 * u32::from(p[0]) + 3 * u32::from(p[1]) + 5 * u32::from(p[2])) >> 4)
        .sum()
}

#[cfg(mix)]
#[unsafe(no_mangle)]
pub extern "C" fn bench(x: &[u8; 8195]) -> u32 {
    x.windows(4)
        .map(|p| {
            (u32::from(p[0]) + 2 * u32::from(p[1]) + 3 * u32::from(p[2]) + 2 * u32::from(p[3])) >> 3
        })
        .sum()
}

#[cfg(spread)]
const N: usize = 4099;
#[cfg(drift)]
const N: usize = 3077;

#[cfg(any(spread, drift))]
#[unsafe(no_mangle)]
pub extern "C" fn bench(x: &[u8; N]) -> u32 {
    let mut a = [0u16; N];
    let mut b = [0u16; N];
    for i in 1..N - 1 {
        a[i] = x[i].into();
    }
    let (mut src, mut dst) = (&mut a, &mut b);
    for _ in 0..if cfg!(spread) { 6 } else { 4 } {
        for i in 1..N - 1 {
            let extra = if cfg!(spread) { src[i] } else { src[i + 1] };
            dst[i] = (src[i - 1] + src[i] + src[i + 1] + extra) >> 2;
        }
        std::mem::swap(&mut src, &mut dst);
    }
    src.iter().map(|&v| u32::from(v)).sum()
}

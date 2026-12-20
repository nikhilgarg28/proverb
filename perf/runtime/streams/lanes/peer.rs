type Buffer = [u8; 2097152];

macro_rules! kernel {
    ($name:ident, $x:ident, $y:ident, $cap:ident, $body:expr) => {
        #[no_mangle]
        pub extern "C" fn $name(x: &Buffer, y: &mut Buffer, n: u32, $cap: u32, _: u32) -> u32 {
            let $x = &x[..n as usize];
            let $y = &y[..n as usize];
            $body
        }
    };
}
kernel!(
    json,
    x,
    _y,
    _c,
    x.iter()
        .filter(|&&v| matches!(v, b'{' | b'}' | b'[' | b']' | b',' | b':'))
        .count() as u32
);
kernel!(
    csv,
    x,
    _y,
    _c,
    x.iter()
        .filter(|&&v| matches!(v, b',' | b'\n' | b'"'))
        .count() as u32
);
kernel!(
    ascii,
    x,
    _y,
    _c,
    x.iter().filter(|&&v| v >= 128).count() as u32
);
kernel!(
    base64,
    x,
    _y,
    _c,
    x.iter()
        .filter(|&&v| v.is_ascii_alphanumeric() || matches!(v, b'+' | b'/'))
        .count() as u32
);
kernel!(
    dot,
    x,
    y,
    _c,
    x.iter()
        .zip(y)
        .map(|(&a, &b)| u32::from(a) * u32::from(b))
        .sum()
);
kernel!(
    image,
    x,
    _y,
    _c,
    (0..x.len()).map(|i| u32::from(x[i & 65535])).sum()
);
kernel!(
    ring,
    x,
    _y,
    c,
    (0..x.len()).map(|i| u32::from(x[i % c as usize])).sum()
);
kernel!(
    probe,
    x,
    _y,
    _c,
    x.iter().position(|&v| v == 0).unwrap_or(x.len()) as u32
);
kernel!(
    lz,
    x,
    y,
    _c,
    x.iter().zip(y).position(|(a, b)| a != b).unwrap_or(x.len()) as u32
);
kernel!(
    decimal,
    x,
    _y,
    _c,
    x.chunks_exact(8)
        .map(|s| s.iter().fold(0u32, |v, &b| v * 10 + u32::from(b) - 48))
        .sum()
);

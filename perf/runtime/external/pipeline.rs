// Direct iterator and scalar peers. The harness selects one kernel and
// compiles with release overflow checks disabled, as in broad.py.
macro_rules! kernel {
    ($name:ident, $n:literal, $x:ident, $body:expr) => {
        #[cfg($name)]
        #[unsafe(no_mangle)]
        pub extern "C" fn bench($x: &[u32; $n]) -> u32 {
            $body
        }
    };
}

kernel!(chain, 4093, x, x.iter().map(|a| (a >> 16) * 13).sum());
kernel!(
    fields,
    4081,
    x,
    x.iter().map(|a| (a >> 16) ^ (a & 65535)).sum()
);
kernel!(
    small,
    4013,
    x,
    x.iter().map(|a| (a >> 23) * (a & 511)).sum()
);
kernel!(
    bias,
    4079,
    x,
    x.iter().map(|a| a ^ ((x[0] >> 16) * 13)).sum()
);
kernel!(
    filled,
    4096,
    x,
    x.iter().map(|a| x[(a & 4095) as usize] * 13).sum()
);
kernel!(
    layers,
    6144,
    x,
    17 + x.iter().map(|a| ((a >> 15) * 37) ^ (a >> 15)).sum::<u32>()
);
kernel!(
    combination,
    4096,
    x,
    x.iter()
        .map(|a| ((a >> 16) + (a & 65535)) ^ x[5] ^ x[17])
        .sum()
);
kernel!(
    weighted,
    6011,
    x,
    109 + x.iter().map(|a| (a & 65535) * 65537).sum::<u32>()
);
kernel!(
    lookup,
    8192,
    x,
    x.iter().map(|a| x[(a >> 19) as usize] >> 11).sum()
);
kernel!(
    table,
    2048,
    x,
    x[0] + x.iter().map(|a| x[(a & 2047) as usize] >> 11).sum::<u32>()
);
kernel!(
    sparse,
    3072,
    x,
    x[2] + x
        .iter()
        .filter_map(|a| x.get((a & 4095) as usize))
        .map(|v| v * 127)
        .sum::<u32>()
);
kernel!(energy, 4051, x, x.iter().map(|v| (v & 1023).pow(2)).sum());
kernel!(
    lag,
    3067,
    x,
    17 + x.windows(30).map(|w| (w[0] ^ w[29]) >> 19).sum::<u32>()
);
kernel!(
    feedback,
    2039,
    x,
    x.iter().fold(1, |s, a| (s * 33) ^ ((a * 37) >> 11))
);
kernel!(contrast, 6011, x, {
    let f = |v: u32| ((v ^ (v >> 15)) * 71) >> 17;
    x.windows(6).map(|w| (f(w[0]) ^ f(w[2])) | f(w[5])).sum()
});
kernel!(
    correlation,
    5093,
    x,
    31 + x
        .windows(8)
        .map(|w| (w[0] & 4095) * (w[7] & 4095))
        .sum::<u32>()
);
kernel!(
    gate,
    1009,
    x,
    x.iter()
        .map(|v| (v ^ (v >> 13)) * 31)
        .filter(|&v| v > 2600000000)
        .sum()
);
kernel!(scale, 4079, x, {
    let f = |v: u32| (v >> 8) * 17 + 29;
    7 + x.windows(3).map(|w| f(w[0]) ^ f(w[2])).sum::<u32>()
});
kernel!(
    slope,
    2039,
    x,
    x.windows(2)
        .fold(1, |s, w| (s * 33) ^ ((w[0] >> 16) - (w[1] >> 16)))
);
kernel!(
    delta,
    4093,
    x,
    9 + x
        .windows(2)
        .map(|w| ((w[0] >> 20) * 37) ^ ((w[1] >> 20) * 37))
        .sum::<u32>()
);
kernel!(
    echo,
    1531,
    x,
    x.windows(3).take(1500).fold(17, |s, w| (s * 31)
        ^ (((w[0] * 73) >> 7) * ((w[2] * 73) >> 7)))
);
kernel!(
    calibration,
    3001,
    x,
    x.iter()
        .map(|a| 1000000 - (a >> 16) * 13)
        .filter(|&v| v < 550000)
        .sum()
);

kernel!(moments, 4096, x, {
    let mut total = 0;
    let mut squares = 0;
    for v in x.iter().map(|a| a & 4095) {
        total += v;
        squares += v * v;
    }
    squares + (total >> 3)
});
kernel!(
    framing,
    4097,
    x,
    x.iter().position(|a| a >> 16 == 65535).unwrap_or(x.len()) as u32
);
kernel!(words, 8192, x, {
    let mut previous = 0;
    let mut count = 0;
    for b in x.iter().map(|a| a & 255) {
        count += u32::from(previous <= 32 && b > 32);
        previous = b;
    }
    count
});
kernel!(drawdown, 4093, x, {
    let mut peak = 0;
    let mut loss = 0;
    for p in x.iter().map(|a| a >> 8) {
        peak = peak.max(p);
        loss = loss.max(peak - p);
    }
    loss
});
kernel!(routes, 16384, x, {
    let mut node = 0;
    for _ in 0..x.len() {
        node = x[(node & 16383) as usize];
    }
    node
});
kernel!(frequency, 4096, x, {
    let mut bins = [0u32; 64];
    for v in x {
        bins[(v >> 26) as usize] += 1;
    }
    bins.iter().map(|a| a * a).sum()
});

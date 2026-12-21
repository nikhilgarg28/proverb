const fn classify(op: u32, c: u8) -> u8 {
    match op {
        0 | 4 => match c {
            b'A'..=b'Z' => c - b'A',
            b'a'..=b'z' => c - b'a' + 26,
            b'0'..=b'9' => c - b'0' + 52,
            b'+' => 62,
            b'/' => 63,
            _ => 255,
        },
        1 => match c {
            b'0'..=b'9' => c - b'0',
            b'A'..=b'F' => c - b'A' + 10,
            b'a'..=b'f' => c - b'a' + 10,
            _ => 255,
        },
        _ => match c {
            0..=127 | 192 | 194 | 195 | 224..=255 => 1,
            160..=191 => c - 159,
            204 | 208 => 2,
            205 | 209 => 3,
            202 | 206 | 210 => 5,
            203 | 207 | 211 => 9,
            _ => 0,
        },
    }
}

const fn lookup(op: u32) -> [u8; 256] {
    let mut tab = [0; 256];
    let mut i = 0;
    while i < 256 {
        tab[i] = classify(op, i as u8);
        i += 1;
    }
    tab
}

fn map<const OP: u32, const TABLE: bool>(x: &[u8], y: &mut [u8]) -> usize {
    for (&b, o) in x.iter().zip(y) {
        *o = if TABLE {
            (const { lookup(OP) })[b as usize]
        } else {
            classify(OP, b)
        };
    }
    x.len()
}

fn run<const TABLE: bool>(x: &[u8], y: &mut [u8], op: u32) -> Option<usize> {
    let mut j = 0;
    match op {
        0 => {
            let digit = |c: u8| {
                if TABLE {
                    (const { lookup(0) })[c as usize]
                } else {
                    classify(0, c)
                }
            };
            if x.len() % 4 != 0 {
                return None;
            }
            for group in x.as_chunks::<4>().0 {
                let [a, b, c, d] = group.map(digit);
                if a | b | c | d > 63 {
                    return None;
                }
                y[j..j + 3].copy_from_slice(&[a << 2 | b >> 4, b << 4 | c >> 2, c << 6 | d]);
                j += 3;
            }
        }
        1 => {
            let hex = |c: u8| {
                if TABLE {
                    (const { lookup(1) })[c as usize]
                } else {
                    classify(1, c)
                }
            };
            let mut it = x.iter().copied();
            while let Some(c) = it.next() {
                y[j] = match c {
                    b'%' => {
                        let a = hex(it.next()?);
                        let b = hex(it.next()?);
                        if a | b > 15 {
                            return None;
                        }
                        a << 4 | b
                    }
                    b'+' => b' ',
                    _ => c,
                };
                j += 1;
            }
        }
        2 => {
            let mut rest = x;
            while let Some(&b) = rest.first() {
                let k = if TABLE {
                    (const { lookup(2) })[b as usize]
                } else {
                    classify(2, b)
                };
                if k == 0 {
                    return None;
                }
                rest = rest.get(k as usize..)?;
                y[j] = b;
                j += 1;
            }
        }
        3 => return Some(str::from_utf8(x).ok()?.chars().count()),
        4 => return Some(map::<0, TABLE>(x, y)),
        5 => return Some(map::<1, TABLE>(x, y)),
        6 => return Some(map::<2, TABLE>(x, y)),
        _ => return None,
    }
    Some(j)
}

// The harness passes two disjoint capacity-sized buffers.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bench(x: *const u8, y: *mut u8, n: u32, _: u32, op: u32) -> u32 {
    if n > 2097152 {
        return u32::MAX;
    }
    let x = unsafe { std::slice::from_raw_parts(x, n as usize) };
    let y = unsafe { std::slice::from_raw_parts_mut(y, n as usize) };
    let result = if op < 10 {
        run::<false>(x, y, op)
    } else {
        run::<true>(x, y, op - 10)
    };
    result.map_or(u32::MAX, |j| j as u32)
}

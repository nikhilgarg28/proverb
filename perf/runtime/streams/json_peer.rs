//! Safe Rust comparison for the two JSON tapes. Only the ABI shim uses raw pointers.
const CAP: usize = 2097152;
const BAD: u32 = 1 << 31;
const FULL: u32 = u32::MAX;

fn space(x: &[u8], mut p: usize) -> usize {
    while matches!(x.get(p), Some(b' ' | b'\t' | b'\r' | b'\n')) {
        p += 1;
    }
    p
}

fn hex4(x: &[u8], p: usize) -> Option<u32> {
    let mut v = 0;
    for &c in x.get(p..p + 4)? {
        v = v * 16 + (c as char).to_digit(16)?;
    }
    Some(v)
}

fn unicode(x: &[u8], p: usize) -> Option<(u32, usize)> {
    let h = hex4(x, p)?;
    match h {
        0xd800..=0xdbff => {
            if x.get(p + 4..p + 6)? != b"\\u" {
                return None;
            }
            let l = hex4(x, p + 6)?;
            if !(0xdc00..=0xdfff).contains(&l) {
                return None;
            }
            Some((0x10000 + ((h - 0xd800) << 10) + l - 0xdc00, p + 10))
        }
        0xdc00..=0xdfff => None,
        _ => Some((h, p + 4)),
    }
}

#[inline]
fn plain(w: u64) -> bool {
    let controls = w.wrapping_sub(0x2020202020202020);
    let quotes = (w ^ 0x2222222222222222).wrapping_sub(0x0101010101010101);
    let escapes = (w ^ 0x5c5c5c5c5c5c5c5c).wrapping_sub(0x0101010101010101);
    (w | controls | quotes | escapes) & 0x8080808080808080 == 0
}

fn quoted(x: &[u8], mut p: usize) -> Option<usize> {
    p += 1;
    while p < x.len() {
        if let Some(w) = x.get(p..p + 8) {
            if plain(u64::from_le_bytes(w.try_into().unwrap())) {
                p += 8;
                continue;
            }
        }
        let c = x[p];
        p += 1;
        match c {
            b'"' => return Some(p),
            0..=31 => return None,
            b'\\' => {
                let e = x.get(p)?;
                p += 1;
                match e {
                    b'u' => p = unicode(x, p)?.1,
                    b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't' => (),
                    _ => return None,
                }
            }
            128..=255 => {
                let b = *x.get(p)?;
                if !(194..=244).contains(&c)
                    || (c == 224 && b < 160)
                    || (c == 237 && b >= 160)
                    || (c == 240 && b < 144)
                    || (c == 244 && b >= 144)
                {
                    return None;
                }
                for _ in 0..1 + usize::from(c >= 224) + usize::from(c >= 240) {
                    if x.get(p)? & 192 != 128 {
                        return None;
                    }
                    p += 1;
                }
            }
            _ => (),
        }
    }
    None
}

fn digits(x: &[u8], start: usize) -> Option<usize> {
    let mut p = start;
    while x.get(p).is_some_and(u8::is_ascii_digit) {
        p += 1;
    }
    (p > start).then_some(p)
}

fn number(x: &[u8], start: usize) -> Option<usize> {
    let mut p = start + usize::from(x[start] == b'-');
    p = if x.get(p) == Some(&b'0') {
        p + 1
    } else {
        digits(x, p)?
    };
    if x.get(p) == Some(&b'.') {
        p = digits(x, p + 1)?;
    }
    if matches!(x.get(p), Some(b'e' | b'E')) {
        p += 1;
        p += usize::from(matches!(x.get(p), Some(b'+' | b'-')));
        p = digits(x, p)?;
    }
    Some(p)
}

fn put24(y: &mut [u8], v: usize) {
    y[..3].copy_from_slice(&v.to_le_bytes()[..3]);
}

// Only called on a fully validated string token, including its delimiters.
fn decode(x: &[u8], y: &mut [u8]) -> Result<usize, u32> {
    if y.len() < 3 {
        return Err(FULL);
    }
    let (mut i, mut out) = (1, 3);
    while i < x.len() - 1 {
        #[cfg(copy8)]
        if i + 8 < x.len() && out + 8 <= y.len() {
            let block = &x[i..i + 8];
            if plain(u64::from_le_bytes(block.try_into().unwrap())) {
                y[out..out + 8].copy_from_slice(block);
                i += 8;
                out += 8;
                continue;
            }
        }
        let mut c = x[i];
        i += 1;
        if c == b'\\' {
            c = match x[i] {
                b'u' => {
                    let (u, p) = unicode(x, i + 1).unwrap();
                    i = p;
                    let mut buf = [0; 4];
                    let s = char::from_u32(u).unwrap().encode_utf8(&mut buf);
                    y.get_mut(out..out + s.len())
                        .ok_or(FULL)?
                        .copy_from_slice(s.as_bytes());
                    out += s.len();
                    continue;
                }
                b'b' => 8,
                b'f' => 12,
                b'n' => 10,
                b'r' => 13,
                b't' => 9,
                c => c,
            };
            i += 1;
        }
        *y.get_mut(out).ok_or(FULL)? = c;
        out += 1;
    }
    put24(y, out - 3);
    Ok(out)
}

fn decimal(x: &[u8], y: &mut [u8], err: u32) -> Result<usize, u32> {
    let y = y.get_mut(..13).ok_or(FULL)?;
    let sign = x[0] == b'-';
    let mut i = usize::from(sign);
    let (mut mantissa, mut count, mut frac, mut point) = (0u64, 0, 0i32, false);
    while i < x.len() {
        let c = x[i];
        i += 1;
        match c {
            b'e' | b'E' => break,
            b'.' => point = true,
            _ => {
                if count >= 19 {
                    return Err(err);
                }
                count += 1;
                frac += i32::from(point);
                mantissa = mantissa * 10 + u64::from(c - b'0');
            }
        }
    }
    let mut e = 0i32;
    if i < x.len() {
        let neg = x[i] == b'-';
        i += usize::from(neg || x[i] == b'+');
        if x.len() - i > 6 {
            return Err(err);
        }
        for &d in &x[i..] {
            e = e * 10 + i32::from(d - b'0');
        }
        if neg {
            e = -e;
        }
    }
    y[0] = u8::from(sign);
    y[1..9].copy_from_slice(&mantissa.to_le_bytes());
    y[9..13].copy_from_slice(&(e - frac).to_le_bytes());
    Ok(13)
}

fn record(
    x: &[u8],
    y: &mut [u8],
    mode: u32,
    tag: u8,
    start: usize,
    end: usize,
) -> Result<usize, u32> {
    if y.len() < 7 {
        return Err(FULL);
    }
    y[0] = tag;
    put24(&mut y[1..], start);
    put24(&mut y[4..], end);
    Ok(7 + match (mode, tag) {
        (1, b'k' | b'"') => decode(&x[start..end], &mut y[7..])?,
        (1, b'0') => decimal(&x[start..end], &mut y[7..], BAD | start as u32)?,
        _ => 0,
    })
}

fn parse(x: &[u8], y: &mut [u8], mode: u32) -> Result<u32, u32> {
    let mut stack = [0u8; 128];
    let (mut p, mut depth, mut out, mut child) = (space(x, 0), 0usize, 0, true);
    while p < x.len() {
        let close = if depth == 0 { 0 } else { stack[depth - 1] };
        if child && close == b'}' {
            if x[p] != b'"' {
                return Err(BAD | p as u32);
            }
            let end = quoted(x, p).ok_or(BAD | p as u32)?;
            out += record(x, &mut y[out..], mode, b'k', p, end)?;
            p = space(x, end);
            if x.get(p) != Some(&b':') {
                return Err(BAD | p as u32);
            }
            p = space(x, p + 1);
        }
        let start = p;
        let err = BAD | p as u32;
        let c = *x.get(p).ok_or(err)?;
        let mut tag = c;
        if child {
            child = false;
            match c {
                b'[' | b'{' => {
                    *stack.get_mut(depth).ok_or(err)? = c + 2;
                    depth += 1;
                    p += 1;
                    child = x.get(space(x, p)) != Some(&(c + 2));
                }
                b'"' => p = quoted(x, p).ok_or(err)?,
                b'-' | b'0'..=b'9' => {
                    tag = b'0';
                    p = number(x, p).ok_or(err)?;
                }
                b't' if x[p..].starts_with(b"true") => p += 4,
                b'f' if x[p..].starts_with(b"false") => p += 5,
                b'n' if x[p..].starts_with(b"null") => p += 4,
                _ => return Err(err),
            }
        } else {
            if depth == 0 {
                return Err(err);
            }
            if c == b',' {
                child = true;
                p = space(x, p + 1);
                continue;
            }
            if c != close {
                return Err(err);
            }
            depth -= 1;
            p += 1;
        }
        out += record(x, &mut y[out..], mode, tag, start, p)?;
        p = space(x, p);
    }
    if depth != 0 || child {
        Err(BAD | p as u32)
    } else {
        Ok(out as u32)
    }
}

/// # Safety
/// Caller provides initialized, disjoint buffers of n and limit bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bench(
    input: *const u8,
    output: *mut u8,
    n: u32,
    limit: u32,
    mode: u32,
) -> u32 {
    if n as usize > CAP || limit as usize > CAP || mode > 1 {
        return FULL;
    }
    let (x, y) = unsafe {
        (
            std::slice::from_raw_parts(input, n as usize),
            std::slice::from_raw_parts_mut(output, limit as usize),
        )
    };
    parse(x, y, mode).unwrap_or_else(|code| code)
}

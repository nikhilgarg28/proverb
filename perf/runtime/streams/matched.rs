//! Same algorithm as the original streams decoder (f85c9a3ce), in safe Rust.
//! Keep the flat tables, lookahead, one-symbol loop and overlap policy intact.
//! A control for source translation and generated code, not a production codec.

const CAP: usize = 1 << 21;
type Buffer = [u8; CAP];
type Table = [u32; 32768];

fn bits(x: &Buffer, p: usize) -> u64 {
    let i = p >> 3;
    u64::from_le_bytes(x[i..i + 8].try_into().unwrap()) >> (p & 7)
}

fn mask(n: usize) -> usize {
    (1 << n) - 1
}

fn metadata(kind: usize, sym: usize, len: usize) -> u32 {
    let mut width = 0;
    let mut base = sym;
    if kind == 1 && sym > 256 {
        if sym > 285 {
            return 0;
        }
        base = sym + 2;
        if sym == 285 {
            base = 514;
        }
        if (265..285).contains(&sym) {
            width = (sym - 261) >> 2;
            base = (((sym - 265) % 4 + 4) << width) + 259;
        }
    }
    if kind == 2 {
        if sym >= 30 {
            return 0;
        }
        base = sym + 1;
        if sym >= 4 {
            width = (sym >> 1) - 1;
            base = (((sym & 1) + 2) << width) + 1;
        }
    }
    ((base << 8) | (width << 4) | len) as u32
}

fn build(lens: &[u32], table: &mut Table, kind: usize) -> Option<usize> {
    let mut counts = [0usize; 16];
    let mut next = [0usize; 16];
    let mut width = 0;
    for &l in lens {
        let k = l as usize;
        counts[k] += 1;
        width = width.max(k);
    }
    let mut code = 0;
    for i in 1..16 {
        code *= 2;
        next[i] = code;
        code += counts[i];
    }
    if code != 32768 {
        if kind == 0 || width > 1 || code > 32768 {
            return None;
        }
        table[..2].fill(0);
    }
    for (sym, &l) in lens.iter().enumerate() {
        let k = l as usize;
        if k > 0 {
            let mut v = next[k];
            next[k] += 1;
            let mut r = 0;
            for _ in 0..k {
                r = r * 2 + (v & 1);
                v >>= 1;
            }
            let entry = if kind == 0 {
                (sym as u32) << 4 | l
            } else {
                metadata(kind, sym, k)
            };
            while r < 1 << width {
                table[r] = entry;
                r += 1 << k;
            }
        }
    }
    Some(mask(width))
}

fn dynamic(
    x: &Buffer,
    p: &mut usize,
    end: usize,
    lens: &mut [u32],
    scratch: &mut Table,
) -> Option<()> {
    let order = [
        16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
    ];
    let fields = ((bits(x, *p) >> 10) as usize & 15) + 4;
    *p += 14;
    if *p + 3 * fields > end {
        return None;
    }
    lens[..19].fill(0);
    for &k in &order[..fields] {
        lens[k] = bits(x, *p) as u32 & 7;
        *p += 3;
    }
    let m = build(&lens[..19], scratch, 0)?;
    let mut i = 0;
    let mut last = 0;
    while i < lens.len() {
        if *p >= end {
            return None;
        }
        let entry = scratch[bits(x, *p) as usize & m];
        if entry == 0 {
            return None;
        }
        *p += (entry & 15) as usize;
        let (width, base) = match entry >> 4 {
            16 if i == 0 => return None,
            16 => (2, 3),
            17 => {
                last = 0;
                (3, 3)
            }
            18 => {
                last = 0;
                (7, 11)
            }
            sym => {
                last = sym;
                (0, 1)
            }
        };
        if *p + width > end {
            return None;
        }
        let count = base
            + if width == 0 {
                0
            } else {
                bits(x, *p) as usize & mask(width)
            };
        *p += width;
        lens.get_mut(i..i + count)?.fill(last);
        i += count;
    }
    (lens[256] != 0).then_some(())
}

fn adler(data: &[u8]) -> u32 {
    let (mut a, mut b) = (1u32, 0u32);
    for chunk in data.chunks(5552) {
        b += a * chunk.len() as u32;
        for (i, &byte) in chunk.iter().enumerate() {
            a += byte as u32;
            b += (chunk.len() - i) as u32 * byte as u32;
        }
        a %= 65521;
        b %= 65521;
    }
    (b << 16) | a
}

fn decode(x: &Buffer, y: &mut Buffer, n: usize, limit: usize, zlib: bool) -> Option<usize> {
    if n > CAP - 7 || limit > CAP {
        return None;
    }
    let (mut p, mut end, mut window) = (0, n * 8, 32768);
    if zlib {
        if n < 8
            || x[0] & 15 != 8
            || x[0] > 120
            || x[1] & 32 != 0
            || !u16::from_be_bytes([x[0], x[1]]).is_multiple_of(31)
        {
            return None;
        }
        window = 256 << (x[0] >> 4);
        p = 16;
        end -= 32;
    }
    let mut lens = [0u32; 320];
    let mut lit = [0u32; 32768];
    let mut dist = [0u32; 32768];
    let mut out = 0;
    loop {
        if p + 3 > end {
            return None;
        }
        let header = bits(x, p);
        p += 3;
        let kind = (header >> 1) & 3;
        if kind == 3 {
            return None;
        }
        if kind == 0 {
            p = (p + 7) & !7;
            if p + 32 > end {
                return None;
            }
            let pair = bits(x, p) as u32;
            let size = (pair & 65535) as usize;
            p += 32;
            if (size ^ (pair >> 16) as usize) != 65535 || p + 8 * size > end || out + size > limit {
                return None;
            }
            y[out..out + size].copy_from_slice(&x[p / 8..p / 8 + size]);
            out += size;
            p += 8 * size;
        } else {
            let (split, total) = if kind == 1 {
                lens[..144].fill(8);
                lens[144..256].fill(9);
                lens[256..280].fill(7);
                lens[280..288].fill(8);
                lens[288..].fill(5);
                (288, 320)
            } else {
                if p + 14 > end {
                    return None;
                }
                let sizes = bits(x, p) as usize;
                let split = (sizes & 31) + 257;
                if split > 286 {
                    return None;
                }
                let total = split + ((sizes >> 5) & 31) + 1;
                dynamic(x, &mut p, end, &mut lens[..total], &mut lit)?;
                (split, total)
            };
            let lm = build(&lens[..split], &mut lit, 1)?;
            let dm = build(&lens[split..total], &mut dist, 2)?;
            loop {
                if p >= end {
                    return None;
                }
                let start = p;
                let word = bits(x, p) as usize;
                let entry = lit[word & lm] as usize;
                if entry == 0 {
                    return None;
                }
                let used = entry & 15;
                p += used;
                let sym = entry >> 8;
                if sym < 256 {
                    if out >= limit {
                        return None;
                    }
                    y[out] = sym as u8;
                    out += 1;
                } else if sym == 256 {
                    break;
                } else {
                    let extra = (entry >> 4) & 15;
                    let len = sym - 256 + ((word >> used) & mask(extra));
                    p += extra;
                    let code = dist[(word >> (p - start)) & dm] as usize;
                    if code == 0 {
                        return None;
                    }
                    p += code & 15;
                    let width = (code >> 4) & 15;
                    let d = (code >> 8) + ((word >> (p - start)) & mask(width));
                    p += width;
                    if d > window || d > out || out + len > limit {
                        return None;
                    }
                    if d == 1 {
                        let b = y[out - 1];
                        y[out..out + len].fill(b);
                    } else {
                        for i in out..out + len {
                            y[i] = y[i - d];
                        }
                    }
                    out += len;
                }
            }
        }
        if header & 1 != 0 {
            break;
        }
    }
    if p.div_ceil(8) != end / 8 {
        return None;
    }
    if zlib && adler(&y[..out]).to_be_bytes() != x[n - 4..n] {
        return None;
    }
    Some(out)
}

// The runner always supplies two disjoint, initialized two-MiB buffers.
#[unsafe(no_mangle)]
pub extern "C" fn bench(x: &Buffer, y: &mut Buffer, n: u32, limit: u32, mode: u32) -> u32 {
    if mode > 1 {
        return u32::MAX;
    }
    decode(x, y, n as usize, limit as usize, mode == 1).map_or(u32::MAX, |n| n as u32)
}

struct Writer<'a> {
    y: &'a mut Buffer,
    p: usize,
}

impl Writer<'_> {
    fn put(&mut self, code: u32, width: u32) {
        let j = self.p / 8;
        let bits = code << (self.p % 8);
        let prior = if self.p.is_multiple_of(8) {
            0
        } else {
            self.y[j]
        };
        self.y[j] = prior | bits as u8;
        self.y[j + 1] = (bits >> 8) as u8;
        self.y[j + 2] = (bits >> 16) as u8;
        self.p += width as usize;
    }

    fn reversed(&mut self, code: u32, width: u32) {
        self.put(code.reverse_bits() >> (32 - width), width);
    }

    fn emit(&mut self, sym: u32) {
        match sym {
            0..=143 => self.reversed(sym + 48, 8),
            144..=255 => self.reversed(sym + 256, 9),
            256..=279 => self.reversed(sym - 256, 7),
            _ => self.reversed(sym - 88, 8),
        }
    }

    fn pair(&mut self, len: u32, distance: u32) {
        match len {
            258 => self.emit(285),
            3..=10 => self.emit(len + 254),
            _ => {
                let v = len - 3;
                let width = v.ilog2() - 2;
                self.emit(261 + 4 * width + ((v >> width) & 3));
                self.put(v & ((1 << width) - 1), width);
            }
        }
        let d = distance - 1;
        if d < 4 {
            self.reversed(d, 5);
        } else {
            let width = d.ilog2() - 1;
            self.reversed(2 * width + 2 + ((d >> width) & 1), 5);
            self.put(d & ((1 << width) - 1), width);
        }
    }
}

// Identical hash, latest candidate, greedy matches, fixed codes, stored fallback.
// Use Rust's standard bit operations where available. Check exact encoded bytes.
#[unsafe(no_mangle)]
pub extern "C" fn encode(x: &Buffer, y: &mut Buffer, n: u32, limit: u32, mode: u32) -> u32 {
    let n = n as usize;
    if mode > 1 || n > CAP / 2 || limit as usize > CAP || (limit as usize) < n + n / 8 + 16 {
        return u32::MAX;
    }
    let start = mode as usize * 2;
    if mode == 1 {
        y[..2].copy_from_slice(&[120, 1]);
    }
    let mut recent = [0u32; 32768];
    let mut writer = Writer { y, p: start * 8 };
    writer.put(3, 3);
    let mut i = 0;
    while i < n {
        if i + 2 < n {
            let word = u32::from_le_bytes([x[i], x[i + 1], x[i + 2], 0]);
            let k = (word.wrapping_mul(2654435761) >> 17) as usize;
            let slot = recent[k] as usize;
            recent[k] = (i + 1) as u32;
            if slot > 0 && slot <= i && i + 1 - slot <= 32768 {
                let j = slot - 1;
                let mut len = 0;
                while len <= 250
                    && i + len + 8 <= n
                    && x[i + len..i + len + 8] == x[j + len..j + len + 8]
                {
                    len += 8;
                }
                while len < 258 && i + len < n && x[i + len] == x[j + len] {
                    len += 1;
                }
                if len >= 3 {
                    writer.pair(len as u32, (i - j) as u32);
                    i += len;
                    continue;
                }
            }
        }
        writer.emit(x[i] as u32);
        i += 1;
    }
    writer.emit(256);
    let mut size = writer.p.div_ceil(8);
    if n > 0 && size > start + n + n.div_ceil(65535) * 5 {
        size = start;
        let mut chunks = x[..n].chunks(65535).peekable();
        while let Some(chunk) = chunks.next() {
            y[size] = u8::from(chunks.peek().is_none());
            let len = chunk.len() as u16;
            y[size + 1..size + 3].copy_from_slice(&len.to_le_bytes());
            y[size + 3..size + 5].copy_from_slice(&(!len).to_le_bytes());
            size += 5;
            y[size..size + chunk.len()].copy_from_slice(chunk);
            size += chunk.len();
        }
    }
    if mode == 1 {
        y[size..size + 4].copy_from_slice(&adler(&x[..n]).to_be_bytes());
        size += 4;
    }
    size as u32
}

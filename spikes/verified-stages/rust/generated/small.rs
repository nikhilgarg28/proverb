// Small functions that use each form the exporters cover.

///
/// Gives, for the result `r`:
/// - `a <= r`
/// - `b <= r`
pub fn larger(a: u32, b: u32) -> u32 {
    if a < b { b } else { a }
}

/// Needs:
/// - `lo <= hi`
///
/// Gives, for the result `r`:
/// - `lo <= r`
/// - `r <= hi`
pub fn toward(lo: usize, hi: usize) -> usize {
    if lo < hi { lo + 1 } else { lo }
}

/// Needs:
/// - `lo <= hi`
///
/// Gives, for the result `r`:
/// - `lo <= r`
/// - `r <= hi`
pub fn midpoint(lo: usize, hi: usize) -> usize {
    let gap = hi - lo;
    lo + gap / 2
}

/// Needs:
/// - `lo <= hi`
///
/// Gives, for the result `r`:
/// - `lo <= r`
/// - `r <= hi`
pub fn clamp(x: u32, lo: u32, hi: u32) -> u32 {
    if x < lo {
        return lo;
    }
    if x > hi { hi } else { x }
}

/// how many entries hold `x`
///
/// Gives, for the result `r`:
/// - `r <= xs.len()`
pub fn tally(xs: &[u32], x: u32) -> usize {
    let mut i = 0usize;
    let mut n = 0usize;
    while i < xs.len() {
        if xs[i] == x {
            n = n + 1;
        }
        i = i + 1;
    }
    n
}

pub fn index_of(xs: &[u32], x: u32) -> Option<usize> {
    let mut i = 0usize;
    while i < xs.len() {
        if xs[i] == x {
            return Some(i);
        }
        i = i + 1;
    }
    None
}

/// Needs:
/// - `w <= 1000`
/// - `h <= 1000`
/// - `w * h <= 1000000`
///
/// Gives, for the result `r`:
/// - `r === w * h`
pub fn area(w: u32, h: u32) -> u32 {
    w * h
}

pub fn most_common(xs: &[u32], a: u32, b: u32) -> u32 {
    let na = tally(xs, a);
    let nb = tally(xs, b);
    if na < nb { b } else { a }
}

fn main() -> u32 {
    0
}

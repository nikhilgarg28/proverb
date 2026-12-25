// What one would write for speed: the innermost declaration by name, and an undo list.
pub fn by_name(kinds: &[u32], names: &[u32], out: &mut [usize], count: usize) {
    let mut now = vec![0usize; count];
    let mut undo: Vec<(u32, usize)> = vec![];
    let mut blocks: Vec<usize> = vec![];
    for i in 0..kinds.len() {
        match kinds[i] {
            1 => blocks.push(undo.len()),
            2 => { let to = blocks.pop().unwrap_or(0); while undo.len() > to { let (n, d) = undo.pop().unwrap(); now[n as usize] = d; } }
            3 => { let n = names[i]; undo.push((n, now[n as usize])); now[n as usize] = i + 1; }
            4 => out[i] = now[names[i] as usize],
            _ => {}
        }
    }
}
#[no_mangle] pub extern "C" fn rust_by_name(k: *const u32, n: *const u32, o: *mut usize, len: usize, count: usize) {
    unsafe { by_name(std::slice::from_raw_parts(k, len), std::slice::from_raw_parts(n, len), std::slice::from_raw_parts_mut(o, len), count) }
}
// The algorithm of byname.prvb: the undo list lives in `out` and `link`.
pub fn linked(kinds: &[u32], names: &[u32], out: &mut [usize], link: &mut [usize], now: &mut [usize]) {
    let mut cur = 0;
    for i in 0..kinds.len() {
        match kinds[i] {
            1 => { link[i] = cur; out[i] = 0; cur = i + 1; }
            3 => { let n = names[i] as usize; link[i] = cur; out[i] = now[n]; now[n] = i + 1; cur = i + 1; }
            2 => {
                while cur > 0 {
                    let j = cur - 1;
                    cur = link[j];
                    if kinds[j] == 1 { break; }
                    now[names[j] as usize] = out[j];
                }
                link[i] = 0; out[i] = 0;
            }
            4 => { link[i] = 0; out[i] = now[names[i] as usize]; }
            _ => { link[i] = 0; out[i] = 0; }
        }
    }
}
#[no_mangle] pub extern "C" fn rust_linked(k: *const u32, n: *const u32, o: *mut usize, l: *mut usize, x: *mut usize, len: usize, count: usize) {
    use std::slice::{from_raw_parts, from_raw_parts_mut};
    unsafe { linked(from_raw_parts(k, len), from_raw_parts(n, len), from_raw_parts_mut(o, len), from_raw_parts_mut(l, len), from_raw_parts_mut(x, count)) }
}
#[no_mangle] pub extern "C" fn rust_resolve(k: *const u32, n: *const u32, o: *mut usize, len: usize) {
    unsafe { walk_back::resolve_all(std::slice::from_raw_parts(k, len), std::slice::from_raw_parts(n, len), std::slice::from_raw_parts_mut(o, len)) }
}

mod walk_back {
    // The same algorithm and contract in plain safe Rust.
    fn find(kinds: &[u32], names: &[u32], out: &[usize], name: u32, cur: usize) -> usize {
        let mut r = cur;
        while r > 0 {
            let j = r - 1;
            if kinds[j] == 3 && names[j] == name { return r; }
            r = out[j];
        }
        r
    }
    fn close(kinds: &[u32], out: &[usize], cur: usize) -> usize {
        let mut r = cur;
        while r > 0 {
            let j = r - 1;
            r = out[j];
            if kinds[j] == 1 { return r; }
        }
        0
    }
    #[inline(never)]
    pub fn resolve_all(kinds: &[u32], names: &[u32], out: &mut [usize]) {
        let mut cur = 0;
        for i in 0..kinds.len() {
            match kinds[i] {
                1 | 3 => { out[i] = cur; cur = i + 1; }
                2 => { cur = close(kinds, out, cur); out[i] = 0; }
                4 => out[i] = find(kinds, names, out, names[i], cur),
                _ => out[i] = 0,
            }
        }
    }
}

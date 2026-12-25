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

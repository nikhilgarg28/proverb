pub fn here() -> u32 { 1 }
#[unsafe(no_mangle)] pub extern "C" fn box_take(p: *mut u32) -> u32 { let b = unsafe { Box::from_raw(p) }; *b }
#[unsafe(no_mangle)] pub extern "C" fn box_give(x: u32) -> *mut u32 { Box::into_raw(Box::new(x)) }
// Proverb's `Vec<T, Malloc>` in memory.
#[repr(C)] pub struct PvVec<T> { ptr: *mut T, len: usize, cap: usize }
unsafe fn lend<T, R>(v: *mut PvVec<T>, f: impl FnOnce(&mut Vec<T>) -> R) -> R { unsafe {
    let p = &mut *v;
    let mut r = if p.cap == 0 { Vec::new() } else { Vec::from_raw_parts(p.ptr, p.len, p.cap) };
    let out = f(&mut r);
    let mut r = std::mem::ManuallyDrop::new(r);
    *p = PvVec { ptr: r.as_mut_ptr(), len: r.len(), cap: r.capacity() };
    out
} }
// Rust code that wants a `&mut Vec<u32>`: 1 if the elements stayed where they were
#[unsafe(no_mangle)] pub extern "C" fn nums_sort(v: *mut PvVec<u32>) -> u32 { unsafe {
    lend(v, |r| { let p = r.as_ptr(); r.sort(); r.dedup(); (p == r.as_ptr()) as u32 }) } }
#[unsafe(no_mangle)] pub extern "C" fn nums_grow(v: *mut PvVec<u32>, n: u32) { unsafe { lend(v, |r| r.extend(0..n)) } }
#[unsafe(no_mangle)] pub extern "C" fn nums_empty(v: *mut PvVec<u32>) { unsafe { lend(v, |r| *r = Vec::new()) } }
#[unsafe(no_mangle)] pub extern "C" fn nums_take(v: *mut PvVec<u32>) -> u32 { unsafe { lend(v, |r| std::mem::take(r)).into_iter().sum() } }

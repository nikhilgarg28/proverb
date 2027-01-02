use std::{alloc::{GlobalAlloc, Layout, System}, sync::atomic::{AtomicUsize, Ordering::SeqCst}};
// Not interchangeable with malloc: each block starts 16 bytes or one alignment in.
struct Other; static A: AtomicUsize = AtomicUsize::new(0); static F: AtomicUsize = AtomicUsize::new(0);
fn big(l: Layout) -> (Layout, usize) { let o = l.align().max(16); (Layout::from_size_align(l.size() + o, l.align()).unwrap(), o) }
unsafe impl GlobalAlloc for Other {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 { A.fetch_add(1, SeqCst); let (b, o) = big(l); let p = unsafe { System.alloc(b) }; if p.is_null() { p } else { unsafe { p.add(o) } } }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) { F.fetch_add(1, SeqCst); let (b, o) = big(l); unsafe { System.dealloc(p.sub(o), b) } }
}
#[global_allocator] static G: Other = Other;
fn main() {
    let (a, f) = (A.load(SeqCst), F.load(SeqCst));
    let v = genlib::buffer(9); let s: u32 = v.iter().map(|&b| b as u32).sum(); drop(v);
    let (a1, f1) = (A.load(SeqCst) - a, F.load(SeqCst) - f);
    let b = genlib::MallocBox::new(7u64).unwrap(); let x = *b.get(); drop(b);
    let (a2, f2) = (A.load(SeqCst) - a - a1, F.load(SeqCst) - f - f1);
    println!("sum {s} box {x}; Vec: other allocator {a1}/{f1}; MallocBox: {a2}/{f2}");
    if std::env::args().len() > 1 { let p = genlib::buffer(9).leak().as_mut_ptr(); unsafe extern "C" { fn free(p: *mut std::ffi::c_void); } unsafe { free(p.cast()) } println!("mixed: survived") }
}

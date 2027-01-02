//! Sets an allocator whose pointers `free` can't take: each block starts 16 bytes after malloc's.
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
struct Shifted;
static LIVE: AtomicUsize = AtomicUsize::new(0);
static MADE: AtomicUsize = AtomicUsize::new(0);
unsafe impl GlobalAlloc for Shifted {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        LIVE.fetch_add(1, Relaxed); MADE.fetch_add(1, Relaxed);
        unsafe { System.alloc(Layout::from_size_align_unchecked(l.size() + 4096, l.align().max(16))).add(16 * (l.align().max(16) / 16)) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        LIVE.fetch_sub(1, Relaxed);
        unsafe { System.dealloc(p.sub(16 * (l.align().max(16) / 16)), Layout::from_size_align_unchecked(l.size() + 4096, l.align().max(16))) }
    }
}
#[global_allocator]
static A: Shifted = Shifted;
pub struct Names { all: Vec<String> }
impl Names {
    pub fn new() -> Names { Names { all: vec![] } }
    pub fn add(&mut self, s: String) { self.all.push(s) }
    pub fn join(&self) -> String { self.all.join("+") }
}
pub fn made() -> u32 { MADE.load(Relaxed) as u32 }
pub fn take(s: String) -> u32 { let n = s.len() as u32; drop(s); n }
pub fn word(n: u32) -> String { "fig".repeat(n as usize) }

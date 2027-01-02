//! TEMPORARY measurement allocator. Never commit.
use std::alloc::{GlobalAlloc, Layout};
use std::cell::{Cell, UnsafeCell};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
const REGION: usize = 64 << 30;
const CHUNK: usize = 1 << 18;
static BASE: AtomicUsize = AtomicUsize::new(0);
static NEXT: AtomicUsize = AtomicUsize::new(0);
pub static ON: AtomicBool = AtomicBool::new(false);
unsafe extern "C" {
    fn mmap(a: *mut u8, n: usize, p: i32, f: i32, fd: i32, o: i64) -> *mut u8;
}
#[repr(C)]
struct Head { owner: usize, live: usize, remote: AtomicUsize, retired: bool, next: *mut Head }
struct Tl { cur: Cell<usize>, end: Cell<usize>, free: UnsafeCell<*mut Head> }
thread_local! { static T: Tl = const { Tl { cur: Cell::new(0), end: Cell::new(0), free: UnsafeCell::new(std::ptr::null_mut()) } }; }
pub fn start() {
    if std::env::var_os("PROF_ARENA").is_none() { return; }
    unsafe {
        let p = mmap(std::ptr::null_mut(), REGION + CHUNK, 3, 0x4022, -1, 0);
        assert!(p as isize != -1);
        BASE.store((p as usize + CHUNK - 1) & !(CHUNK - 1), Relaxed);
    }
    ON.store(true, Relaxed);
}
pub struct Alloc<A>(pub A);
#[inline(always)]
fn owned(p: usize) -> bool { p.wrapping_sub(BASE.load(Relaxed)) < REGION && ON.load(Relaxed) }
#[cold]
unsafe fn refill(t: &Tl) {
    unsafe {
        let me = t as *const Tl as usize;
        if t.cur.get() != 0 {
            let h = ((t.end.get() - 1) & !(CHUNK - 1)) as *mut Head;
            (*h).retired = true;
            if (*h).live == (*h).remote.load(Relaxed) { (*h).next = *t.free.get(); *t.free.get() = h; }
        }
        let f = *t.free.get();
        let h = if !f.is_null() { *t.free.get() = (*f).next; f } else { (BASE.load(Relaxed) + NEXT.fetch_add(CHUNK, Relaxed)) as *mut Head };
        h.write(Head { owner: me, live: 0, remote: AtomicUsize::new(0), retired: false, next: std::ptr::null_mut() });
        t.cur.set(h as usize + 64);
        t.end.set(h as usize + CHUNK);
    }
}
unsafe impl<A: GlobalAlloc> GlobalAlloc for Alloc<A> {
    #[inline]
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        proverb_core::prof::add(24, 1);
        proverb_core::prof::add(25, l.size() as u64);
        if ON.load(Relaxed) && l.size() <= 8192 && l.align() <= 64 && proverb_core::prof::in_goal() {
            return T.with(|t| unsafe {
                let mut p = (t.cur.get() + l.align() - 1) & !(l.align() - 1);
                if t.cur.get() == 0 || p + l.size() > t.end.get() { refill(t); p = (t.cur.get() + l.align() - 1) & !(l.align() - 1); }
                t.cur.set(p + l.size());
                let h = (p & !(CHUNK - 1)) as *mut Head;
                (*h).live += 1;
                p as *mut u8
            });
        }
        unsafe { self.0.alloc(l) }
    }
    #[inline]
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        if owned(p as usize) {
            let _ = T.try_with(|t| unsafe {
                let h = (p as usize & !(CHUNK - 1)) as *mut Head;
                if (*h).owner == t as *const Tl as usize {
                    (*h).live -= 1;
                    if (*h).retired && (*h).live == (*h).remote.load(Relaxed) { (*h).next = *t.free.get(); *t.free.get() = h; (*h).retired = false; }
                } else { (*h).remote.fetch_add(1, Relaxed); }
            });
            return;
        }
        unsafe { self.0.dealloc(p, l) }
    }
    #[inline]
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 { proverb_core::prof::add(24, 1); proverb_core::prof::add(25, l.size() as u64); unsafe { self.0.alloc_zeroed(l) } }
    #[inline]
    unsafe fn realloc(&self, p: *mut u8, l: Layout, n: usize) -> *mut u8 {
        if owned(p as usize) {
            unsafe {
                let grown = T.with(|t| if p as usize + l.size() == t.cur.get() && p as usize + n <= t.end.get() { t.cur.set(p as usize + n); true } else { false });
                if grown { return p; }
                let q = self.alloc(Layout::from_size_align_unchecked(n, l.align()));
                std::ptr::copy_nonoverlapping(p, q, l.size().min(n));
                self.dealloc(p, l);
                return q;
            }
        }
        unsafe { self.0.realloc(p, l, n) }
    }
}

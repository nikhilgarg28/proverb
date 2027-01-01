use rayon::prelude::*;
use std::{cell::UnsafeCell, collections::HashSet, ffi::c_void, mem::MaybeUninit, sync::{Mutex, atomic::{AtomicU32, Ordering::SeqCst}}};
// ---- ordinary generic Rust. `f` borrows for the call and runs on many threads
pub fn sum<F: Fn(u32) -> u32 + Send + Sync>(n: u32, f: F) -> u32 { (0..n).into_par_iter().map(f).sum() }
// values of `T` are made on many threads, sent, sorted there and dropped
pub fn sorted<T: Ord + Send, F: Fn(u32) -> T + Send + Sync>(n: u32, f: F) -> Vec<T> { let mut v: Vec<T> = (0..n).into_par_iter().map(f).collect(); v.par_sort(); v }
// kept after the call
type Job = Box<dyn Fn(u32) -> u32 + Send + Sync>;
static KEPT: Mutex<Vec<Job>> = Mutex::new(vec![]);
pub fn keep(f: impl Fn(u32) -> u32 + Send + Sync + 'static) { KEPT.lock().unwrap().push(Box::new(f)) }
pub fn run_kept(n: u32) -> u32 { let j = KEPT.lock().unwrap().pop().unwrap(); std::thread::spawn(move || j(n)).join().unwrap() }
// ---- what the bridge would print
static THREADS: Mutex<Option<HashSet<std::thread::ThreadId>>> = Mutex::new(None);
static DROPS: AtomicU32 = AtomicU32::new(0);
#[unsafe(no_mangle)] extern "C" fn r_calls() -> u32 { CALLS.load(SeqCst) }
static CALLS: AtomicU32 = AtomicU32::new(0);
#[unsafe(no_mangle)] extern "C" fn r_seen() { CALLS.fetch_add(1, SeqCst); THREADS.lock().unwrap().get_or_insert_default().insert(std::thread::current().id()); }
#[unsafe(no_mangle)] extern "C" fn r_threads() -> u32 { THREADS.lock().unwrap().as_ref().map_or(0, |t| t.len() as u32) }
#[unsafe(no_mangle)] extern "C" fn r_dropped() { DROPS.fetch_add(1, SeqCst); }
#[unsafe(no_mangle)] extern "C" fn r_drops() -> u32 { DROPS.load(SeqCst) }
unsafe extern "C" { fn malloc(n: usize) -> *mut c_void; fn free(p: *mut c_void); }
// a borrow of the program's closure. Proverb checked that it has `Send`
struct Lent<'a> { c: &'a c_void, run: extern "C" fn(*const c_void, u32) -> u32 }
unsafe impl Send for Lent<'_> {} unsafe impl Sync for Lent<'_> {}
#[unsafe(no_mangle)] extern "C" fn r_sum<'a>(n: u32, c: &'a c_void, run: extern "C" fn(*const c_void, u32) -> u32) -> u32 { let l = Lent { c, run }; sum(n, move |i| { let l = &l; (l.run)(l.c, i) }) }
// the closure itself
struct Own { c: *mut c_void, run: extern "C" fn(*const c_void, u32) -> u32, end: extern "C" fn(*mut c_void) }
unsafe impl Send for Own {} unsafe impl Sync for Own {}
impl Drop for Own { fn drop(&mut self) { (self.end)(self.c) } }
#[unsafe(no_mangle)] extern "C" fn r_keep(c: *mut c_void, run: extern "C" fn(*const c_void, u32) -> u32, end: extern "C" fn(*mut c_void)) { let o = Own { c, run, end }; keep(move |i| { let o = &o; (o.run)(o.c, i) }) }
#[unsafe(no_mangle)] extern "C" fn r_run_kept(n: u32) -> u32 { run_kept(n) }
// a value of the program, with its own bytes
#[repr(C, align(8))] struct Name(UnsafeCell<MaybeUninit<[u64; 2]>>);
unsafe impl Send for Name {} unsafe impl Sync for Name {}
struct Vt { cmp: extern "C" fn(*const c_void, *const c_void) -> bool, end: extern "C" fn(*mut c_void) }
static VT: std::sync::OnceLock<Vt> = std::sync::OnceLock::new();
fn p(n: &Name) -> *const c_void { n.0.get().cast() }
impl Drop for Name { fn drop(&mut self) { unsafe { let b = malloc(16); b.cast::<[u64; 2]>().write(self.0.get().cast::<[u64; 2]>().read()); (VT.get().unwrap().end)(b) } } }
impl PartialEq for Name { fn eq(&self, o: &Self) -> bool { self.cmp(o).is_eq() } } impl Eq for Name {}
impl PartialOrd for Name { fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> { Some(self.cmp(o)) } }
impl Ord for Name { fn cmp(&self, o: &Self) -> std::cmp::Ordering { let l = VT.get().unwrap().cmp; if l(p(self), p(o)) { std::cmp::Ordering::Less } else if l(p(o), p(self)) { std::cmp::Ordering::Greater } else { std::cmp::Ordering::Equal } } }
#[unsafe(no_mangle)] extern "C" fn r_sorted<'a>(n: u32, c: &'a c_void, make: extern "C" fn(*const c_void, u32) -> *mut c_void, less: extern "C" fn(*const c_void, *const c_void) -> bool, end: extern "C" fn(*mut c_void), key: extern "C" fn(*const c_void) -> u32) -> u32 {
    let _ = VT.set(Vt { cmp: less, end }); let l = (c as *const c_void as usize, make);
    let v: Vec<Name> = sorted(n, move |i| unsafe { let b = (l.1)(l.0 as *const c_void, i); let v = Name(UnsafeCell::new(MaybeUninit::new(b.cast::<[u64; 2]>().read()))); free(b); v });
    // the caller checks the order through the program's own `key`
    v.iter().enumerate().filter(|(i, x)| key(p(x)) == *i as u32).count() as u32
}
pub fn nothing() {}

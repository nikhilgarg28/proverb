//! Study only: exclusive time by named phase, and counts, one line per hole.
use std::cell::RefCell;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
static NAMES: Mutex<Vec<&'static str>> = Mutex::new(Vec::new());
pub const N: usize = 128;
pub fn id(slot: &AtomicU32, name: &'static str) -> usize {
    let i = slot.load(Relaxed);
    if i != 0 { return i as usize; }
    let mut n = NAMES.lock().unwrap();
    if n.is_empty() { n.push("outside"); }
    let i = n.iter().position(|x| *x == name).unwrap_or_else(|| { n.push(name); n.len() - 1 });
    slot.store(i as u32, Relaxed);
    i
}
fn now() -> u64 { unsafe { std::arch::x86_64::_rdtsc() } }
struct S { last: u64, cur: usize, t: [u64; N], c: [u64; N], hole: bool, winner: &'static str, out: Option<std::fs::File>, start: u64 }
thread_local! { static S_: RefCell<S> = RefCell::new(S { last: now(), cur: 0, t: [0; N], c: [0; N], hole: false, winner: "", start: 0,
    out: std::env::var("STUDY").ok().and_then(|p| std::fs::OpenOptions::new().create(true).append(true).open(p).ok()) }); }
pub struct Guard(usize);
pub fn phase(i: usize) -> Guard {
    S_.with(|s| { let s = &mut *s.borrow_mut(); let n = now(); s.t[s.cur] += n - s.last; s.last = n; let was = s.cur; s.cur = i; s.c[i] += 1; Guard(was) })
}
impl Drop for Guard { fn drop(&mut self) { S_.with(|s| { let s = &mut *s.borrow_mut(); let n = now(); s.t[s.cur] += n - s.last; s.last = n; s.cur = self.0; }) } }
pub fn count(i: usize, k: usize) { S_.with(|s| s.borrow_mut().c[i] += k as u64) }
pub fn won(name: &'static str) { S_.with(|s| s.borrow_mut().winner = name) }
pub fn in_hole() -> bool { S_.with(|s| s.borrow().hole) }
pub fn current() -> usize { S_.with(|s| s.borrow().cur) }
fn dump(s: &mut S, what: &str) {
    use std::io::Write;
    let names = NAMES.lock().unwrap().clone();
    let mut l = format!("{what} total={}", now() - s.start);
    for (i, n) in names.iter().enumerate() { if s.t[i] > 0 || s.c[i] > 0 { l += &format!(" {n}={}/{}", s.t[i], s.c[i]); } }
    l.push('\n');
    if let Some(f) = &mut s.out { let _ = f.write_all(l.as_bytes()); }
    s.t = [0; N]; s.c = [0; N];
}
/// Everything since the last dump, as a line of its own; then a hole begins.
pub fn hole_begins() { S_.with(|s| { let s = &mut *s.borrow_mut(); let n = now(); s.t[s.cur] += n - s.last; s.last = n; dump(s, "BETWEEN"); s.hole = true; s.winner = "?"; s.start = n; }) }
pub fn hole_ends(info: &str) { S_.with(|s| { let s = &mut *s.borrow_mut(); let n = now(); s.t[s.cur] += n - s.last; s.last = n; let w = format!("HOLE winner={} {info}", s.winner); dump(s, &w); s.hole = false; s.start = now(); }) }
#[macro_export]
macro_rules! phase { ($n:expr) => { $crate::study::phase({ static I: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0); $crate::study::id(&I, $n) }) }; }
#[macro_export]
macro_rules! count { ($n:expr, $k:expr) => { $crate::study::count({ static I: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0); $crate::study::id(&I, $n) }, $k) }; }
/// Whether `linear`'s own check of its proof is running.
pub fn lin_check() -> bool { let c = current(); NAMES.lock().unwrap().get(c).is_some_and(|n| *n == "lin:check") }

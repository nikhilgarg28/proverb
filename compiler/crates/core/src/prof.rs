//! TEMPORARY profile counters. Never commit.
use std::cell::{Cell, RefCell};
use std::time::Instant;
pub const N: usize = 26;
pub const NAMES: [&str; N] = ["mk","new","equal","equal_run","infer","infer_run","whnf","whnf_run","subst_run","holes","hole_ns","lin","lin_ns","lin_ok","found_ns","tree","tree_ns","tid","tid_ns","kcalls","kcalls_ns","shift_run","tree_nodes","x","allocs","alloc_bytes"];
thread_local! { pub static C: [Cell<u64>; N] = const { [const { Cell::new(0) }; N] }; pub static WHO: RefCell<String> = const { RefCell::new(String::new()) }; static DEPTH: [Cell<u32>; N] = const { [const { Cell::new(0) }; N] }; }
#[inline] pub fn add(i: usize, n: u64) { let _ = C.try_with(|c| c[i].set(c[i].get() + n)); }
thread_local! { static GOAL: Cell<bool> = const { Cell::new(false) }; }
#[inline] pub fn in_goal() -> bool { GOAL.try_with(|g| g.get()).unwrap_or(false) }
pub fn snap() -> [u64; N] { C.with(|c| std::array::from_fn(|i| c[i].get())) }
/// time of the outermost call only
pub fn time<R>(count: usize, ns: usize, f: impl FnOnce() -> R) -> R {
    add(count, 1);
    let d = DEPTH.with(|d| { let v = d[ns].get(); d[ns].set(v + 1); v });
    let t = Instant::now();
    let r = f();
    DEPTH.with(|d| d[ns].set(d[ns].get() - 1));
    if d == 0 { add(ns, t.elapsed().as_nanos() as u64); }
    r
}
pub fn span<R>(kind: &str, name: &str, f: impl FnOnce() -> R) -> R {
    let b = snap(); let t = Instant::now();
    if kind != "hole" { WHO.with(|w| *w.borrow_mut() = name.to_string()); }
    if kind == "hole" { GOAL.with(|g| g.set(true)); }
    let r = f();
    if kind == "hole" { GOAL.with(|g| g.set(false)); }
    let ns = t.elapsed().as_nanos(); let a = snap();
    let mut s = format!("PROF\t{kind}\t{}\t{}\t{ns}", WHO.with(|w| w.borrow().clone()), if kind == "hole" { name } else { "" });
    for i in 0..N { s.push_str(&format!("\t{}", a[i] - b[i])); }
    eprintln!("{s}");
    r
}

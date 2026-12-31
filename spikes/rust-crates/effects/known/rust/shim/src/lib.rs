//! Functions that are known to do something. `//=` says what has to be found,
//! `//+` says what has to be found among others, `?` is "can't tell".
use std::sync::{Mutex, RwLock, mpsc::Receiver};
type Job = Box<dyn Fn() -> u32>;

//=
pub fn rs_nothing(a: u32) -> u32 { a ^ 1 }
//= Abort
pub fn rs_index(a: &[u32], i: usize) -> u32 { a[i] }
//= Heap Abort
pub fn rs_box(a: u32) -> Box<u32> { Box::new(a) }
//+ Deadlock
pub fn rs_lock(m: &Mutex<u32>) -> u32 { *m.lock().unwrap() }
//+ Deadlock
pub fn rs_read_lock(m: &RwLock<u32>) -> u32 { *m.read().unwrap() }
//+ Deadlock
pub fn rs_receive(r: &Receiver<u32>) -> u32 { r.recv().unwrap() }
//+ Spawn
pub fn rs_spawn() { std::thread::spawn(|| ()); }
//+ Waits
pub fn rs_sleep() { std::thread::sleep(std::time::Duration::from_millis(1)); }
//+ Host
pub fn rs_print() { println!("hello"); }
//+ Host
pub fn rs_file() -> bool { std::fs::read("a").is_ok() }
//+ Host
pub fn rs_env() -> bool { std::env::var("A").is_ok() }
//+ Host
pub fn rs_clock() -> std::time::Instant { std::time::Instant::now() }
//= ?
pub fn rs_c() -> i32 { unsafe extern "C" { fn getpid() -> i32; } unsafe { getpid() } }

fn reads() -> u32 { std::fs::read("a").map_or(0, |v| v.len() as u32) }
struct Reads;
impl Drop for Reads { fn drop(&mut self) { reads(); } }
impl std::fmt::Display for Reads { fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { reads(); f.write_str("a") } }
//+ Host
pub fn rs_through_dyn() -> u32 { let f: Job = Box::new(reads); f() }
//+ Host
pub fn rs_through_pointer(b: bool) -> u32 { let f: fn() -> u32 = if b { reads } else { || 1 }; std::hint::black_box(f)() }
//+ Host
pub fn rs_through_drop() { let _a = Reads; }
//+ Host
pub fn rs_through_dyn_drop() { let _a: Box<dyn std::any::Any> = Box::new(Reads); }
//+ Host
pub fn rs_through_format() -> String { format!("{}", std::mem::ManuallyDrop::new(Reads).to_string()) }
static TABLE: [fn() -> u32; 1] = [reads];
//+ Host
pub fn rs_through_static(i: usize) -> u32 { TABLE[i]() }
//+ Waits
pub fn rs_loops() -> ! { loop { std::thread::sleep(std::time::Duration::from_millis(1)); } }
//= Abort
pub fn rs_message(a: u32) { if a > 1 { panic!("{}", Reads) } }
//+ Globals
pub fn rs_count() -> u32 { static N: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0); N.fetch_add(1, std::sync::atomic::Ordering::Relaxed) }

"""Panic sources in code with no Cargo dependencies, and two ways to forget."""
from trials import WORK, run, Q, write
from panic import ABORT
import shutil

STD = r'''
use std::{cell::RefCell, fmt, panic::{AssertUnwindSafe, catch_unwind}, thread};
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};

fn probe(name: &str, op: impl FnOnce()) {
    let mut n = 1;
    let caught = catch_unwind(AssertUnwindSafe(|| {
        n = 0;
        std::hint::black_box(n);
        op();
        n = 1;
    })).is_err();
    assert!(caught && n == 0);
    println!("{name} caught x={n}");
}
struct Bad;
impl fmt::Display for Bad {
    fn fmt(&self, _: &mut fmt::Formatter<'_>) -> fmt::Result { Err(fmt::Error) }
}
struct OnDrop;
impl Drop for OnDrop { fn drop(&mut self) { panic!("drop"); } }

#[must_use]
struct Buf(Vec<u8>);
static BUSY: AtomicBool = AtomicBool::new(false);
#[must_use]
struct Ticket(u32);
impl Drop for Ticket { fn drop(&mut self) { BUSY.store(false, SeqCst); } }

fn main() {
    let mut v = Vec::<u8>::new();
    assert!(v.try_reserve(usize::MAX).is_err());
    probe("capacity", || v.reserve(usize::MAX));
    let cell = RefCell::new(0);
    let _guard = cell.borrow();
    assert!(cell.try_borrow_mut().is_err());
    probe("borrow", || { *cell.borrow_mut() = 1; });
    probe("format", || { let _ = format!("{Bad}"); });
    probe("drop", || drop(OnDrop));
    probe("scope", || thread::scope(|s| { s.spawn(|| panic!("worker")); }));
    assert!(thread::spawn(|| panic!("worker")).join().is_err());
    println!("worker survived");
    let b = Buf(vec![1,2,3]);
    assert_eq!(b.0.len(), 3);
    std::mem::forget(b);
    BUSY.store(true, SeqCst);
    let t = Ticket(7);
    assert_eq!(t.0,7);
    std::mem::forget(t);
    assert!(BUSY.load(SeqCst));
    println!("forgot buffer and ticket, busy=true");
}
'''

BARE = r'''
#![no_std]
#![no_main]
extern crate alloc;
use alloc::vec::Vec;
use core::alloc::{GlobalAlloc,Layout};
struct Fail;
// SAFETY: decline every request, never hand out storage.
unsafe impl GlobalAlloc for Fail {
    unsafe fn alloc(&self, _: Layout) -> *mut u8 { core::ptr::null_mut() }
    unsafe fn dealloc(&self, _: *mut u8, _: Layout) {}
}
#[global_allocator] static A: Fail = Fail;
#[link(name="System")]
unsafe extern "C" { fn _exit(code: i32) -> !; }
// The prebuilt Mac alloc archive references this even with panic=abort.
// SAFETY: a freestanding abort-only test has no unwinder. Exit 75 would
// invalidate the experiment if the placeholder is ever invoked.
#[unsafe(no_mangle)] pub extern "C" fn rust_eh_personality() -> ! {
    // SAFETY: a distinct integer status for the test harness.
    unsafe { _exit(75) }
}
#[panic_handler] fn failed(_: &core::panic::PanicInfo) -> ! {
    // SAFETY: the platform C runtime accepts an integer exit status.
    unsafe { _exit(74) }
}
// SAFETY: sole C entry point, no arguments accessed, no unwind.
#[unsafe(no_mangle)] pub extern "C" fn main(_: i32, _: *const *const u8) -> i32 {
    let mut v = Vec::<u8>::new();
    ACTION
    core::hint::black_box(v);
    0
}
'''

def trial():
    d=WORK/"pure"
    if d.exists(): shutil.rmtree(d)
    base='[package]\nname="pure"\nversion="0.1.0"\nedition="2024"\n[workspace]\n'
    write(d/"Cargo.toml",base)
    write(d/"src/main.rs",STD)
    for profile in [[],["--release"]]:
        p=run(Q,"run","--offline",*profile,cwd=d,env={"RUSTFLAGS":"-Dwarnings"})
        print([l for l in p.stdout.splitlines() if "caught x" in l or "survived" in l or "busy=true" in l])
        assert p.stdout.count("caught x=0")==5
    write(d/"Cargo.toml",base+ABORT)
    for action,expected in [("if v.try_reserve(1).is_ok() { return 2; }",0),("v.push(42);",74)]:
        write(d/"src/main.rs",BARE.replace("ACTION",action))
        for profile in [[],["--release"]]:
            p=run(Q,"run","--offline",*profile,cwd=d,ok=False,env={"RUSTFLAGS":"-Dwarnings"})
            print(action,profile,p.returncode,flush=True)
            assert p.returncode==expected,p.stdout[-1900:]

if __name__=="__main__": trial()

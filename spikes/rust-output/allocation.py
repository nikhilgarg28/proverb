"""A test allocator fails the next allocation, then delegates normally."""
from panic import *
import signal

def trial():
    d=WORK/"allocation"
    if d.exists(): shutil.rmtree(d)
    package(d,"allocation",ABORT+'[dependencies]\nproverb-support = {path="../../support"}\n','''
use proverb_support::TryPush;
use std::alloc::{GlobalAlloc, System, Layout};
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};

struct Test;
static FAIL: AtomicBool = AtomicBool::new(false);
#[global_allocator]
static ALLOC: Test = Test;
// SAFETY: only the documented null failure path differs from System.
// All successful allocations and their deallocations use System.
unsafe impl GlobalAlloc for Test {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        if FAIL.swap(false, SeqCst) { return std::ptr::null_mut(); }
        // SAFETY: layout came from the allocator interface unchanged.
        unsafe { System.alloc(l) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        // SAFETY: every non-null allocation is System's, with this layout.
        unsafe { System.dealloc(p,l) }
    }
}
fn main() {
    let direct = std::env::args().len() > 1;
    let mut v = Vec::new();
    let item = String::from("original");
    FAIL.store(true,SeqCst);
    if direct { v.push(item); std::hint::black_box(v); return; }
    let item = TryPush::try_push(&mut v, item).unwrap_err();
    assert_eq!(item, "original");
    assert!(v.is_empty());
    assert!(!FAIL.load(SeqCst));
    TryPush::try_push(&mut v, item).unwrap();
    assert_eq!(v, ["original"]);
    println!("recovered and retried");
}
''',"main")
    for profile in [""," --release"]:
        assert "recovered and retried" in cargo(d,"run"+profile,0,RUSTFLAGS="-Dwarnings")
        p=cargo(d,"run"+profile+" -- direct",-signal.SIGABRT,RUSTFLAGS="-Dwarnings")
        print(p.strip().splitlines()[-2:])
    # Check the actual stable toolchain instead of guessing about allocator APIs.
    for title,body in [
        ("box","let _ = Box::try_new(1u32);"),
        ("vec", "let mut v: Vec<u32, std::alloc::System> = Vec::new_in(std::alloc::System); v.try_reserve(1).unwrap(); v.push(42); assert_eq!(v[0],42);"),
        ("push","let mut v = Vec::new(); v.try_push(42u32).unwrap();"),
        ("allocator","fn f<A: std::alloc::Allocator>(a:A) { let _:Vec<u32,A> = Vec::new_in(a); } f(std::alloc::System);")
    ]:
        write(d/"src/main.rs","fn main() { "+body+" }")
        p=run(Q,"run","--offline",cwd=d,ok=False)
        print(title,p.returncode,[l for l in p.stdout.splitlines() if l.startswith("error[")])

if __name__=="__main__": trial()

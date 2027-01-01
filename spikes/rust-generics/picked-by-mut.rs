// A type that Rust picks, lent as `&mut S`: the value moves into the stand-in for the call, and back after it.
use std::{cell::Cell, mem::{ManuallyDrop, forget, swap}, ptr};
thread_local!{ static LIVE: Cell<i32> = Cell::new(0); }
trait Sink { fn put(&mut self, n: u32); fn total(&self) -> u32; fn fresh() -> Self where Self: Sized; fn copy(&self) -> Self where Self: Sized; }
struct Sum { t: u32, text: String } // owns memory: a double drop or a leak shows
impl Sum { fn new(t: u32) -> Self { LIVE.set(LIVE.get()+1); Sum { t, text: "x".repeat(40) } } }
impl Drop for Sum { fn drop(&mut self) { LIVE.set(LIVE.get()-1); assert_eq!(self.text.len(), 40); } }
impl Sink for Sum { fn put(&mut self, n: u32) { self.t += n } fn total(&self) -> u32 { self.t } fn fresh() -> Self { Sum::new(1000) } fn copy(&self) -> Self { Sum::new(self.t) } }
struct Table { put: unsafe fn(*mut (), u32), total: unsafe fn(*const ()) -> u32, fresh: fn() -> *mut (), copy: unsafe fn(*const ()) -> *mut (), drop: unsafe fn(*mut ()) }
struct Of<S>(S);
impl<S: Sink> Of<S> { const T: &'static Table = &Table {
    put: |p, n| unsafe { (*p.cast::<S>()).put(n) }, total: |p| unsafe { (*p.cast::<S>()).total() },
    fresh: || Box::into_raw(Box::new(S::fresh())).cast(), copy: |p| unsafe { Box::into_raw(Box::new((*p.cast::<S>()).copy())).cast() }, drop: |p| unsafe { drop(Box::from_raw(p.cast::<S>())) } }; }
// the one type that the program's code is compiled for
struct Any1 { p: *mut (), t: &'static Table }
impl Drop for Any1 { fn drop(&mut self) { unsafe { (self.t.drop)(self.p) } } }
impl Any1 { fn put(&mut self, n: u32) { unsafe { (self.t.put)(self.p, n) } } fn total(&self) -> u32 { unsafe { (self.t.total)(self.p) } } fn copy(&self) -> Any1 { Any1 { p: unsafe { (self.t.copy)(self.p) }, t: self.t } } }
// the program, which treats them as any two values; the table comes as an argument, for `S::fresh()`
fn save(t: &'static Table, a: &mut Any1, b: &mut Any1) { a.put(1); *a = a.copy(); swap(a, b); *b = Any1 { p: (t.fresh)(), t }; a.put(5); }
fn bridge<S: Sink>(a: &mut S, b: &mut S) { unsafe {
    struct Abort; impl Drop for Abort { fn drop(&mut self) { std::process::abort() } } let guard = Abort;
    let into = |x: &mut S| Any1 { p: Box::into_raw(Box::new(ptr::read(x))).cast(), t: Of::<S>::T };
    let (mut x, mut y) = (into(a), into(b)); save(Of::<S>::T, &mut x, &mut y);
    let back = |v: Any1, to: &mut S| { let v = ManuallyDrop::new(v); ptr::write(to, *Box::from_raw(v.p.cast::<S>())) };
    back(x, a); back(y, b); forget(guard); } }
fn main() { { let (mut a, mut b) = (Sum::new(1), Sum::new(20)); bridge(&mut a, &mut b);
    println!("a {} b {}", a.total(), b.total()); assert_eq!((a.total(), b.total()), (25, 1000)); } println!("left alive: {}", LIVE.get()); assert_eq!(LIVE.get(), 0); }

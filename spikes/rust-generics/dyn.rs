// The same generic Rust code over a program type: its own bytes, or one `dyn` type for every program type
use std::{cmp::Ordering, collections::HashMap, hash::{Hash, Hasher}, time::Instant, hint::black_box};
#[repr(C)] pub struct N { id: u64, twin: u64 }
#[unsafe(no_mangle)] #[inline(never)] extern "C" fn cmp(a: *const N, b: *const N) -> i8 { unsafe { (*a).id.cmp(&(*b).id) as i8 } }
#[unsafe(no_mangle)] #[inline(never)] extern "C" fn hash(a: *const N, h: &mut &mut dyn Hasher) { unsafe { h.write_u64((*a).id) } }
struct Bytes(N);
impl PartialEq for Bytes { fn eq(&self, o: &Self) -> bool { (black_box(&VT).cmp)(&self.0, &o.0) == 0 } } impl Eq for Bytes {}
impl PartialOrd for Bytes { fn partial_cmp(&self, o: &Self) -> Option<Ordering> { Some(self.cmp(o)) } }
impl Ord for Bytes { fn cmp(&self, o: &Self) -> Ordering { (black_box(&VT).cmp)(&self.0, &o.0).cmp(&0) } }
impl Hash for Bytes { fn hash<H: Hasher>(&self, h: &mut H) { let mut d: &mut dyn Hasher = h; (black_box(&VT).hash)(&self.0, &mut d) } }
struct Vt { cmp: extern "C" fn(*const N, *const N) -> i8, hash: extern "C" fn(*const N, &mut &mut dyn Hasher), drop: unsafe fn(*mut N) }
static VT: Vt = Vt { cmp, hash, drop: |p| unsafe { drop(Box::from_raw(p)) } };
struct Dyn { p: *mut N, vt: &'static Vt }
impl Drop for Dyn { fn drop(&mut self) { unsafe { (self.vt.drop)(self.p) } } }
impl PartialEq for Dyn { fn eq(&self, o: &Self) -> bool { (self.vt.cmp)(self.p, o.p) == 0 } } impl Eq for Dyn {}
impl PartialOrd for Dyn { fn partial_cmp(&self, o: &Self) -> Option<Ordering> { Some(self.cmp(o)) } }
impl Ord for Dyn { fn cmp(&self, o: &Self) -> Ordering { (self.vt.cmp)(self.p, o.p).cmp(&0) } }
impl Hash for Dyn { fn hash<H: Hasher>(&self, h: &mut H) { let mut d: &mut dyn Hasher = h; (self.vt.hash)(self.p, &mut d) } }
fn key(i: u64) -> u64 { i.wrapping_mul(0x9E3779B97F4A7C15) }
fn go<T: Ord + Hash>(name: &str, mk: impl Fn(u64) -> T) { const N: u64 = 1_000_000;
    let mut best = [f64::MAX; 3];
    for _ in 0..3 {
        let t = Instant::now(); let mut v: Vec<T> = (0..N).map(|i| mk(key(i))).collect(); best[0] = best[0].min(t.elapsed().as_secs_f64());
        let t = Instant::now(); v.sort(); best[1] = best[1].min(t.elapsed().as_secs_f64());
        let t = Instant::now(); let mut m = HashMap::new(); for (i, k) in v.into_iter().enumerate() { m.insert(k, i); } for i in 0..N { black_box(m.get(&mk(key(i)))); } best[2] = best[2].min(t.elapsed().as_secs_f64());
    }
    println!("{name:6} make {:5.0} ms, sort {:5.0} ms, map {:5.0} ms", best[0]*1e3, best[1]*1e3, best[2]*1e3);
}
fn main() { go("bytes", |i| Bytes(N { id: i, twin: i })); go("dyn", |i| Dyn { p: Box::into_raw(Box::new(N { id: i, twin: i })), vt: black_box(&VT) });
    // one Rust type for all program types: `Any` can't tell them apart
    struct Other(#[allow(dead_code)] u8); let _ = Other(1);
    let b: Box<dyn std::any::Any> = Box::new(Dyn { p: Box::into_raw(Box::new(N { id: 1, twin: 1 })), vt: &VT }); println!("a `Name` comes back where the program asked for an `Account`: {}", b.downcast::<Dyn>().is_ok()); }

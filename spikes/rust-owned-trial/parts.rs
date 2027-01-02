// Model the boundary using Rust's public raw parts operations on both sides.
// Do not inspect the private field order of either Rust container.
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
static DROPS: AtomicUsize = AtomicUsize::new(0);
#[repr(align(64))]
struct Item(u32);
impl Drop for Item {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Relaxed);
    }
}
fn round<T>(v: Vec<T>) -> Vec<T> {
    let (ptr, len, cap) = v.into_raw_parts();
    let stored = if size_of::<T>() == 0 { 0 } else { cap };
    assert!(stored <= isize::MAX as usize);
    let public = if size_of::<T>() == 0 {
        usize::MAX
    } else {
        stored
    };
    // Same pointer, allocation layout, element type, initialized prefix and allocator.
    unsafe { Vec::from_raw_parts(ptr, len, public) }
}
fn main() {
    assert!(round(Vec::<u32>::new()).is_empty());
    let units = round(vec![(); 3]);
    assert_eq!((units.len(), units.capacity()), (3, usize::MAX));
    let mut v = Vec::with_capacity(8);
    v.push(Item(40));
    let old = (v.as_ptr(), v.capacity());
    let mut v = round(v);
    assert_eq!(old, (v.as_ptr(), v.capacity()));
    v.push(Item(2));
    assert_eq!(v[0].0 + v[1].0, 42);
    drop(round(v));
    let p = Box::into_raw(Box::new(Item(7)));
    // Consume exactly the pointer returned by Box::into_raw.
    let b = unsafe { Box::from_raw(p) };
    assert_eq!(p.cast_const(), &*b as *const _);
    assert_eq!(b.0, 7);
    drop(b);
    assert_eq!(DROPS.load(Relaxed), 3);
    println!(
        "Rust raw parts OK, three drops. Vec and Option<Vec> sizes {} {}",
        size_of::<Vec<u32>>(),
        size_of::<Option<Vec<u32>>>()
    );
}

use std::{alloc::{alloc, Layout}, ffi::c_void, mem::*, time::Instant};
unsafe extern "C" { fn aligned_alloc(a: usize, n: usize) -> *mut c_void; fn free(p: *mut c_void); }
#[repr(align(64))] #[derive(Clone, Copy, PartialEq, Debug)] struct A64(u8);
#[repr(align(4096))] #[derive(Clone, Copy, PartialEq, Debug)] struct A4096(u8);
fn up(n: usize, a: usize) -> usize { (n + a - 1) & !(a - 1) }
unsafe fn both<T: Copy + PartialEq + std::fmt::Debug>(x: T) { unsafe {
    for n in [1usize, 3, 1000] {
        // as Proverb allocates
        let a = align_of::<T>().max(8);
        let p = aligned_alloc(a, up(n * size_of::<T>(), a)) as *mut T;
        for i in 0..n { p.add(i).write(x) }
        let mut v = Vec::from_raw_parts(p, n, n);
        v.extend(vec![x; 5000]); v.shrink_to_fit(); assert!(v.iter().all(|y| *y == x)); drop(v);
        // what Rust allocated, freed as Proverb does
        let p = alloc(Layout::array::<T>(n).unwrap()); assert_eq!(p as usize % align_of::<T>(), 0); free(p.cast());
    }
} }
fn main() { unsafe { both(1u8); both(2u16); both(3u32); both(4u64); both(5u128); both(A64(6)); both(A4096(7)); }
    println!("option u32 {} {:?}", size_of::<Option<u32>>(), unsafe { transmute::<_, [u32; 2]>(Some(5u32)) });
    println!("vec {} box {} option box {}", size_of::<Vec<u32>>(), size_of::<Box<u32>>(), size_of::<Option<Box<u32>>>());
    let mut v = vec![10u32]; v.reserve(4); let w: [usize; 3] = unsafe { transmute(v) }; println!("vec words: {:?}", w.map(|x| if x < 100 { x } else { 999 }));
    let v = vec![1u32; 25_000_000]; let t = Instant::now(); let c = std::hint::black_box(v.clone()); println!("copy 100 MB: {:?}", t.elapsed()); drop(c);
    let t = Instant::now(); let m = ManuallyDrop::new(v); let w = unsafe { Box::new(Vec::from_raw_parts(m.as_ptr() as *mut u32, m.len(), m.capacity())) }; let w = std::hint::black_box(w); println!("hand over: {:?}", t.elapsed()); drop(w);
}

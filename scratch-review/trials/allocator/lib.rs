use std::{ffi::c_void, ptr::NonNull};
unsafe extern "C" { fn malloc(n: usize) -> *mut c_void; fn free(p: *mut c_void); }
pub struct MallocBox<T>(NonNull<T>);
impl<T> MallocBox<T> {
    pub fn new(v: T) -> Option<Self> {
        assert!(align_of::<T>() <= 16 && size_of::<T>() > 0);
        // SAFETY: the size is not zero and malloc aligns to 16 here.
        let p = NonNull::new(unsafe { malloc(size_of::<T>()) }.cast::<T>())?;
        // SAFETY: fresh, aligned, large enough.
        unsafe { p.write(v) };
        Some(MallocBox(p))
    }
    pub fn get(&self) -> &T { unsafe { self.0.as_ref() } }
}
impl<T> Drop for MallocBox<T> {
    fn drop(&mut self) { unsafe { self.0.drop_in_place(); free(self.0.as_ptr().cast()) } }
}
pub fn buffer(n: u8) -> Vec<u8> { (0..n).collect() }

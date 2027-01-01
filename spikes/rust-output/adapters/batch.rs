mod ffi {
    use core::ffi::c_void;
    unsafe extern "C" {
        pub(super) fn batch_handler_put(
            h: *mut c_void,
            key: *const u8,
            nk: usize,
            val: *const u8,
            nv: usize,
        );
        pub(super) fn batch_handler_delete(h: *mut c_void, key: *const u8, n: usize);
        pub(super) fn test_handler() -> *mut c_void;
    }
}
pub(crate) struct BatchHandler(*mut core::ffi::c_void);
impl BatchHandler {
    pub(crate) fn fixture() -> Self {
        // SAFETY: the driver hands out this live test object once.
        Self(unsafe { ffi::test_handler() })
    }
}
fn batch_handler_put(h: &mut BatchHandler, key: &[u8], value: &[u8]) {
    // SAFETY: write_batch_c.h changes only the exclusive handler, retaining neither slice.
    unsafe { ffi::batch_handler_put(h.0, key.as_ptr(), key.len(), value.as_ptr(), value.len()) }
}
fn batch_handler_delete(h: &mut BatchHandler, key: &[u8]) {
    // SAFETY: same exclusive handler, key is valid for the duration of Delete.
    unsafe { ffi::batch_handler_delete(h.0, key.as_ptr(), key.len()) }
}

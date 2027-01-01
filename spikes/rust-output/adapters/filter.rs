mod ffi {
    use core::ffi::c_void;
    unsafe extern "C" {
        pub(super) fn filter_policy_create(
            p: *const c_void,
            k: *const u8,
            nk: usize,
            s: *const usize,
            ns: usize,
            out: *mut c_void,
        );
        pub(super) fn cxx_string_new() -> *mut c_void;
        pub(super) fn cxx_string_free(s: *mut c_void);
        pub(super) fn cxx_string_size(s: *const c_void) -> usize;
        pub(super) fn cxx_string_append(s: *mut c_void, p: *const u8, n: usize);
        pub(super) fn test_policy() -> *const c_void;
    }
}
pub(crate) struct FilterPolicy(*const core::ffi::c_void);
pub(crate) struct CxxString(core::ptr::NonNull<core::ffi::c_void>);
impl FilterPolicy {
    pub(crate) fn fixture() -> Self {
        // SAFETY: the test policy lives for the process and is shared read-only.
        Self(unsafe { ffi::test_policy() })
    }
}
fn filter_policy_create(p: &FilterPolicy, keys: &[u8], starts: &[usize], out: &mut CxxString) {
    assert!(starts.windows(2).all(|pair| pair[0] <= pair[1]));
    assert_eq!(starts.last(), Some(&keys.len()));
    // SAFETY: filter_policy_c.h reads ordered key ranges during the call only,
    // appending to a separate live string held exclusively.
    unsafe {
        ffi::filter_policy_create(
            p.0,
            keys.as_ptr(),
            keys.len(),
            starts.as_ptr(),
            starts.len(),
            out.0.as_ptr(),
        )
    }
}
fn cxx_string_new() -> CxxString {
    // SAFETY: the trusted constructor hands over a fresh string or aborts.
    CxxString(core::ptr::NonNull::new(unsafe { ffi::cxx_string_new() }).unwrap())
}
fn cxx_string_free(s: CxxString) {
    // SAFETY: consumes the sole handle returned by cxx_string_new.
    unsafe { ffi::cxx_string_free(s.0.as_ptr()) }
}
pub(crate) fn cxx_string_size(s: &CxxString) -> usize {
    // SAFETY: filter_policy_c.h only reads the lent live string.
    unsafe { ffi::cxx_string_size(s.0.as_ptr()) }
}
fn cxx_string_append(s: &mut CxxString, bytes: &[u8]) {
    // SAFETY: exclusive string, distinct valid input, copied before return.
    unsafe { ffi::cxx_string_append(s.0.as_ptr(), bytes.as_ptr(), bytes.len()) }
}

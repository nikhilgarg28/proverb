mod ffi {
    use core::ffi::c_void;
    unsafe extern "C" {
        pub(super) fn log_sink_append(to: *mut c_void, p: *const u8, n: usize) -> bool;
        pub(super) fn log_sink_flush(to: *mut c_void) -> bool;
        pub(super) fn log_checksum(kind: u8, p: *const u8, n: usize) -> u32;
        pub(super) fn test_sink() -> *mut c_void;
    }
}
pub(crate) struct LogSink(*mut core::ffi::c_void);
impl LogSink {
    pub(crate) fn fixture() -> Self {
        // SAFETY: the test driver calls this once and holds the only handle.
        Self(unsafe { ffi::test_sink() })
    }
}
fn log_sink_append(to: &mut LogSink, bytes: &[u8]) -> bool {
    // SAFETY: exclusive live sink, bytes valid until return, no retention by log_writer_c.h.
    unsafe { ffi::log_sink_append(to.0, bytes.as_ptr(), bytes.len()) }
}
fn log_sink_flush(to: &mut LogSink) -> bool {
    // SAFETY: log_writer_c.h takes the live sink exclusively for this call.
    unsafe { ffi::log_sink_flush(to.0) }
}
fn log_checksum(kind: u8, bytes: &[u8]) -> u32 {
    // SAFETY: log_writer_c.h reads this many bytes during the call only.
    unsafe { ffi::log_checksum(kind, bytes.as_ptr(), bytes.len()) }
}

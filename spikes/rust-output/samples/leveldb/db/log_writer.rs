//! `db/log_writer.cc`: records of any length, cut to fit the blocks of a log.

mod ffi {
    use core::ffi::c_void;
    unsafe extern "C" {
        pub(super) fn log_sink_append(to: *mut c_void, p: *const u8, n: usize) -> bool;
        pub(super) fn log_sink_flush(to: *mut c_void) -> bool;
        pub(super) fn log_checksum(kind: u8, p: *const u8, n: usize) -> u32;
        pub(super) fn test_sink() -> *mut c_void;
    }
}
/// Where the log goes: a file, and the `Status` of the last write to it.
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
const BLOCK: usize = 32768;
/// A checksum in 4 bytes, a length in 2 and a type in 1.
const HEADER: usize = 7;
/// Writes one piece of a record, which has to fit in the block.
///
/// Needs:
/// - `bytes.len() <= 0xffff`
fn emit(to: &mut LogSink, kind: u8, bytes: &[u8]) -> bool {
    let crc = log_checksum(kind, bytes);
    let header = [
        crc as u8,
        (crc >> 8) as u8,
        (crc >> 16) as u8,
        (crc >> 24) as u8,
        bytes.len() as u8,
        (bytes.len() >> 8) as u8,
        kind,
    ];
    log_sink_append(to, &header[..]) && log_sink_append(to, bytes) && log_sink_flush(to)
}

/// Gives, for the result `r`:
/// - `r <= a`
/// - `r <= b`
fn least(a: usize, b: usize) -> usize {
    if a < b { a } else { b }
}

/// Where the next header goes: here, or in the next block if this one is too
/// short for it, which is then filled with zeros.
///
/// Needs:
/// - `at <= BLOCK`
///
/// Gives, for the result `r`:
/// - `r + HEADER <= BLOCK`
fn header_at(to: &mut LogSink, at: usize) -> usize {
    let left_over = BLOCK - at;
    if left_over >= HEADER {
        return at;
    }
    let zeros = [0u8; 6];
    if left_over > 0 {
        let _ = log_sink_append(to, &zeros[..left_over]);
    }
    0
}

/// Adds `record` to the log, `at` bytes into a block, and returns where in a
/// block the log then ends. An empty record is written too. It stops at the
/// first write that fails.
pub(crate) fn log_add_record(to: &mut LogSink, at: usize, record: &[u8]) -> usize {
    let mut at = at % BLOCK;
    let mut from = 0usize;
    let mut begin = true;
    loop {
        at = header_at(to, at);
        let room = BLOCK - at - HEADER;
        let left = record.len() - from;
        let n = least(left, room);
        let end = n == left;
        let kind = if begin && end {
            1u8
        } else if begin {
            2u8
        } else if end {
            4u8
        } else {
            3u8
        };
        let ok = emit(to, kind, &record[from..from + n]);
        at = at + HEADER + n;
        from = from + n;
        begin = false;
        if !ok || end {
            return at;
        }
    }
}

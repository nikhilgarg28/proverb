//! `db/write_batch.cc`: the changes in a batch, one after the other. A batch
//! may come from a log file, so nothing in it can be trusted.

use crate::util::coding::coding_get_prefixed;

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
/// A `leveldb::WriteBatch::Handler`, whose methods are virtual.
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
/// How reading a batch ended: 0 for the end of it, else what was wrong.
const DONE: u8 = 0;
const BAD_PUT: u8 = 1;
const BAD_DELETE: u8 = 2;
const BAD_TAG: u8 = 3;
/// `found` counts the changes, the bad one included.
#[derive(Clone, Copy)]
pub struct BatchEnd {
    pub how: u8,
    pub found: u32,
}

/// Gives each change of `all`, a batch without its header, to `h`.
pub(crate) fn write_batch_iterate(all: &[u8], h: &mut BatchHandler) -> BatchEnd {
    let mut at = 0usize;
    let mut found = 0u32;
    while at < all.len() {
        found = found.wrapping_add(1);
        let tag = all[at];
        let rest = &all[at + 1..];
        let key = coding_get_prefixed(rest);
        if tag > 1 {
            return BatchEnd {
                how: BAD_TAG,
                found,
            };
        }
        if !key.ok {
            return BatchEnd {
                how: if tag == 1 { BAD_PUT } else { BAD_DELETE },
                found,
            };
        }
        let key_end = key.start + key.len as usize;
        if tag == 0 {
            batch_handler_delete(h, &rest[key.start..key_end]);
            at = at + 1 + key_end;
        } else {
            let after = &rest[key_end..];
            let value = coding_get_prefixed(after);
            if !value.ok {
                return BatchEnd {
                    how: BAD_PUT,
                    found,
                };
            }
            let value_end = value.start + value.len as usize;
            batch_handler_put(h, &rest[key.start..key_end], &after[value.start..value_end]);
            at = at + 1 + key_end + value_end;
        }
    }
    BatchEnd { how: DONE, found }
}

//! Stored compiler artifacts.
//!
//! [`container`] is a file of typed sections behind a header that names
//! what the file was built from (a content key and a pointer width). The
//! header is read alone, so a stale file is recognised without reading the
//! rest. [`terms`] is a hash-consed store of terms whose stored form is read
//! in place: a loaded store decodes a node from the file's bytes when it is
//! looked at, and copies nothing on load.
//!
//! Every number in a stored file is little-endian. Every reader returns
//! `None` (or an error) on damaged input; none panics.

pub mod bytes;
pub mod container;
pub mod fx;
pub mod terms;
pub mod trace;

pub use bytes::Bytes;

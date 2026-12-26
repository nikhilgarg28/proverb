//! Stored compiler artifacts.
//!
//! [`container`] is a file of typed sections behind a header that names
//! what the file was built from (a content key and a pointer width). The
//! header is read alone, so a stale file is recognised without reading the
//! rest. [`terms`] is a hash-consed store of terms, whose stored form is the
//! words of its nodes as they lie in memory: a load copies them, checks
//! them and indexes them.
//!
//! Every number in a stored file is little-endian. Every reader returns
//! `None` (or an error) on damaged input; none panics.

pub mod bytes;
pub mod container;
pub mod fx;
pub mod terms;

pub use bytes::Bytes;

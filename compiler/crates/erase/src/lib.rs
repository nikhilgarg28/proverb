//! Checked core → typed runtime IR. Nothing here knows about C.

pub mod chapter13;
pub mod ir;

pub use ir::*;
use serde::Serialize;
use std::fmt;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum ErrorKind {
    Rejected,
    Unsupported,
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Error {
    pub kind: ErrorKind,
    pub function: Option<String>,
    pub message: String,
    /// The statement of `function`'s chapter 13 body the error is at, as
    /// `CoreError.path` locates one: `[n]` is the `n`th statement of the
    /// body's chain, `[n, i, ..]` the rest of the path in the `i`th chain
    /// statement `n` holds. Empty when the error is not at a statement.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub path: Vec<u32>,
}

impl Error {
    /// The error as one raised in the `i`th nested chain of the statement
    /// at the front of its path.
    pub(crate) fn child(mut self, i: u32) -> Self {
        self.path.splice(0..0, [0, i]);
        self
    }

    /// An error raised by a statement itself.
    pub(crate) fn here(mut self) -> Self {
        if self.path.is_empty() {
            self.path.push(0);
        }
        self
    }
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(name) = &self.function {
            write!(f, "{name}: ")?;
        }
        f.write_str(&self.message)
    }
}
impl std::error::Error for Error {}
type Result<T> = std::result::Result<T, Error>;

/// Deterministic parallel mapping shared by erasure and code generation.
/// Each item owns its result. Locks are held only to publish completed work.
pub fn map_items<T: Send>(count: usize, threads: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let next = AtomicUsize::new(0);
    let out: Vec<_> = (0..count).map(|_| Mutex::new(None)).collect();
    let worker = || loop {
        let i = next.fetch_add(1, Ordering::Relaxed);
        if i >= count {
            break;
        }
        let value = f(i);
        *out[i].lock().unwrap() = Some(value);
    };
    let n = if threads == 0 {
        std::thread::available_parallelism().map_or(1, usize::from)
    } else {
        threads
    };
    std::thread::scope(|s| {
        for _ in 1..n.min(count) {
            s.spawn(worker);
        }
        worker();
    });
    out.into_iter()
        .map(|x| x.into_inner().unwrap().unwrap())
        .collect()
}

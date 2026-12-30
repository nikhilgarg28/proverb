//! Checked core → typed runtime IR. Nothing here knows about C.

pub mod chapter13;
pub mod ir;
mod matching;

pub use ir::*;
pub use proverb_work::map_items;
use serde::Serialize;
use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub enum ErrorKind {
    Rejected,
    Unsupported,
    /// A rule of the language says that the program is not built.
    Refused,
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
    /// The code and the help that a user is given with the message of a
    /// program which a rule refuses to build, or nothing where the compiler
    /// is at its limits.
    pub fn refusal(&self) -> Option<(u16, &'static str)> {
        (self.kind == ErrorKind::Refused).then_some((
            901,
            "Give `align(..)` a power of two of at most 2^28; see `proverb explain P0296`.",
        ))
    }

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

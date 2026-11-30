//! The core checker written to be read beside the Lean model.
//!
//! Each function here mirrors the one of the same name in
//! `lean/Proverb/Check.lean` and `lean/Proverb/Syntax.lean`: state is passed
//! and returned by value and terms are trees. It is slow by construction.
//! The checker the compiler uses is `crate::check`; this one exists so that
//! the two can be compared without Lean, and so that the cost of the
//! straightforward design stays on record in `perf/log.jsonl`.

pub mod check;
pub mod logic;

pub use check::{check_fn, check_program};

//! The core checker written to be read beside the Lean model.
//!
//! Each function here mirrors the one of the same name in
//! `lean/Proverb/Check.lean` and `lean/Proverb/Syntax.lean`: state is passed
//! and returned by value and terms are trees. It is slow by construction.
//! `crate::check` dispatches the revised fragment here until its interned
//! lowering is ported. The original fragment still has two Rust checkers;
//! the revised fragment is independently compared against Lean, not against
//! a second optimized Rust implementation. Its state and terms are erased
//! before code generation; this choice affects compile time only.

pub mod check;
pub mod logic;

pub use check::{check_fn, check_program};

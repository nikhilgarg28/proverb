//! The core calculus of Proverb: chapter 13 Core and its checker
//! (`chapter13`), the proof kernel it checks proofs with (`proof_kernel`),
//! the runtime model of values (`runtime_model`) and the declarations it
//! reads (`syntax`). Names are numbers (`intern`). The checker is compared
//! with the Lean model in `lean/Proverb/CoreSpec`.

pub mod chapter13;
pub mod generics;
pub mod intern;
pub mod layered;
pub mod proof_kernel;
pub mod runtime_model;
pub mod syntax;

pub use syntax::*;

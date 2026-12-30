//! The core calculus of Proverb: chapter 13 Core and its checker
//! (`chapter13`), the proof kernel it checks proofs with (`proof_kernel`),
//! and the runtime model of values (`runtime_model`). Names are numbers (`intern`). The checker is compared
//! with the Lean model in `lean/Proverb/CoreSpec`.

pub mod chapter13;
pub mod generics;
pub use proverb_intern as intern;
pub use proverb_layered as layered;
pub mod proof_kernel;
pub mod runtime_model;
pub mod shared;

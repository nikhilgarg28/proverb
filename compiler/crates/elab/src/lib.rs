//! Elaboration: a checked surface program to the core of chapter 13.
//!
//! [`from_source`] takes a resolved, type-checked package to its typed
//! trees and [`from_typed`] elaborates them to one chapter 13 program,
//! filling the proofs the source leaves to the compiler. What cannot be
//! elaborated yet stops elaboration with a reason ([`from_source::Stop`]);
//! [`diagnostics`] renders that, and a rejection by the core checker, for
//! the source.

pub mod codes;
pub mod diagnostics;
pub mod entry;
pub mod from_source;
pub mod from_typed;
pub mod macro_code;

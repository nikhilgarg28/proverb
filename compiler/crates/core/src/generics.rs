//! Generic declaration checking and compilation support. Runtime layouts never
//! replace ordinary declaration/type identity during checking.

pub mod calls;
pub mod environment;
pub mod matching;
pub mod size_change;
pub mod substitute;

pub mod declarations;
pub mod termination;

pub(crate) mod prepare;

pub mod chapter13;
mod flow;
pub mod instantiation;

pub mod runtime;
pub mod specialize;

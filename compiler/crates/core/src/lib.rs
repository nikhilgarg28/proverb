//! The core calculus of Proverb: its serialized form and its checker.
//!
//! Nothing here depends on the front end. A core program is read from a
//! file (`syntax`), its declarations are prepared once (`decls`), and each
//! function body is lowered (`ir`) and checked (`check`) on whichever thread
//! takes it. The original fragment uses names as numbers (`intern`) and
//! terms and types stored once (`store`). Revised forms dispatch to the
//! readable `reference` checker on the same function workers until the
//! interned lowering is ported. Both paths are compared with Lean in `lean/`.

pub mod check;
pub mod decls;
mod dispatch;
pub mod foreign;
pub mod intern;
pub mod ir;
pub mod reference;
pub mod search;
pub mod store;
pub mod syntax;

pub use check::{check_program, check_program_on};
pub use syntax::*;

use serde::{Deserialize, Serialize};

/// What the Lean model said about a program when it was exported.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LeanResult {
    /// `accept` or `reject`
    pub verdict: String,
    /// the model's message, if it rejected
    pub error: Option<String>,
    /// what the model's interpreter did with `main`
    pub outcome: String,
}

/// A litmus program in the core, as exported from the Lean model.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Fixture {
    pub name: String,
    /// the rule the program tests
    pub rule: String,
    /// `accept` or `reject`
    pub expect: String,
    /// what running `main` must give, when stated
    pub run: Option<String>,
    pub lean: LeanResult,
    pub program: Program,
}

impl Fixture {
    pub fn from_json(text: &str) -> Result<Fixture, String> {
        serde_json::from_str(text).map_err(|e| e.to_string())
    }
}

/// One random program with the model's verdict.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FuzzCase {
    pub seed: u64,
    pub verdict: String,
    pub error: Option<String>,
    /// Added for native execution comparisons; older exports omit it.
    #[serde(default)]
    pub outcome: Option<String>,
    pub program: Program,
}

impl FuzzCase {
    pub fn from_json(text: &str) -> Result<FuzzCase, String> {
        serde_json::from_str(text).map_err(|e| e.to_string())
    }
}

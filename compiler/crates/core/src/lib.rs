//! The core calculus of Proverb: its serialized form and its checker.
//!
//! Nothing here depends on the front end. A core program is read from a
//! file (`syntax`), its declarations are prepared once (`decls`), and each
//! function body is lowered (`ir`) and checked (`check`) on whichever thread
//! takes it. Names are numbers (`intern`) and terms and types are stored
//! once (`store`). The checker is compared with the Lean model in `lean/`.

pub mod chapter13;
pub mod check;
pub mod check_memo;
pub mod decls;
mod deed_steps;
pub mod foreign;
pub mod generics;
pub mod intern;
pub mod intrinsics;
pub mod ir;
pub mod layered;
pub mod linear;
pub mod logical_witness;
mod permission_steps;
pub mod proof_kernel;
pub mod runtime_model;
pub mod search;
pub mod source_fact_scope;
pub mod store;
pub mod syntax;
pub mod typed_postcondition;

pub use check::{check_program, check_program_on};
pub use deed_steps::{
    DeedCallInputs, DeedCallResults, DeedCheckError, RecordCallResult, deed_call_argument_type,
    deed_call_needs, deed_call_results,
};
pub use syntax::*;

/// Check the typed charter fragment before publishing a source elaboration.
/// The ordinary Core entry point independently runs the same checks on input.
pub fn check_source_deed_steps(
    environment: &mut proof_kernel::CheckedLogicEnv,
    program: &Program,
    runtime_callers: bool,
) -> Result<(), DeedCheckError> {
    deed_steps::check_selected(environment, program, !runtime_callers)?;
    permission_steps::check(program).map_err(|message| DeedCheckError {
        declaration: None,
        message,
    })
}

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

/// One random question for the proof search with the model's answers.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SearchCase {
    pub seed: u64,
    pub facts: Vec<Term>,
    pub goal: Term,
    /// whether the model's search proves the goal from the facts
    pub proved: bool,
    /// whether its procedure `linear` does, taken alone
    pub linear: bool,
}

impl SearchCase {
    pub fn from_json(text: &str) -> Result<SearchCase, String> {
        serde_json::from_str(text).map_err(|e| e.to_string())
    }
}

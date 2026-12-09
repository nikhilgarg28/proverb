//! A checked source package taken to one chapter 13 program: the typed trees
//! of the package and of the standard library, then elaboration of the whole
//! program. The driver's chapter 13 path and `cargo xtask pipeline` both
//! start here.

use proverb_core::chapter13 as c;
use proverb_resolve::Resolved;
use proverb_types::typed_out;

use crate::from_typed::{Env, FnOrigins, elaborate, elaborate_program_with_origins};

/// Where a program stops before it is one chapter 13 program, and why.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Stop {
    /// `"typed trees"` or `"elaboration"`.
    pub stage: &'static str,
    pub why: String,
}

/// The chapter 13 program of a resolved, type-checked package (checked with
/// local types), for a target whose pointers are `pointer_width` bits, with
/// where each function's statements come from in the source.
///
/// Every declaration of the package must have a typed tree and elaborate.
/// From the standard library it keeps the declarations that have a tree and
/// elaborate on their own today, which is what operators and trait members
/// name; a call to a standard declaration left out stops elaboration of its
/// caller. This filter goes once the standard library is covered.
pub fn chapter13_program(
    resolved: &Resolved,
    checked: &proverb_types::Checked,
    pointer_width: u32,
) -> Result<(c::Program, Vec<FnOrigins>), Stop> {
    let mut decls = vec![];
    for (_, tree) in typed_out::emit_all(resolved, checked) {
        match tree {
            Ok(d) => decls.push(d),
            Err(why) => {
                return Err(Stop {
                    stage: "typed trees",
                    why: why.what,
                });
            }
        }
    }
    let package = decls.len();
    decls.extend(
        typed_out::emit_std(resolved, checked)
            .into_iter()
            .filter_map(|t| t.1.ok()),
    );
    let env = Env::of(pointer_width, &decls);
    let mut kept = decls[..package].to_vec();
    kept.extend(
        decls[package..]
            .iter()
            .filter(|d| elaborate(&env, d).is_ok())
            .cloned(),
    );
    let env = Env::of(pointer_width, &kept);
    elaborate_program_with_origins(&env, &kept).map_err(|e| Stop {
        stage: "elaboration",
        why: e.to_string(),
    })
}

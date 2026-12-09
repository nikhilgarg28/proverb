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
/// The standard library is checked as a package of its own: each of its
/// declarations has a tree and elaborates, or is listed by
/// [`std_coverage`](crate::std_coverage) and left out. A listed
/// declaration's callers stop when they name it.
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
    let std = std_declarations(resolved, checked, pointer_width);
    for (path, outcome) in std {
        match (outcome, crate::std_coverage::listed(&path)) {
            (Ok(d), None) => decls.push(d),
            (Err(_), Some(_)) => {}
            // a listed declaration that elaborates is taken: the list is
            // shrunk by its test, and a program never depends on it
            (Ok(d), Some(_)) => decls.push(d),
            (Err((stage, why)), None) => {
                return Err(Stop {
                    stage,
                    why: format!("the standard library's `{path}`: {why}"),
                });
            }
        }
    }
    let env = Env::of(pointer_width, &decls);
    elaborate_program_with_origins(&env, &decls).map_err(|e| Stop {
        stage: "elaboration",
        why: e.to_string(),
    })
}

/// Each declaration of the standard library by its kind and canonical
/// path (see [`typed_out::emit_std_named`]), with
/// its typed tree when it has one and elaborates in the environment of the
/// others that do, or the stage it stops at and why.
#[allow(clippy::type_complexity)]
pub fn std_declarations(
    resolved: &Resolved,
    checked: &proverb_types::Checked,
    pointer_width: u32,
) -> Vec<(
    String,
    Result<proverb_typed::TypedDecl, (&'static str, String)>,
)> {
    let named = typed_out::emit_std_named(resolved, checked);
    let trees: Vec<_> = named
        .iter()
        .filter_map(|(_, _, t)| t.as_ref().ok())
        .cloned()
        .collect();
    let env = Env::of(pointer_width, &trees);
    named
        .into_iter()
        .map(|(_, path, tree)| {
            let outcome = match tree {
                Err(why) => Err(("typed trees", why.what)),
                Ok(d) => match elaborate(&env, &d) {
                    Ok(_) => Ok(d),
                    Err(e) => Err(("elaboration", e.to_string())),
                },
            };
            (path, outcome)
        })
        .collect()
}

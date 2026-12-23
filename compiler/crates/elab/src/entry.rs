//! The program's host entry (`fn.entry.roots`, RFC 0080 D7).
//!
//! The roots are `std::perm`'s sealed structs, and `std`'s trusted `start`
//! grants them once, to the entry. When `main` takes roots, the host calls
//! a function of its own instead, `$entry`: it calls `start`, passes `main`
//! each root it takes, by value (`fn.entry.roots`), and returns
//! what `main` returns. A user cannot write the name, so it never clashes
//! with a declaration, and `main` keeps its own name for diagnostics.

use proverb_core::chapter13 as c;

/// The name of the host entry, when a program has one.
pub const HOST_ENTRY: &str = "$entry";

/// What the name of a test's host entry adds to the name of the function it
/// calls. A test that takes roots has an entry of its own.
pub const TEST_ENTRY: &str = "$host";

/// A function that no source declares.
pub type Entry = (String, c::FnSig, c::Stmt);

/// Add entries after a program's own functions.
pub fn add(program: &mut c::Program, entries: Vec<Entry>) {
    for (name, sig, body) in entries {
        program.fns.push((name.clone(), sig));
        program.bodies.push((name, body));
    }
}

/// How an entry's `needs` breaks `fn.entry.roots`: it may hold roots, by
/// value, each at most once.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Roots {
    /// A root is borrowed.
    ByValue,
    /// A root is listed twice.
    Once,
}

impl Roots {
    /// The message for `entry`, such as "test `check`".
    pub fn message(self, entry: &str) -> String {
        match self {
            Roots::ByValue => format!("{entry} takes its roots by value"),
            Roots::Once => format!("{entry} may list each root once"),
        }
    }
}

/// The host entry for `main`, given the Core names of `main` and of `std`'s
/// `start`: `None` when `main` takes nothing, or takes a parameter that is
/// not a root, which entry selection then reports on `main` itself.
pub fn host_entry(
    program: &c::Program,
    main: &str,
    start: &str,
) -> Result<Option<(c::FnSig, c::Stmt)>, Roots> {
    let signature = |name: &str| Some(&program.fns.iter().find(|(n, _)| n == name)?.1);
    match (signature(main), signature(start)) {
        (Some(sig), Some(grant)) => host_entry_of((main, sig), (start, grant), false),
        _ => Ok(None),
    }
}

/// [`host_entry`] for a function that returns any Copy value, as a test's
/// report bridge does; the checker rejects a result that is not Copy.
pub fn host_entry_returning(
    f: (&str, &c::FnSig),
    start: (&str, &c::FnSig),
) -> Result<Option<(c::FnSig, c::Stmt)>, Roots> {
    host_entry_of(f, start, true)
}

fn host_entry_of(
    (main, main_sig): (&str, &c::FnSig),
    (start, grant): (&str, &c::FnSig),
    any_result: bool,
) -> Result<Option<(c::FnSig, c::Stmt)>, Roots> {
    let c::FnResult::Owned {
        ty: c::Ty::Tuple { elems: roots, .. },
    } = &grant.ret
    else {
        return Ok(None);
    };
    let mut taken = vec![false; roots.len()];
    for (_, (mode, ty)) in &main_sig.params {
        let Some(i) = roots.iter().position(|root| root == ty) else {
            // not a root: entry selection reports it
            return Ok(None);
        };
        if *mode != c::Mode::Val {
            return Err(Roots::ByValue);
        }
        if std::mem::replace(&mut taken[i], true) {
            return Err(Roots::Once);
        }
    }
    Ok(granting(main_sig, roots, main, start, any_result))
}

/// The host entry once `main`'s parameters are known to be roots, each
/// taken once by value.
fn granting(
    main_sig: &c::FnSig,
    roots: &[c::Ty],
    main: &str,
    start: &str,
    any_result: bool,
) -> Option<(c::FnSig, c::Stmt)> {
    if main_sig.params.is_empty() {
        return None;
    }
    let granted = c::Place::Loc { x: "roots".into() };
    let args = main_sig
        .params
        .iter()
        .filter_map(|(_, (_, ty))| roots.iter().position(|root| root == ty))
        .map(|i| c::Arg::Val {
            o: c::Operand::Move {
                p: c::Place::Field {
                    p: Box::new(granted.clone()),
                    f: i.to_string(),
                },
            },
        })
        .collect::<Vec<_>>();
    // an executable's `main` returns the unit or a `u32`, both Copy;
    // entry selection reports any other result on `main` itself
    let c::FnResult::Owned { ty: out } = &main_sig.ret else {
        return None;
    };
    let unit_or_int = match out {
        c::Ty::Int { .. } => true,
        c::Ty::Tuple { elems, .. } => elems.is_empty(),
        _ => false,
    };
    if !any_result && !unit_or_int {
        return None;
    }
    let call = |g: &str, args| c::RVal::Call {
        f: c::Target {
            callee: c::Callee::Fn { g: g.into() },
            types: vec![],
            indices: vec![],
        },
        args,
        largs: vec![],
        binds: vec![],
        apart: vec![],
    };
    let result = c::Place::Loc { x: "out".into() };
    let body = c::Stmt::Var {
        x: "roots".into(),
        ty: c::Ty::tuple(roots.to_vec()),
        rest: Box::new(c::Stmt::Assign {
            p: granted.clone(),
            r: call(start, vec![]),
            // each root moved to `main` is a part of the granted tuple:
            // open it first (`core.check.unpack`)
            rest: Box::new(c::Stmt::Unpack {
                p: granted.clone(),
                rest: Box::new(c::Stmt::Var {
                    x: "out".into(),
                    ty: out.clone(),
                    rest: Box::new(c::Stmt::Assign {
                        p: result.clone(),
                        r: call(main, args),
                        rest: Box::new(c::Stmt::Ret {
                            o: c::Operand::Copy { p: result },
                            gives: vec![],
                        }),
                    }),
                }),
            }),
        }),
    };
    let entry = c::FnSig {
        type_params: vec![],
        generic: vec![],
        params: vec![],
        needs: vec![],
        ret: main_sig.ret.clone(),
        result: main_sig.result.clone(),
        gives: vec![],
        results: 0,
        scope_enter: None,
        scope_exit: false,
        c_abi: false,
        drop_def: false,
        erased: false,
        intrinsic: None,
        closed: vec![],
        module: None,
    };
    Some((entry, body))
}

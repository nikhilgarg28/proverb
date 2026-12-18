//! The program's host entry (`fn.entry.roots`, RFC 0080 D7).
//!
//! The roots are `std::perm`'s sealed structs, and `std`'s trusted `start`
//! grants them once, to the entry. When `main` takes roots, the host calls
//! a function of its own instead, `$entry`: it calls `start`, passes `main`
//! each root it takes, by value or borrowed as `main` says, and returns
//! what `main` returns. A user cannot write the name, so it never clashes
//! with a declaration, and `main` keeps its own name for diagnostics.

use proverb_core::chapter13 as c;

/// The name of the host entry, when a program has one.
pub const HOST_ENTRY: &str = "$entry";

/// The host entry for `main`, given the Core names of `main` and of `std`'s
/// `start`: `None` when `main` takes nothing, or takes a parameter that is
/// not a root, which entry selection then reports on `main` itself.
pub fn host_entry(program: &c::Program, main: &str, start: &str) -> Option<(c::FnSig, c::Stmt)> {
    let sig = |name: &str| {
        program
            .fns
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, sig)| sig)
    };
    let main_sig = sig(main)?;
    if main_sig.params.is_empty() {
        return None;
    }
    let c::FnResult::Owned {
        ty: c::Ty::Tuple { elems: roots, .. },
    } = &sig(start)?.ret
    else {
        return None;
    };
    let granted = c::Place::Loc { x: "roots".into() };
    let args = main_sig
        .params
        .iter()
        .map(|(_, (mode, ty))| {
            let i = roots.iter().position(|root| root == ty)?;
            let p = c::Place::Field {
                p: Box::new(granted.clone()),
                f: i.to_string(),
            };
            Some(match mode {
                c::Mode::Val => c::Arg::Val {
                    o: c::Operand::Move { p },
                },
                c::Mode::Shr => c::Arg::Shr { p },
                c::Mode::Mut => c::Arg::Mut { p },
            })
        })
        .collect::<Option<Vec<_>>>()?;
    // an executable's `main` returns the unit or a `u32`, both Copy;
    // entry selection reports any other result on `main` itself
    let c::FnResult::Owned {
        ty: out @ (c::Ty::Int { .. } | c::Ty::Tuple { .. }),
    } = &main_sig.ret
    else {
        return None;
    };
    if matches!(out, c::Ty::Tuple { elems, .. } if !elems.is_empty()) {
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
    // a root moved to `main` is a part of the granted tuple: open it first
    // (`core.check.unpack`)
    let moves = args.iter().any(|a| matches!(a, c::Arg::Val { .. }));
    let opened = |rest: c::Stmt| {
        if moves {
            c::Stmt::Unpack {
                p: granted.clone(),
                rest: Box::new(rest),
            }
        } else {
            rest
        }
    };
    let body = c::Stmt::Var {
        x: "roots".into(),
        ty: c::Ty::tuple(roots.clone()),
        rest: Box::new(c::Stmt::Assign {
            p: granted.clone(),
            r: call(start, vec![]),
            rest: Box::new(opened(c::Stmt::Var {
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
            })),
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

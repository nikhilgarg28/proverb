//! `core.check.erase` (RFC 0023): the signature and body of an erased
//! function, and the absence of a cycle among a program's erased functions.
//! A port of `ErasedSig`, `ErasedBody` and `erasedAcyclic` of
//! `lean/Proverb/CoreSpec`, field for field.

use super::check::{Chk, CoreError, Rule};
use super::kernel::{Kernel, lookup};
use super::{Arg, Callee, FnResult, FnSig, LArg, Mode, Operand, Place, RVal, Stmt};
use proverb_store::terms::Store;

macro_rules! need {
    ($cond:expr, $r:expr, $($msg:tt)*) => {
        if !$cond {
            return Err(CoreError::new($r, format!($($msg)*)));
        }
    };
}

fn place_ok(p: &Place) -> bool {
    match p {
        Place::Loc { .. } => true,
        Place::Stat { .. } => false,
        Place::Field { p, .. } | Place::Payload { p, .. } | Place::AnyPayload { p } => place_ok(p),
        Place::Elem { p, index, .. } => place_ok(p) && operand_ok(index),
        Place::Range { p, lo, hi, .. } => place_ok(p) && operand_ok(lo) && operand_ok(hi),
    }
}

fn operand_ok(o: &Operand) -> bool {
    match o {
        Operand::Copy { p } | Operand::Move { p } => place_ok(p),
        Operand::Const { .. } => true,
        Operand::FnAddr { .. } => false,
    }
}

fn arg_ok(a: &Arg) -> bool {
    match a {
        Arg::Val { o } => operand_ok(o),
        Arg::Shr { p } | Arg::Mut { p } => place_ok(p),
        Arg::Shrs { ps } | Arg::Muts { ps } => ps.iter().all(place_ok),
    }
}

fn larg_ok(a: &LArg) -> bool {
    match a {
        LArg::Place { p, .. } => place_ok(p),
        _ => true,
    }
}

fn no_static(b: bool) -> Chk<()> {
    need!(
        b,
        Rule::FnEraseBody,
        "a static or a function address in an erased body"
    );
    Ok(())
}

/// `ErasedSig`.
pub fn erased_sig(k: &Kernel<'_>, fs: &FnSig) -> Chk<()> {
    for q in &fs.params {
        need!(
            k.erasable(&q.1.1),
            Rule::FnEraseSignature,
            "the parameter {} has a runtime type",
            q.0
        );
    }
    let FnResult::Owned { ty } = &fs.ret else {
        return Err(CoreError::new(
            Rule::FnEraseSignature,
            "an erased function yields no places",
        ));
    };
    need!(
        k.erasable(ty),
        Rule::FnEraseSignature,
        "the result has a runtime type"
    );
    for q in &fs.needs {
        need!(
            !(q.perm && k.root(&q.ty)) || q.mode == Mode::Shr,
            Rule::FnEraseSignature,
            "the root {} is taken by value or by &mut",
            q.name
        );
    }
    for g in &fs.gives {
        need!(
            !k.root(&g.1),
            Rule::FnEraseSignature,
            "the root {} is given",
            g.0
        );
    }
    need!(
        !fs.c_abi && !fs.scope_enter && !fs.scope_exit && !fs.drop_def,
        Rule::FnEraseSignature,
        "an erased function has no C ABI and implements no scope or drop"
    );
    Ok(())
}

/// `ErasedRVal`.
fn erased_rval(k: &Kernel<'_>, st: &mut Store, r: &RVal) -> Chk<()> {
    match r {
        RVal::Use { o } => no_static(operand_ok(o)),
        RVal::Call { f, args, largs, .. } => {
            let Some(fs) = k.sig(st, &f.callee) else {
                return Err(super::check::no_sig(&f.callee));
            };
            need!(
                fs.erased,
                Rule::FnEraseBody,
                "a call of a function that is not erased"
            );
            no_static(args.iter().all(arg_ok) && largs.iter().all(larg_ok))
        }
        RVal::CallPtr { .. } => Err(CoreError::new(
            Rule::FnEraseBody,
            "a call through a pointer",
        )),
        RVal::Struct { fields, .. } => no_static(fields.iter().all(|e| operand_ok(&e.1))),
        RVal::Variant { fields: os, .. }
        | RVal::Tuple { elems: os }
        | RVal::Array { elems: os, .. } => no_static(os.iter().all(operand_ok)),
        RVal::Partible { o, .. } | RVal::SlotArray { o, .. } | RVal::Repeated { o, .. } => {
            no_static(operand_ok(o))
        }
        RVal::PartialEmpty { .. } | RVal::ConstLen { .. } => Ok(()),
        RVal::Len { p } => no_static(place_ok(p)),
        RVal::Replace { p, o } => no_static(place_ok(p) && operand_ok(o)),
        RVal::AnyMk { .. } => Err(CoreError::new(
            Rule::FnEraseBody,
            "a trait value is not built in an erased body yet",
        )),
    }
}

/// `ErasedBody`.
pub fn erased_body(k: &Kernel<'_>, st: &mut Store, s: &Stmt) -> Chk<()> {
    match s {
        Stmt::Var { x, ty, rest } => {
            need!(
                k.erasable(ty),
                Rule::FnEraseBody,
                "the local {x} has a runtime type"
            );
            erased_body(k, st, rest)
        }
        Stmt::Assign { p, r, rest } => {
            no_static(place_ok(p))?;
            erased_rval(k, st, r)?;
            erased_body(k, st, rest)
        }
        Stmt::LetE { rest, .. } | Stmt::EndE { rest, .. } | Stmt::Release { rest, .. } => {
            erased_body(k, st, rest)
        }
        Stmt::Clear { p, rest } => {
            no_static(place_ok(p))?;
            erased_body(k, st, rest)
        }
        Stmt::Take { p, rest, .. }
        | Stmt::Put { p, rest, .. }
        | Stmt::Unpack { p, rest }
        | Stmt::Destruct { p, rest }
        | Stmt::Repack { p, rest, .. }
        | Stmt::Pack { p, rest, .. }
        | Stmt::Select { p, rest, .. }
        | Stmt::Hold { p, rest, .. }
        | Stmt::View { p, rest, .. } => {
            no_static(place_ok(p))?;
            erased_body(k, st, rest)
        }
        Stmt::Case { o, arms, .. } => {
            no_static(operand_ok(o))?;
            arms.iter().try_for_each(|a| erased_body(k, st, &a.1.1))
        }
        Stmt::SelectVal { o, rest, .. } => {
            no_static(operand_ok(o))?;
            erased_body(k, st, rest)
        }
        Stmt::CasePlace { p, arms, .. } => {
            no_static(place_ok(p))?;
            arms.iter().try_for_each(|a| erased_body(k, st, &a.1))
        }
        Stmt::Join { body, rest, .. } => {
            erased_body(k, st, body)?;
            erased_body(k, st, rest)
        }
        Stmt::Jump { args, .. } => no_static(args.iter().all(larg_ok)),
        Stmt::Ret { o, gives } => no_static(operand_ok(o) && gives.iter().all(larg_ok)),
        Stmt::Loop { .. } | Stmt::Continue { .. } | Stmt::Break { .. } => Err(CoreError::new(
            Rule::FnEraseBody,
            "a loop in an erased body",
        )),
        Stmt::Absurd { .. } => Ok(()),
        Stmt::Abort { .. } => Err(CoreError::new(Rule::FnEraseBody, "abort in an erased body")),
        Stmt::RetPlaces { .. } => Err(CoreError::new(
            Rule::FnEraseSignature,
            "an erased function yields no places",
        )),
        Stmt::HoldCall { .. } => Err(CoreError::new(
            Rule::FnEraseBody,
            "an accessor call in an erased body",
        )),
        Stmt::Enter { .. } => Err(CoreError::new(Rule::FnEraseBody, "enter in an erased body")),
        Stmt::OpenAny { .. } | Stmt::AnyHold { .. } => Err(CoreError::new(
            Rule::FnEraseBody,
            "a trait value is not opened or built in an erased body yet",
        )),
    }
}

/// Visit the statements of each chain in source order. Recurse only
/// into nested chains, carrying the path used for source diagnostics.
pub(crate) fn statements<'s>(body: &'s Stmt, mut visit: impl FnMut(&'s Stmt, &[u32])) {
    fn walk<'s>(mut s: &'s Stmt, path: &mut Vec<u32>, visit: &mut impl FnMut(&'s Stmt, &[u32])) {
        path.push(0);
        loop {
            visit(s, path);
            let mut branch = |i: usize, nested| {
                path.push(i as u32);
                walk(nested, path, visit);
                path.pop();
            };
            s = match s {
                Stmt::Var { rest, .. }
                | Stmt::Assign { rest, .. }
                | Stmt::LetE { rest, .. }
                | Stmt::Take { rest, .. }
                | Stmt::Put { rest, .. }
                | Stmt::Unpack { rest, .. }
                | Stmt::Destruct { rest, .. }
                | Stmt::Repack { rest, .. }
                | Stmt::Pack { rest, .. }
                | Stmt::Select { rest, .. }
                | Stmt::SelectVal { rest, .. }
                | Stmt::EndE { rest, .. }
                | Stmt::Clear { rest, .. }
                | Stmt::Hold { rest, .. }
                | Stmt::View { rest, .. }
                | Stmt::Release { rest, .. }
                | Stmt::HoldCall { rest, .. }
                | Stmt::Enter { rest, .. }
                | Stmt::AnyHold { rest, .. } => rest,
                Stmt::OpenAny { body, .. } => {
                    branch(0, body);
                    break;
                }
                Stmt::Case { arms, .. } => {
                    for (i, a) in arms.iter().enumerate() {
                        branch(i, &a.1.1)
                    }
                    break;
                }
                Stmt::CasePlace { arms, .. } => {
                    for (i, a) in arms.iter().enumerate() {
                        branch(i, &a.1)
                    }
                    break;
                }
                Stmt::Join { body, rest, .. } | Stmt::Loop { body, rest, .. } => {
                    branch(0, body);
                    branch(1, rest);
                    break;
                }
                Stmt::Jump { .. }
                | Stmt::Continue { .. }
                | Stmt::Break { .. }
                | Stmt::Ret { .. }
                | Stmt::RetPlaces { .. }
                | Stmt::Abort { .. }
                | Stmt::Absurd { .. } => break,
            };
            *path.last_mut().unwrap() += 1;
        }
        path.pop();
    }
    walk(body, &mut Vec::new(), &mut visit);
}

pub(crate) fn target(s: &Stmt) -> Option<&super::Target> {
    match s {
        Stmt::Assign {
            r: RVal::Call { f, .. },
            ..
        }
        | Stmt::HoldCall { f, .. }
        | Stmt::Enter { f, .. } => Some(f),
        _ => None,
    }
}

/// `erasedAcyclic`: repeatedly remove an erased function that calls no
/// erased function still left; any left over call each other in a cycle.
pub fn erased_acyclic<'a>(
    traits: &'a crate::layered::LayeredVec<super::TraitDecl>,
    impls: &'a crate::layered::LayeredVec<super::Impl>,
    fns: &[(&'a str, &Stmt)],
) -> Chk<()> {
    let mut left: Vec<(&str, Vec<&str>)> = fns
        .iter()
        .map(|(name, body)| {
            let mut cs = vec![];
            statements(body, |s, _| {
                if let Some(f) = target(s) {
                    cs.push(&f.callee);
                }
            });
            let calls = cs
                .into_iter()
                .flat_map(|c| -> Vec<&'a str> {
                    match c {
                        Callee::Fn { g } => fns.iter().filter(|e| e.0 == g).map(|e| e.0).collect(),
                        // A member call stands for every implementation's
                        // function and the trait's default.
                        Callee::Member { r#trait, m, .. } => impls
                            .iter()
                            .filter(|i| &i.r#trait == r#trait)
                            .filter_map(|i| lookup(&i.members, m.as_str()))
                            .chain(
                                traits
                                    .iter()
                                    .filter(|t| &t.name == r#trait)
                                    .filter_map(|t| lookup(&t.defaults, m.as_str())),
                            )
                            .filter_map(|g| fns.iter().find(|e| e.0 == g).map(|e| e.0))
                            .collect(),
                    }
                })
                .collect();
            (*name, calls)
        })
        .collect();
    while !left.is_empty() {
        let found = left
            .iter()
            .position(|e| e.1.iter().all(|g| !left.iter().any(|l| l.0 == *g)));
        match found {
            Some(i) => {
                let name = left[i].0;
                left.retain(|e| e.0 != name);
            }
            None => {
                let names: Vec<&str> = left.iter().map(|e| e.0).collect();
                return Err(CoreError::new(
                    Rule::FnEraseBody,
                    format!(
                        "the erased functions [{}] call each other in a cycle",
                        names.join(", ")
                    ),
                ));
            }
        }
    }
    Ok(())
}

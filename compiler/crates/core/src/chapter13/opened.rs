//! A statement writes the name of a type that an `open` brings only inside
//! the body of that `open` (`core.any.open`). The model is
//! `closedTypeNamed` (`CoreSpec.Kernel`).

use super::{Arg, Callee, Ev, Form, Operand, RVal, Stmt, Target, Ty};
use std::collections::BTreeSet;

/// What says whether a type's name may not be written here.
type Closed<'a> = &'a dyn Fn(&str) -> bool;

fn ty(t: &Ty, closed: Closed<'_>) -> bool {
    let tys = |ts: &[Ty]| ts.iter().any(|t| ty(t, closed));
    let evs = |es: &[Ev]| es.iter().any(|e| evidence(e, closed));
    match t {
        Ty::Param { name } => closed(name.as_str()),
        Ty::Ptr { target: u }
        | Ty::Static { target: u }
        | Ty::Array { elem: u, .. }
        | Ty::Slice { elem: u } => ty(u, closed),
        Ty::Tuple { elems, .. } => tys(elems),
        Ty::Named {
            args,
            evidence: es,
            ..
        }
        | Ty::Assoc {
            args,
            evidence: es,
            ..
        } => tys(args) || evs(&es.0),
        Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
            tys(params) || ty(ret, closed)
        }
        Ty::Logical { form: f, .. } => form(f, closed),
        Ty::Any { binders, body, .. } => {
            let bounds = binders.iter().flat_map(|b| b.0.iter());
            bounds.flat_map(|b| b.types()).any(|t| ty(t, closed)) || ty(body, closed)
        }
        Ty::Int { .. }
        | Ty::Bool
        | Ty::Char
        | Ty::Float { .. }
        | Ty::Str
        | Ty::Never
        | Ty::Const { .. } => false,
    }
}

fn form(f: &Form, closed: Closed<'_>) -> bool {
    match f {
        Form::Plain => false,
        Form::Snap { ty: t } | Form::Model { ty: t } | Form::Itself { ty: t } => ty(t, closed),
        Form::Parts { forms } => forms.iter().any(|f| form(f, closed)),
    }
}

fn evidence(e: &Ev, closed: Closed<'_>) -> bool {
    match e {
        Ev::Impl { types, reqs, .. } => {
            types.iter().any(|t| ty(t, closed)) || reqs.iter().any(|e| evidence(e, closed))
        }
        Ev::Bound { recv, .. } => ty(recv, closed),
    }
}

fn operand(o: &Operand, closed: Closed<'_>) -> bool {
    match o {
        Operand::OffsetOf { record, .. } => ty(record, closed),
        Operand::FnAddr {
            types,
            evidence: es,
            ..
        } => types.iter().any(|t| ty(t, closed)) || es.iter().any(|e| evidence(e, closed)),
        _ => false,
    }
}

fn arguments(args: &[Arg], closed: Closed<'_>) -> bool {
    args.iter()
        .any(|a| matches!(a, Arg::Val { o } if operand(o, closed)))
}

fn target(t: &Target, closed: Closed<'_>) -> bool {
    let member = match &t.callee {
        Callee::Member { args, .. } => args.iter().any(|t| ty(t, closed)),
        Callee::Fn { .. } => false,
    };
    member
        || t.types.iter().any(|t| ty(t, closed))
        || t.evidence.iter().any(|e| evidence(e, closed))
}

fn right_side(r: &RVal, closed: Closed<'_>) -> bool {
    let one = |t: &Ty| ty(t, closed);
    let read = |o: &Operand| operand(o, closed);
    match r {
        RVal::Use { o } | RVal::Replace { o, .. } | RVal::Repeated { o, .. } => read(o),
        RVal::Call { f, args, .. } => target(f, closed) || arguments(args, closed),
        RVal::CallPtr { o, args } => read(o) || arguments(args, closed),
        RVal::Struct { ty, fields, .. } => one(ty) || fields.iter().any(|(_, o)| read(o)),
        RVal::Variant { ty, fields: os, .. }
        | RVal::Array {
            elem: ty,
            elems: os,
        } => one(ty) || os.iter().any(read),
        RVal::Tuple { elems, ty, .. } => ty.iter().any(|t| one(t)) || elems.iter().any(read),
        RVal::AnyMk {
            ty,
            witnesses,
            evidence: es,
            o,
            ..
        } => {
            one(ty)
                || witnesses.iter().any(one)
                || es.iter().any(|e| evidence(e, closed))
                || read(o)
        }
        RVal::Transport { o, ty, .. } => one(ty) || read(o),
        RVal::Term { .. } | RVal::Len { .. } => false,
    }
}

/// `closedTypeNamed`: whether a statement of `s` writes one of the types in
/// `all`, which the body's `open`s bring, outside the ones `open` binds.
pub(super) fn closed_type_named<'s>(
    mut s: &'s Stmt,
    all: &BTreeSet<&str>,
    open: &mut Vec<&'s str>,
) -> bool {
    let depth = open.len();
    let found = loop {
        let closed = |x: &str| all.contains(x) && !open.contains(&x);
        let here = match s {
            Stmt::Var { ty: t, .. } | Stmt::OpenAny { ty: t, .. } => ty(t, &closed),
            Stmt::Assign { r, .. } => right_side(r, &closed),
            Stmt::HoldCall { f, args, .. } | Stmt::Enter { f, args, .. } => {
                target(f, &closed) || arguments(args, &closed)
            }
            Stmt::Ret { o, .. } | Stmt::Case { o, .. } | Stmt::SelectVal { o, .. } => {
                operand(o, &closed)
            }
            _ => false,
        };
        if here {
            break true;
        }
        s = match s {
            Stmt::Var { rest, .. }
            | Stmt::Assign { rest, .. }
            | Stmt::Enter { rest, .. }
            | Stmt::HoldCall { rest, .. }
            | Stmt::LetE { rest, .. }
            | Stmt::Unpack { rest, .. }
            | Stmt::Destruct { rest, .. }
            | Stmt::Pack { rest, .. }
            | Stmt::Select { rest, .. }
            | Stmt::SelectVal { rest, .. }
            | Stmt::EndE { rest, .. }
            | Stmt::Clear { rest, .. }
            | Stmt::Bind { rest, .. }
            | Stmt::Hold { rest, .. }
            | Stmt::Release { rest, .. } => rest,
            Stmt::Case { arms, .. } => {
                break arms
                    .iter()
                    .any(|a| closed_type_named(&a.1.1, all, open));
            }
            Stmt::CasePlace { arms, .. } => {
                break arms.iter().any(|a| closed_type_named(&a.1, all, open));
            }
            Stmt::Join { body, rest, .. } | Stmt::Loop { body, rest, .. } => {
                if closed_type_named(body, all, open) {
                    break true;
                }
                rest
            }
            Stmt::OpenAny { types, body, .. } => {
                open.extend(types.iter().map(|x| x.as_str()));
                body
            }
            Stmt::Ret { .. }
            | Stmt::Jump { .. }
            | Stmt::Continue { .. }
            | Stmt::Break { .. }
            | Stmt::RetPlaces { .. }
            | Stmt::Absurd { .. } => break false,
        };
    };
    open.truncate(depth);
    found
}

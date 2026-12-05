//! Signature validation for the executable bindings carried by Core.
use crate::generics::{environment::Environment, environment::Scope, substitute::Substitution};
use crate::syntax::*;

pub const TOKEN: &str = "Token";

/// The private index of the Token contribution exposed by std as Alive(k).
pub fn alive(key: Term) -> Ty {
    Ty::Perm(
        TOKEN.into(),
        Term::App(
            Box::new(Term::Const("std::lifetime::exclusive contribution".into())),
            Box::new(key),
        ),
    )
}

/// The fact established when End consumes the contribution for this key.
pub fn dead_lifetime(key: Term) -> Term {
    Term::App(
        Box::new(Term::Const("std::lifetime::Dead".into())),
        Box::new(key),
    )
}

/// The symbolic image of the held value carried by a shared reference.
pub fn shared_referent(reference: Term) -> Term {
    Term::App(
        Box::new(Term::Const("$held referent".into())),
        Box::new(reference),
    )
}

fn equality(left: Term, right: Term) -> Term {
    Term::App(
        Box::new(Term::App(
            Box::new(Term::Const("eq".into())),
            Box::new(left),
        )),
        Box::new(right),
    )
}

fn reference(program: &Program, ty: &Ty, mutable: bool) -> Option<(Term, Ty)> {
    let (shape, key, substitution) = match ty {
        Ty::Apply(name, types, indices) => {
            let key = indices.last()?;
            let generic = program
                .generics
                .structs
                .iter()
                .find(|s| s.definition.name == *name)?;
            if generic.parameters.len() != types.len()
                || generic.indices.len() != indices.len()
                || !matches!((types.len(), indices.len()), (0, _) | (1, 1))
            {
                return None;
            }
            // A specialized shape has no ordinary parameters. The nested
            // layout's slots precede the reference's own lifetime slot.
            let substitution = Substitution {
                types: generic
                    .parameters
                    .iter()
                    .map(|p| p.name.clone())
                    .zip(types.iter().cloned())
                    .collect(),
                indices: generic
                    .indices
                    .iter()
                    .cloned()
                    .zip(indices.iter().cloned())
                    .collect(),
            };
            (&generic.definition, key, substitution)
        }
        Ty::Indexed(name, indices) => {
            let [key] = indices.as_slice() else {
                return None;
            };
            (program.struct_(name)?, key, Substitution::default())
        }
        _ => return None,
    };
    let expected = if mutable {
        StructRepresentation::MutableReference
    } else {
        StructRepresentation::SharedReference
    };
    if shape.representation != expected
        || shape.linear
        || shape.copy == mutable
        || !shape.plain
        || !shape.invariants.is_empty()
    {
        return None;
    }
    let [(field, Ty::Ptr(pointee))] = shape.fields.as_slice() else {
        return None;
    };
    if field != "pointer" {
        return None;
    }
    Some((key.clone(), substitution.ty(pointee)))
}

fn paired(program: &Program, current: &str, enter: bool, expected: Intrinsic) -> bool {
    let mut roles = program.scopes.iter().filter_map(|(begin, end)| {
        if enter && begin == current {
            Some(end.as_str())
        } else if !enter && end == current {
            Some(begin.as_str())
        } else {
            None
        }
    });
    let Some(first) = roles.next() else {
        return false;
    };
    let valid = |peer: &str| {
        program
            .fn_(peer)
            .or_else(|| {
                program
                    .generics
                    .functions
                    .iter()
                    .map(|f| &f.definition)
                    .find(|f| f.name == peer)
            })
            .is_some_and(|f| f.intrinsic == Some(expected))
    };
    valid(first)
        && if enter {
            roles.next().is_none()
        } else {
            roles.all(valid)
        }
}

pub(crate) fn check(program: &Program, f: &FnDecl, scope: &Scope) -> Result<(), String> {
    let Some(intrinsic) = f.intrinsic else {
        return Ok(());
    };
    let invalid = || format!("{}: invalid signature for {intrinsic:?}", f.name);
    let [param] = f.params.as_slice() else {
        return Err(invalid());
    };
    let result_mode = intrinsic.lifetime_accessor().unwrap_or(Mode::Val);
    if f.trusted.is_none()
        || f.linkage != Linkage::Internal
        || f.ret_mode != result_mode
        || !f.needs_p.is_empty()
        || f.typed_postcondition.is_some()
    {
        return Err(invalid());
    }
    // Older Core declarations may omit the observation. An executable
    // binding can promise only the equation of its admitted std operation.
    let result = || Term::Var("result".into());
    let argument = || Term::Var(param.name.clone());
    let proves_exactly = |expected| f.gives_p.is_empty() || f.gives_p == [expected];
    let valid = match intrinsic {
        Intrinsic::ReadSharedRef | Intrinsic::BorrowSharedRef => {
            let [token] = f.needs.as_slice() else {
                return Err(invalid());
            };
            let (key, pointee) = reference(program, &param.ty, false).ok_or_else(invalid)?;
            param.mode == Mode::Val
                && token.mode == Mode::Shr
                && token.ty == alive(key)
                && f.ret == pointee
                && f.gives.is_empty()
                && f.lresults.is_empty()
                && (intrinsic == Intrinsic::BorrowSharedRef
                    || Environment::new(program).classes(scope, &pointee)?.copy)
                && proves_exactly(equality(result(), shared_referent(argument())))
        }
        Intrinsic::FreezeMutableRef => {
            let (key, pointee) = reference(program, &param.ty, true).ok_or_else(invalid)?;
            let (frozen_key, frozen_pointee) =
                reference(program, &f.ret, false).ok_or_else(invalid)?;
            param.mode == Mode::Val
                && key == frozen_key
                && pointee == frozen_pointee
                && f.needs.is_empty()
                && f.gives.is_empty()
                && f.lresults.is_empty()
                && f.gives_p.is_empty()
        }
        Intrinsic::BorrowMutableRef => {
            let [token] = f.needs.as_slice() else {
                return Err(invalid());
            };
            let (key, pointee) = reference(program, &param.ty, true).ok_or_else(invalid)?;
            param.mode == Mode::Mut
                && token.mode == Mode::Shr
                && token.ty == alive(key)
                && f.ret == pointee
                && f.gives.is_empty()
                && f.lresults.is_empty()
                && f.gives_p.is_empty()
        }
        Intrinsic::BeginSharedLifetime | Intrinsic::BeginMutableLifetime => {
            let mutable = intrinsic == Intrinsic::BeginMutableLifetime;
            let end = if mutable {
                Intrinsic::EndMutableLifetime
            } else {
                Intrinsic::EndSharedLifetime
            };
            let [key] = f.lresults.as_slice() else {
                return Err(invalid());
            };
            let [(_, token)] = f.gives.as_slice() else {
                return Err(invalid());
            };
            let (reference_key, pointee) =
                reference(program, &f.ret, mutable).ok_or_else(invalid)?;
            paired(program, &f.name, true, end)
                && param.mode == Mode::Shr
                && param.ty == pointee
                && reference_key == Term::Var(key.clone())
                && *token == alive(reference_key)
                && f.lparams.is_empty()
                && f.needs.is_empty()
                && if mutable {
                    f.gives_p.is_empty()
                } else {
                    proves_exactly(equality(shared_referent(result()), argument()))
                }
        }
        Intrinsic::EndSharedLifetime | Intrinsic::EndMutableLifetime => {
            let start = if intrinsic == Intrinsic::EndMutableLifetime {
                Intrinsic::BeginMutableLifetime
            } else {
                Intrinsic::BeginSharedLifetime
            };
            let [token] = f.needs.as_slice() else {
                return Err(invalid());
            };
            let Ty::Perm(_, Term::App(_, key)) = &token.ty else {
                return Err(invalid());
            };
            paired(program, &f.name, false, start)
                && param.mode == Mode::Shr
                && token.mode == Mode::Val
                && token.ty == alive(*key.clone())
                && f.ret == Ty::Unit
                && f.gives.is_empty()
                && f.lresults.is_empty()
                && (f.gives_p.is_empty()
                    || f.gives_p.as_slice() == [dead_lifetime(key.as_ref().clone())])
        }
    };
    if !valid {
        return Err(invalid());
    }
    Ok(())
}

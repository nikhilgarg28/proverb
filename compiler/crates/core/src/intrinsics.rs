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

fn shared_reference(program: &Program, ty: &Ty) -> Option<(Term, Ty)> {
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
    if shape.representation != StructRepresentation::SharedReference
        || shape.linear
        || !shape.copy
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

fn paired(program: &Program, current: &str, enter: bool) -> bool {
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
    let expected = if enter {
        Intrinsic::EndSharedLifetime
    } else {
        Intrinsic::BeginSharedLifetime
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
    let result_mode = if intrinsic == Intrinsic::BorrowSharedRef {
        Mode::Shr
    } else {
        Mode::Val
    };
    if f.trusted.is_none()
        || f.linkage != Linkage::Internal
        || f.ret_mode != result_mode
        || !f.needs_p.is_empty()
        || !f.gives_p.is_empty()
    {
        return Err(invalid());
    }
    let valid = match intrinsic {
        Intrinsic::ReadSharedRef | Intrinsic::BorrowSharedRef => {
            let [token] = f.needs.as_slice() else {
                return Err(invalid());
            };
            let (key, pointee) = shared_reference(program, &param.ty).ok_or_else(invalid)?;
            param.mode == Mode::Val
                && token.mode == Mode::Shr
                && token.ty == alive(key)
                && f.ret == pointee
                && f.gives.is_empty()
                && f.lresults.is_empty()
                && (intrinsic == Intrinsic::BorrowSharedRef
                    || Environment::new(program).classes(scope, &pointee)?.copy)
        }
        Intrinsic::BeginSharedLifetime => {
            let [key] = f.lresults.as_slice() else {
                return Err(invalid());
            };
            let [(_, token)] = f.gives.as_slice() else {
                return Err(invalid());
            };
            let (reference_key, pointee) = shared_reference(program, &f.ret).ok_or_else(invalid)?;
            paired(program, &f.name, true)
                && param.mode == Mode::Shr
                && param.ty == pointee
                && reference_key == Term::Var(key.clone())
                && *token == alive(reference_key)
                && f.lparams.is_empty()
                && f.needs.is_empty()
        }
        Intrinsic::EndSharedLifetime => {
            let [token] = f.needs.as_slice() else {
                return Err(invalid());
            };
            let Ty::Perm(_, Term::App(_, key)) = &token.ty else {
                return Err(invalid());
            };
            paired(program, &f.name, false)
                && param.mode == Mode::Shr
                && token.mode == Mode::Val
                && token.ty == alive(*key.clone())
                && f.ret == Ty::Unit
                && f.gives.is_empty()
                && f.lresults.is_empty()
        }
    };
    if !valid {
        return Err(invalid());
    }
    Ok(())
}

//! Models derived from actual runtime declarations. Nominal markers and phantom
//! arguments are ordinary checked terms; no axiom or runtime storage is added.
use crate::generics::substitute::Substitution;
use crate::proof_kernel::{CheckedLogicEnv, Term};
use crate::{ModelOrigin, Program, Ty};
use num_bigint::BigUint;
use std::collections::HashMap;

type Result<T> = std::result::Result<T, String>;
pub type Models = HashMap<String, Term>;
fn c(name: &str, levels: &[u32]) -> Term {
    Term::Constant {
        name: name.into(),
        levels: levels.into(),
    }
}
fn app(f: Term, a: Term) -> Term {
    Term::App {
        r#fn: Box::new(f),
        arg: Box::new(a),
    }
}
fn apps(f: Term, args: impl IntoIterator<Item = Term>) -> Term {
    args.into_iter().fold(f, app)
}
fn lam(domain: Term, body: Term) -> Term {
    Term::Lam {
        domain: Box::new(domain),
        body: Box::new(body),
    }
}
fn pi(domain: Term, body: Term) -> Term {
    Term::Pi {
        domain: Box::new(domain),
        body: Box::new(body),
    }
}
pub fn shift(term: &Term, count: u32, depth: u32) -> Result<Term> {
    Ok(match term {
        Term::Bound { index } if *index >= depth => Term::Bound {
            index: index
                .checked_add(count)
                .ok_or("runtime model: binder overflow")?,
        },
        Term::App { r#fn, arg } => app(shift(r#fn, count, depth)?, shift(arg, count, depth)?),
        Term::Lam { domain, body } => lam(
            shift(domain, count, depth)?,
            shift(
                body,
                count,
                depth
                    .checked_add(1)
                    .ok_or("runtime model: binder overflow")?,
            )?,
        ),
        Term::Pi { domain, body } => pi(
            shift(domain, count, depth)?,
            shift(
                body,
                count,
                depth
                    .checked_add(1)
                    .ok_or("runtime model: binder overflow")?,
            )?,
        ),
        Term::LetE {
            r#type,
            value,
            body,
        } => Term::LetE {
            r#type: Box::new(shift(r#type, count, depth)?),
            value: Box::new(shift(value, count, depth)?),
            body: Box::new(shift(
                body,
                count,
                depth
                    .checked_add(1)
                    .ok_or("runtime model: binder overflow")?,
            )?),
        },
        _ => term.clone(),
    })
}
pub fn marker(origin: &ModelOrigin) -> Result<(Term, Term)> {
    let bytes: Vec<_> = std::iter::once(1).chain(origin.name.bytes()).collect();
    let identity = Term::Nat {
        value: BigUint::from_bytes_be(&bytes).to_string(),
    };
    let tag = apps(c("Eq", &[1]), [c("Nat", &[]), identity.clone(), identity]);
    let domains = std::iter::once(&tag)
        .chain(&origin.arguments)
        .enumerate()
        .map(|(i, t)| {
            shift(
                t,
                i.try_into()
                    .map_err(|_| "runtime model: too many arguments")?,
                0,
            )
        })
        .collect::<Result<Vec<_>>>()?;
    let mut ty = c("PUnit", &[1]);
    let mut value = c("PUnit.unit", &[1]);
    for domain in domains.into_iter().rev() {
        ty = pi(domain.clone(), ty);
        value = lam(domain, value);
    }
    Ok((ty, value))
}
pub fn product_type(fields: &[Term], tail: Term) -> Result<Term> {
    fields.iter().rev().try_fold(tail, |rest, field| {
        Ok(apps(
            c("PSigma", &[1, 1]),
            [field.clone(), lam(field.clone(), shift(&rest, 1, 0)?)],
        ))
    })
}
pub fn product_value(
    fields: &[Term],
    tail_type: Term,
    values: &[Term],
    tail: Term,
) -> Result<Term> {
    if fields.len() != values.len() {
        return Err("runtime model: wrong constructor field arity".into());
    }
    let mut ty = tail_type;
    let mut result = tail;
    for (field, value) in fields.iter().zip(values).rev() {
        let family = lam(field.clone(), shift(&ty, 1, 0)?);
        result = apps(
            c("PSigma.mk", &[1, 1]),
            [field.clone(), family.clone(), value.clone(), result],
        );
        ty = apps(c("PSigma", &[1, 1]), [field.clone(), family]);
    }
    Ok(result)
}
pub fn project(fields: &[Term], tail: &Term, value: Term, index: usize) -> Result<Term> {
    if index >= fields.len() {
        return Err("runtime model: unknown field".into());
    }
    let mut current = value;
    for i in 0..=index {
        let field = &fields[i];
        let family = lam(
            field.clone(),
            shift(&product_type(&fields[i + 1..], tail.clone())?, 1, 0)?,
        );
        current = apps(
            c(
                if i == index {
                    "PSigma.fst"
                } else {
                    "PSigma.snd"
                },
                &[1, 1],
            ),
            [field.clone(), family, current],
        );
    }
    Ok(current)
}

pub struct StructShape {
    pub origin: ModelOrigin,
    pub fields: Vec<(String, Ty)>,
}
fn shape(program: &Program, ty: &Ty) -> Result<(StructShape, Vec<Ty>)> {
    match ty {
        Ty::Named(name) => {
            let declaration = program
                .structs
                .iter()
                .find(|d| &d.name == name)
                .ok_or("runtime model: unknown struct")?;
            Ok((
                StructShape {
                    origin: declaration
                        .model_origin
                        .clone()
                        .unwrap_or_else(|| ModelOrigin {
                            name: name.clone(),
                            arguments: vec![],
                        }),
                    fields: declaration.fields.clone(),
                },
                vec![],
            ))
        }
        Ty::Apply(name, arguments, indices) if indices.is_empty() => {
            let declaration = program
                .generics
                .structs
                .iter()
                .find(|d| &d.definition.name == name)
                .ok_or("runtime model: this aggregate is not represented")?;
            if !declaration.indices.is_empty()
                || declaration.parameters.len() != arguments.len()
                || declaration.definition.model_origin.is_some()
            {
                return Err("runtime model: indexed or malformed struct application".into());
            }
            let substitution = Substitution {
                types: declaration
                    .parameters
                    .iter()
                    .map(|p| p.name.clone())
                    .zip(arguments.iter().cloned())
                    .collect(),
                ..Default::default()
            };
            Ok((
                StructShape {
                    origin: ModelOrigin {
                        name: name.clone(),
                        arguments: vec![],
                    },
                    fields: declaration
                        .definition
                        .fields
                        .iter()
                        .map(|(name, ty)| (name.clone(), substitution.ty(ty)))
                        .collect(),
                },
                arguments.clone(),
            ))
        }
        _ => Err("runtime model: this struct type is not represented".into()),
    }
}
pub fn model_type(program: Option<&Program>, models: &Models, ty: &Ty) -> Result<Term> {
    derive(program, models, ty, &[], &[])
}
fn derive(
    program: Option<&Program>,
    models: &Models,
    ty: &Ty,
    active: &[String],
    known: &[(Ty, Term)],
) -> Result<Term> {
    if let Some((_, model)) = known.iter().find(|(old, _)| old == ty) {
        return Ok(model.clone());
    }
    match ty {
        Ty::Param(name) => models
            .get(name)
            .cloned()
            .ok_or_else(|| "runtime model: missing abstract model".into()),
        Ty::Int(_) | Ty::TargetInt(_, false) => Ok(c("Nat", &[])),
        Ty::SInt(_) | Ty::TargetInt(_, true) => Ok(c("Int", &[])),
        Ty::Bool => Ok(c("Bool", &[])),
        Ty::Unit => Ok(c("PUnit", &[1])),
        Ty::Named(name) | Ty::Apply(name, _, _) => {
            if active.contains(name) {
                return Err("runtime model: recursive aggregate models are not represented".into());
            }
            let p = program.ok_or("runtime model: missing declarations")?;
            let (mut shape, arguments) = shape(p, ty)?;
            let args = arguments
                .iter()
                .map(|arg| derive(program, models, arg, active, known))
                .collect::<Result<Vec<_>>>()?;
            let known = arguments
                .into_iter()
                .zip(args.iter().cloned())
                .chain(known.iter().cloned())
                .collect::<Vec<_>>();
            shape.origin.arguments.extend(args);
            let active = std::iter::once(name.clone())
                .chain(active.iter().cloned())
                .collect::<Vec<_>>();
            let fields = shape
                .fields
                .iter()
                .map(|(_, ty)| derive(program, models, ty, &active, &known))
                .collect::<Result<Vec<_>>>()?;
            product_type(&fields, marker(&shape.origin)?.0)
        }
        _ => Err("runtime model: this runtime type is not represented".into()),
    }
}
pub fn struct_model(
    program: &Program,
    models: &Models,
    ty: &Ty,
) -> Result<(StructShape, Vec<Term>)> {
    let (mut shape, arguments) = shape(program, ty)?;
    for argument in &arguments {
        shape
            .origin
            .arguments
            .push(model_type(Some(program), models, argument)?);
    }
    let fields = shape
        .fields
        .iter()
        .map(|(_, ty)| model_type(Some(program), models, ty))
        .collect::<Result<_>>()?;
    Ok((shape, fields))
}
pub fn validate(env: &mut CheckedLogicEnv, program: &Program) -> Result<()> {
    for declaration in &program.generics.structs {
        if declaration.definition.model_origin.is_some() {
            return Err(
                "runtime model: generic templates cannot rename their model identity".into(),
            );
        }
    }
    for declaration in &program.structs {
        if let Some(origin) = &declaration.model_origin {
            for argument in &origin.arguments {
                env.check(argument.clone(), Term::Sort { level: 1 })?;
            }
        }
    }
    Ok(())
}

/// Infer a source-point aggregate model from its checked value and telescope.
/// These are candidate-building data; final core admission derives the type
/// again from actual runtime declarations. No model annotation grants a fact.
pub fn captured(
    env: &mut CheckedLogicEnv,
    domains: &[Term],
    models: &Models,
    ty: &Ty,
    value: Option<&Term>,
) -> Result<Term> {
    if let Ok(model) = model_type(None, models, ty) {
        return Ok(model);
    }
    if !matches!(ty, Ty::Named(_) | Ty::Apply(..)) {
        return Err("runtime model: this captured runtime type is not represented".into());
    }
    let value = value.ok_or("runtime model: captured aggregate has no value")?;
    let closed = domains
        .iter()
        .rev()
        .fold(value.clone(), |body, domain| lam(domain.clone(), body));
    let mut model = env.infer(closed)?.type_().clone();
    model = env.normalize_opaque(model)?;
    for _ in domains {
        let Term::Pi { body, .. } = model else {
            return Err("runtime model: inferred capture telescope differs".into());
        };
        model = *body;
    }
    env.check(
        domains
            .iter()
            .rev()
            .fold(model.clone(), |body, domain| lam(domain.clone(), body)),
        domains
            .iter()
            .rev()
            .fold(Term::Sort { level: 1 }, |body, domain| {
                pi(domain.clone(), body)
            }),
    )?;
    Ok(model)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    #[test]
    fn unused_model_metadata_is_checked_without_a_body_certificate() {
        for argument in [
            c("True", &[]),
            Term::Bound { index: 0 },
            Term::Nat { value: "7".into() },
        ] {
            let p: Program = serde_json::from_value(json!({
                "structs":[{"name":"Empty","fields":[],"copy":false,"plain":false,"linear":false,"invariants":[],
                    "model_origin":{"name":"Origin","arguments":[argument]}}],
                "enums":[],"perms":[],"fns":[]
            })).unwrap();
            assert!(
                crate::check_program(&p).is_err(),
                "malformed unused model argument admitted"
            );
        }
    }
    #[test]
    fn declaration_names_and_phantom_models_are_not_definitional_equalities() {
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        let origin = ModelOrigin {
            name: "Pair".into(),
            arguments: vec![c("Nat", &[])],
        };
        let (a, value) = marker(&origin).unwrap();
        env.check(value.clone(), a).unwrap();
        for other in [
            ModelOrigin {
                name: "Other".into(),
                ..origin.clone()
            },
            ModelOrigin {
                arguments: vec![c("Bool", &[])],
                ..origin
            },
        ] {
            let (b, _) = marker(&other).unwrap();
            assert!(env.check(value.clone(), b).is_err());
        }
    }
}

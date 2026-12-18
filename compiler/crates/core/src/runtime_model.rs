//! Models derived from actual runtime declarations. Nominal markers and phantom
//! arguments are ordinary checked terms; no axiom or runtime storage is added.
use crate::generics::substitute::{Substitution, index_variables};
use crate::proof_kernel::{CheckedLogicEnv, Term};
use crate::{ModelOrigin, Program, Ty};
use num_bigint::BigUint;
use std::collections::{BTreeSet, HashMap};
pub mod enum_elimination;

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
/// `term` with the `count` binders at `depth` taken away: a reference to
/// one of them is an error, one past them moves down by `count`.
pub fn unshift(term: &Term, count: u32, depth: u32) -> Result<Term> {
    let under = |d: u32| d.checked_add(1).ok_or("runtime model: binder overflow");
    Ok(match term {
        Term::Bound { index } if *index >= depth => {
            if *index < depth + count {
                return Err(
                    "runtime model: a field's type mentions a field the product leaves out".into(),
                );
            }
            Term::Bound {
                index: index - count,
            }
        }
        Term::App { r#fn, arg } => app(unshift(r#fn, count, depth)?, unshift(arg, count, depth)?),
        Term::Lam { domain, body } => lam(
            unshift(domain, count, depth)?,
            unshift(body, count, under(depth)?)?,
        ),
        Term::Pi { domain, body } => pi(
            unshift(domain, count, depth)?,
            unshift(body, count, under(depth)?)?,
        ),
        Term::LetE {
            r#type,
            value,
            body,
        } => Term::LetE {
            r#type: Box::new(unshift(r#type, count, depth)?),
            value: Box::new(unshift(value, count, depth)?),
            body: Box::new(unshift(body, count, under(depth)?)?),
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
/// The family of each pair of the product `fields` then `tail`, field by
/// field: entry `k` is `fun x: fields[k] => product of fields[k+1..]`, so
/// that the product from `k` is `PSigma fields[k] family[k]`. Built once,
/// from the last field, so a projection costs no rebuilt products.
pub fn families(fields: &[Term], tail: &Term) -> Result<Vec<Term>> {
    let mut out = Vec::with_capacity(fields.len());
    let mut rest = tail.clone();
    for field in fields.iter().rev() {
        let family = lam(field.clone(), shift(&rest, 1, 0)?);
        rest = apps(c("PSigma", &[1, 1]), [field.clone(), family.clone()]);
        out.push(family);
    }
    out.reverse();
    Ok(out)
}

/// [`product_value`] with the product's [`families`] built already.
pub fn product_value_at(
    fields: &[Term],
    families: &[Term],
    values: &[Term],
    tail: Term,
) -> Result<Term> {
    if fields.len() != values.len() || families.len() != fields.len() {
        return Err("runtime model: wrong constructor field arity".into());
    }
    let mut result = tail;
    for ((field, family), value) in fields.iter().zip(families).zip(values).rev() {
        result = apps(
            c("PSigma.mk", &[1, 1]),
            [field.clone(), family.clone(), value.clone(), result],
        );
    }
    Ok(result)
}

pub(crate) fn suffix(fields: &[Term], tail: &Term, value: Term, count: usize) -> Result<Term> {
    if count > fields.len() {
        return Err("runtime model: unknown field suffix".into());
    }
    let families = families(fields, tail)?;
    Ok(snds(fields, &families, value, count))
}

/// `count` second projections of `value`, through the pairs of `fields`.
fn snds(fields: &[Term], families: &[Term], mut value: Term, count: usize) -> Term {
    for i in 0..count {
        value = apps(
            c("PSigma.snd", &[1, 1]),
            [fields[i].clone(), families[i].clone(), value],
        );
    }
    value
}

pub fn project(fields: &[Term], tail: &Term, value: Term, index: usize) -> Result<Term> {
    if index >= fields.len() {
        return Err("runtime model: unknown field".into());
    }
    project_at(fields, &families(fields, tail)?, value, index)
}

/// [`project`] with the product's [`families`] built already.
pub fn project_at(fields: &[Term], families: &[Term], value: Term, index: usize) -> Result<Term> {
    if index >= fields.len() || families.len() != fields.len() {
        return Err("runtime model: unknown field".into());
    }
    let value = snds(fields, families, value, index);
    Ok(apps(
        c("PSigma.fst", &[1, 1]),
        [fields[index].clone(), families[index].clone(), value],
    ))
}

/// `term` with each free variable mapped by `f(index, depth)`, `depth` the
/// binders entered inside `term`.
pub(crate) fn map_bound(
    term: &Term,
    depth: u32,
    f: &dyn Fn(u32, u32) -> Result<Term>,
) -> Result<Term> {
    Ok(match term {
        Term::Bound { index } if *index >= depth => f(*index, depth)?,
        Term::App { r#fn, arg } => app(map_bound(r#fn, depth, f)?, map_bound(arg, depth, f)?),
        Term::Lam { domain, body } => {
            lam(map_bound(domain, depth, f)?, map_bound(body, depth + 1, f)?)
        }
        Term::Pi { domain, body } => {
            pi(map_bound(domain, depth, f)?, map_bound(body, depth + 1, f)?)
        }
        Term::LetE {
            r#type,
            value,
            body,
        } => Term::LetE {
            r#type: Box::new(map_bound(r#type, depth, f)?),
            value: Box::new(map_bound(value, depth, f)?),
            body: Box::new(map_bound(body, depth + 1, f)?),
        },
        _ => term.clone(),
    })
}

/// `term` with the variable `j` binders out replaced by `value`, written
/// outside the term, and the variables beyond it moved one binder in.
fn instantiate_at(j: u32, value: &Term, term: &Term) -> Result<Term> {
    map_bound(term, 0, &|i, d| {
        Ok(match (i - d).cmp(&j) {
            std::cmp::Ordering::Less => Term::Bound { index: i },
            std::cmp::Ordering::Equal => shift(value, d + j, 0)?,
            std::cmp::Ordering::Greater => Term::Bound { index: i - 1 },
        })
    })
}

// A record's snapshot type is a dependent product: each field's type is
// written under the binders of the fields before it, and is in `Sort u`,
// `u` being 0 for a proof field and 1 otherwise. A product whose types
// mention no earlier field and are all in `Type` is the one
// `product_type` builds.

/// The fields after the first, with the first's binder replaced by
/// `value`: the `j`th of them is under `j + 1` binders.
fn telescope_rest(rest: &[(Term, u32)], value: &Term) -> Result<Vec<(Term, u32)>> {
    rest.iter()
        .enumerate()
        .map(|(j, (t, u))| Ok((instantiate_at(j as u32, value, t)?, *u)))
        .collect()
}

pub fn telescope_type(fields: &[(Term, u32)], tail: &Term) -> Result<Term> {
    let Some(((first, u), rest)) = fields.split_first() else {
        return Ok(tail.clone());
    };
    Ok(apps(
        c("PSigma", &[*u, 1]),
        [
            first.clone(),
            lam(first.clone(), telescope_type(rest, &shift(tail, 1, 0)?)?),
        ],
    ))
}

pub fn telescope_value(
    fields: &[(Term, u32)],
    tail_type: &Term,
    values: &[Term],
    tail: Term,
) -> Result<Term> {
    match (fields.split_first(), values.split_first()) {
        (None, None) => Ok(tail),
        (Some(((first, u), rest)), Some((value, values))) => {
            let family = lam(
                first.clone(),
                telescope_type(rest, &shift(tail_type, 1, 0)?)?,
            );
            let more = telescope_value(&telescope_rest(rest, value)?, tail_type, values, tail)?;
            Ok(apps(
                c("PSigma.mk", &[*u, 1]),
                [first.clone(), family, value.clone(), more],
            ))
        }
        _ => Err("runtime model: wrong constructor field arity".into()),
    }
}

pub fn telescope_project(
    fields: &[(Term, u32)],
    tail: &Term,
    value: Term,
    index: usize,
) -> Result<Term> {
    let Some(((first, u), rest)) = fields.split_first() else {
        return Err("runtime model: unknown field".into());
    };
    let family = lam(first.clone(), telescope_type(rest, &shift(tail, 1, 0)?)?);
    let args = |v: Term| [first.clone(), family.clone(), v];
    let fst = apps(c("PSigma.fst", &[*u, 1]), args(value.clone()));
    if index == 0 {
        return Ok(fst);
    }
    let snd = apps(c("PSigma.snd", &[*u, 1]), args(value));
    telescope_project(&telescope_rest(rest, &fst)?, tail, snd, index - 1)
}

pub struct StructShape {
    pub origin: ModelOrigin,
    pub fields: Vec<(String, Ty)>,
    snapshot_complete: bool,
}
pub struct EnumShape {
    pub origin: ModelOrigin,
    pub variants: Vec<(String, Vec<Ty>)>,
    snapshot_complete: bool,
}
fn enum_shape(program: &Program, ty: &Ty) -> Result<(EnumShape, Vec<Ty>)> {
    match ty {
        Ty::Named(name) => {
            let declaration = program
                .enums
                .iter()
                .find(|d| &d.name == name)
                .ok_or("runtime model: unknown enum")?;
            Ok((
                EnumShape {
                    origin: declaration
                        .model_origin
                        .clone()
                        .unwrap_or_else(|| ModelOrigin {
                            name: name.clone(),
                            arguments: vec![],
                        }),
                    variants: declaration.variants.clone(),
                    snapshot_complete: declaration.model_origin.is_none(),
                },
                vec![],
            ))
        }
        Ty::Apply(name, arguments, indices) if indices.is_empty() => {
            let declaration = program
                .generics
                .enums
                .iter()
                .find(|d| &d.definition.name == name)
                .ok_or("runtime model: this enum is not represented")?;
            if !declaration.indices.is_empty()
                || declaration.parameters.len() != arguments.len()
                || declaration.definition.model_origin.is_some()
            {
                return Err("runtime model: indexed or malformed enum application".into());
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
                EnumShape {
                    origin: ModelOrigin {
                        name: name.clone(),
                        arguments: vec![],
                    },
                    variants: declaration
                        .definition
                        .variants
                        .iter()
                        .map(|(name, fields)| {
                            (
                                name.clone(),
                                fields.iter().map(|t| substitution.ty(t)).collect(),
                            )
                        })
                        .collect(),
                    snapshot_complete: true,
                },
                arguments.clone(),
            ))
        }
        _ => Err("runtime model: this enum type is not represented".into()),
    }
}
fn enum_family(first: &Term, rest: &Term) -> Result<Term> {
    Ok(lam(
        c("Bool", &[]),
        apps(
            c("Bool.rec", &[2]),
            [
                lam(c("Bool", &[]), Term::Sort { level: 1 }),
                shift(first, 1, 0)?,
                shift(rest, 1, 0)?,
                Term::Bound { index: 0 },
            ],
        ),
    ))
}
pub fn enum_payload_type(variants: &[Vec<Term>]) -> Result<Term> {
    let mut rest = apps(
        c("PSigma", &[0, 1]),
        [c("False", &[]), lam(c("False", &[]), c("PUnit", &[1]))],
    );
    for fields in variants.iter().rev() {
        let first = product_type(fields, c("PUnit", &[1]))?;
        rest = apps(
            c("PSigma", &[1, 1]),
            [c("Bool", &[]), enum_family(&first, &rest)?],
        );
    }
    Ok(rest)
}
pub fn enum_payload_value(variants: &[Vec<Term>], index: usize, values: &[Term]) -> Result<Term> {
    let (fields, rest) = variants
        .split_first()
        .ok_or("enum model: unknown variant")?;
    let first = product_type(fields, c("PUnit", &[1]))?;
    let family = enum_family(&first, &enum_payload_type(rest)?)?;
    let value = if index == 0 {
        product_value(fields, c("PUnit", &[1]), values, c("PUnit.unit", &[1]))?
    } else {
        enum_payload_value(rest, index - 1, values)?
    };
    Ok(apps(
        c("PSigma.mk", &[1, 1]),
        [
            c("Bool", &[]),
            family,
            c(
                if index == 0 {
                    "Bool.false"
                } else {
                    "Bool.true"
                },
                &[],
            ),
            value,
        ],
    ))
}
/// The arm applied to the components of `payload`, a value of the product
/// of `fields`.
fn apply_fields(fields: &[Term], arm: Term, payload: &Term) -> Result<Term> {
    let mut out = arm;
    for i in 0..fields.len() {
        out = app(out, project(fields, &c("PUnit", &[1]), payload.clone(), i)?);
    }
    Ok(out)
}
/// Case analysis of the enum payload `value` into the type `result` (of
/// `Type`): each arm, in variant order, a function of its variant's
/// components to `result`. The tag is eliminated with `Bool.rec` at the
/// motive `b => family b -> result` and applied to the payload, so the
/// kernel reduces it on a value built by `enum_payload_value`.
pub fn enum_cases(
    variants: &[Vec<Term>],
    result: &Term,
    arms: &[Term],
    value: Term,
) -> Result<Term> {
    match (variants.split_first(), arms.split_first()) {
        (None, None) => Ok(apps(
            c("False.elim", &[1]),
            [
                result.clone(),
                apps(
                    c("PSigma.fst", &[0, 1]),
                    [
                        c("False", &[]),
                        lam(c("False", &[]), c("PUnit", &[1])),
                        value,
                    ],
                ),
            ],
        )),
        (Some((fields, rest)), Some((arm, arms))) => {
            let first = product_type(fields, c("PUnit", &[1]))?;
            let rest_ty = enum_payload_type(rest)?;
            let family = enum_family(&first, &rest_ty)?;
            let fst = apps(
                c("PSigma.fst", &[1, 1]),
                [c("Bool", &[]), family.clone(), value.clone()],
            );
            let snd = apps(
                c("PSigma.snd", &[1, 1]),
                [c("Bool", &[]), family.clone(), value],
            );
            let motive = lam(
                c("Bool", &[]),
                pi(
                    app(shift(&family, 1, 0)?, Term::Bound { index: 0 }),
                    shift(result, 2, 0)?,
                ),
            );
            // Under the arm's binder the payload types, which may name
            // outer binders, are shifted with everything else.
            let under = |ts: &[Term]| {
                ts.iter()
                    .map(|t| shift(t, 1, 0))
                    .collect::<Result<Vec<_>>>()
            };
            let on_first = lam(
                first,
                apply_fields(
                    &under(fields)?,
                    shift(arm, 1, 0)?,
                    &Term::Bound { index: 0 },
                )?,
            );
            let arms = arms
                .iter()
                .map(|a| shift(a, 1, 0))
                .collect::<Result<Vec<_>>>()?;
            let rest = rest.iter().map(|v| under(v)).collect::<Result<Vec<_>>>()?;
            let on_rest = lam(
                rest_ty,
                enum_cases(
                    &rest,
                    &shift(result, 1, 0)?,
                    &arms,
                    Term::Bound { index: 0 },
                )?,
            );
            Ok(apps(
                c("Bool.rec", &[1]),
                [motive, on_first, on_rest, fst, snd],
            ))
        }
        _ => Err("enum cases: the arms and the variants differ in number".into()),
    }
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
                    snapshot_complete: declaration.model_origin.is_none()
                        && declaration.representation
                            == crate::syntax::StructRepresentation::Ordinary
                        && declaration.invariants.is_empty(),
                },
                vec![],
            ))
        }
        Ty::Apply(name, arguments, indices) => {
            let declaration = program
                .generics
                .structs
                .iter()
                .find(|d| &d.definition.name == name)
                .ok_or("runtime model: this aggregate is not represented")?;
            if declaration.indices.len() != indices.len()
                || declaration.parameters.len() != arguments.len()
                || declaration.definition.model_origin.is_some()
            {
                return Err("runtime model: malformed struct application".into());
            }
            let complete = declaration.definition.representation
                == crate::syntax::StructRepresentation::Ordinary
                && declaration.definition.invariants.is_empty();
            if !indices.is_empty() {
                let mut field_indices = BTreeSet::new();
                for (_, ty) in &declaration.definition.fields {
                    index_variables(ty, &mut field_indices);
                }
                if !complete
                    || declaration
                        .indices
                        .iter()
                        .any(|key| field_indices.contains(key))
                {
                    return Err(
                        "runtime model: this indexed field layout is not represented".into(),
                    );
                }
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
                    snapshot_complete: complete && indices.is_empty(),
                },
                arguments.clone(),
            ))
        }
        _ => Err("runtime model: this struct type is not represented".into()),
    }
}
pub fn model_type(program: Option<&Program>, models: &Models, ty: &Ty) -> Result<Term> {
    derive::<false>(program, models, ty, &[], &[])
}

/// Enumerate concrete integer paths through structurally represented records.
/// The certificate stores only paths. Its checker resolves them against the
/// actual declaration again, including after specialization.
pub fn record_integer_fields(program: &Program, ty: &Ty) -> Vec<Vec<u32>> {
    fn visit(
        program: &Program,
        ty: &Ty,
        active: &mut Vec<String>,
        path: &mut Vec<u32>,
        result: &mut Vec<Vec<u32>>,
    ) {
        match ty {
            Ty::Int(_) | Ty::SInt(_) | Ty::TargetInt(..) if !path.is_empty() => {
                result.push(path.clone());
            }
            Ty::Named(name) | Ty::Apply(name, ..) if !active.contains(name) => {
                let Ok((record, _)) = shape(program, ty) else {
                    return;
                };
                if !record.snapshot_complete {
                    return;
                }
                active.push(name.clone());
                for (i, (_, field)) in record.fields.iter().enumerate() {
                    path.push(i as u32);
                    visit(program, field, active, path, result);
                    path.pop();
                }
                active.pop();
            }
            _ => {}
        }
    }

    let mut result = vec![];
    visit(program, ty, &mut vec![], &mut vec![], &mut result);
    result
}
/// The scalar snapshot preserves the mathematical value and checked range.
pub fn integer_snapshot(width: u32, signed: bool) -> Result<(Term, Term)> {
    if !matches!(width, 8 | 16 | 32 | 64 | 128) {
        return Err("invalid integer snapshot width".into());
    }
    let parameter = Term::Bound { index: 0 };
    let (domain, magnitude) = if signed {
        // Int.negSucc(n) represents -(n+1), so n and the positive magnitude
        // have the same upper bound, even at the least representable value.
        let identity = lam(c("Nat", &[]), parameter.clone());
        (
            c("Int", &[]),
            apps(
                c("Int.rec", &[1]),
                [
                    lam(c("Int", &[]), c("Nat", &[])),
                    identity.clone(),
                    identity,
                    parameter,
                ],
            ),
        )
    } else {
        (c("Nat", &[]), parameter)
    };
    let max = Term::Nat {
        value: crate::IntegerValue::unsigned_max(width - u32::from(signed)).to_string(),
    };
    let range = lam(domain.clone(), apps(c("Nat.le", &[]), [magnitude, max]));
    Ok((domain, range))
}

pub fn snapshot_type(program: Option<&Program>, ty: &Ty) -> Result<Term> {
    derive::<true>(program, &Models::new(), ty, &[], &[])
}

pub fn scalar_snapshot(ty: &Ty) -> Result<Term> {
    let (width, signed) = match ty {
        Ty::Bool => return Ok(c("Bool", &[])),
        Ty::Unit => return Ok(c("PUnit", &[1])),
        Ty::Int(width) => (*width, false),
        Ty::SInt(width) => (*width, true),
        Ty::TargetInt(width @ (32 | 64), signed) => (*width, *signed),
        Ty::TargetInt(..) => return Err("invalid target snapshot width".into()),
        _ => return Err("this runtime snapshot type is not represented".into()),
    };
    let (domain, range) = integer_snapshot(width, signed)?;
    Ok(apps(c("PSigma", &[1, 0]), [domain, range]))
}

fn derive<const SNAPSHOT: bool>(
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
        Ty::Named(name) | Ty::Apply(name, _, _) => {
            if active.contains(name) {
                return Err("runtime model: recursive aggregate models are not represented".into());
            }
            let p = program.ok_or("runtime model: missing declarations")?;
            let is_enum = match ty {
                Ty::Named(_) => p.enums.iter().any(|d| &d.name == name),
                _ => p.generics.enums.iter().any(|d| &d.definition.name == name),
            };
            if is_enum {
                let (mut shape, arguments) = enum_shape(p, ty)?;
                if SNAPSHOT && !shape.snapshot_complete {
                    return Err("an erased enum layout cannot determine its snapshot".into());
                }
                let args = arguments
                    .iter()
                    .map(|arg| derive::<SNAPSHOT>(program, models, arg, active, known))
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
                let variants = shape
                    .variants
                    .iter()
                    .map(|(_, fields)| {
                        fields
                            .iter()
                            .map(|ty| derive::<SNAPSHOT>(program, models, ty, &active, &known))
                            .collect::<Result<Vec<_>>>()
                    })
                    .collect::<Result<Vec<_>>>()?;
                return product_type(&[enum_payload_type(&variants)?], marker(&shape.origin)?.0);
            }
            let (mut shape, arguments) = shape(p, ty)?;
            if SNAPSHOT && !shape.snapshot_complete {
                return Err("this record declaration does not describe a complete snapshot".into());
            }
            let args = arguments
                .iter()
                .map(|arg| derive::<SNAPSHOT>(program, models, arg, active, known))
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
                .map(|(_, ty)| derive::<SNAPSHOT>(program, models, ty, &active, &known))
                .collect::<Result<Vec<_>>>()?;
            product_type(&fields, marker(&shape.origin)?.0)
        }
        ty if SNAPSHOT => scalar_snapshot(ty),
        Ty::Param(name) => models
            .get(name)
            .cloned()
            .ok_or_else(|| "runtime model: missing abstract model".into()),
        Ty::Int(_) | Ty::TargetInt(_, false) | Ty::Char => Ok(c("Nat", &[])),
        Ty::SInt(_) | Ty::TargetInt(_, true) => Ok(c("Int", &[])),
        Ty::Bool => Ok(c("Bool", &[])),
        Ty::Unit => Ok(c("PUnit", &[1])),
        _ => Err("runtime model: this runtime type is not represented".into()),
    }
}
pub fn struct_model(
    program: &Program,
    models: &Models,
    ty: &Ty,
) -> Result<(StructShape, Vec<Term>)> {
    struct_representation::<false>(program, models, ty)
}

pub fn struct_snapshot(program: &Program, ty: &Ty) -> Result<(StructShape, Vec<Term>)> {
    struct_representation::<true>(program, &Models::new(), ty)
}

fn struct_representation<const SNAPSHOT: bool>(
    program: &Program,
    models: &Models,
    ty: &Ty,
) -> Result<(StructShape, Vec<Term>)> {
    let (mut shape, arguments) = shape(program, ty)?;
    if SNAPSHOT && !shape.snapshot_complete {
        return Err("this record declaration does not describe a complete snapshot".into());
    }
    for argument in &arguments {
        shape.origin.arguments.push(derive::<SNAPSHOT>(
            Some(program),
            models,
            argument,
            &[],
            &[],
        )?);
    }
    let fields = shape
        .fields
        .iter()
        .map(|(_, ty)| derive::<SNAPSHOT>(Some(program), models, ty, &[], &[]))
        .collect::<Result<_>>()?;
    Ok((shape, fields))
}
pub fn enum_model(
    program: &Program,
    models: &Models,
    ty: &Ty,
) -> Result<(EnumShape, Vec<Vec<Term>>)> {
    enum_representation::<false>(program, models, ty)
}

pub fn enum_snapshot(program: &Program, ty: &Ty) -> Result<(EnumShape, Vec<Vec<Term>>)> {
    enum_representation::<true>(program, &Models::new(), ty)
}

fn enum_representation<const SNAPSHOT: bool>(
    program: &Program,
    models: &Models,
    ty: &Ty,
) -> Result<(EnumShape, Vec<Vec<Term>>)> {
    let (mut shape, arguments) = enum_shape(program, ty)?;
    if SNAPSHOT && !shape.snapshot_complete {
        return Err("an erased enum layout cannot determine its snapshot".into());
    }
    for argument in &arguments {
        shape.origin.arguments.push(derive::<SNAPSHOT>(
            Some(program),
            models,
            argument,
            &[],
            &[],
        )?);
    }
    let variants = shape
        .variants
        .iter()
        .map(|(_, fields)| {
            fields
                .iter()
                .map(|ty| derive::<SNAPSHOT>(Some(program), models, ty, &[], &[]))
                .collect::<Result<Vec<_>>>()
        })
        .collect::<Result<_>>()?;
    Ok((shape, variants))
}
pub fn variant_value(
    program: &Program,
    models: &Models,
    ty: &Ty,
    name: &str,
    values: &[Term],
) -> Result<Term> {
    let (shape, variants) = enum_model(program, models, ty)?;
    let index = shape
        .variants
        .iter()
        .position(|(tag, _)| tag == name)
        .ok_or("runtime model: unknown enum variant")?;
    let value = enum_payload_value(&variants, index, values)?;
    let (tail, marker) = marker(&shape.origin)?;
    product_value(&[enum_payload_type(&variants)?], tail, &[value], marker)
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
    for declaration in &program.generics.enums {
        if declaration.definition.model_origin.is_some() {
            return Err(
                "runtime model: generic templates cannot rename their model identity".into(),
            );
        }
    }
    for declaration in &program.enums {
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
    fn enum_models_distinguish_tags_with_identical_payloads() {
        let p: Program = serde_json::from_value(json!({
            "structs":[],"enums":[{"name":"Choice","variants":[["One",[{"Int":32}]],["Other",[{"Int":32}]]],
            "copy":true,"plain":true}],"perms":[],"fns":[]
        })).unwrap();
        let ty = Ty::Named("Choice".into());
        let models = Models::new();
        let model = model_type(Some(&p), &models, &ty).unwrap();
        let one =
            variant_value(&p, &models, &ty, "One", &[Term::Nat { value: "7".into() }]).unwrap();
        let other = variant_value(
            &p,
            &models,
            &ty,
            "Other",
            &[Term::Nat { value: "7".into() }],
        )
        .unwrap();
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        env.check(one.clone(), model.clone()).unwrap();
        env.check(other.clone(), model.clone()).unwrap();
        let proof = apps(c("Eq.refl", &[1]), [model.clone(), one.clone()]);
        env.check(
            proof.clone(),
            apps(c("Eq", &[1]), [model.clone(), one.clone(), one.clone()]),
        )
        .unwrap();
        assert!(
            env.check(proof, apps(c("Eq", &[1]), [model, one, other]))
                .is_err()
        );
    }
    #[test]
    fn unused_enum_model_metadata_still_requires_closed_types() {
        for (argument, accepted) in [
            (c("Nat", &[]), true),
            (c("False", &[]), false),
            (Term::Bound { index: 0 }, false),
            (Term::Nat { value: "7".into() }, false),
        ] {
            let p: Program = serde_json::from_value(json!({
                "structs":[],"enums":[{"name":"Empty","variants":[["Only",[]]],"copy":false,"plain":false,
                "model_origin":{"name":"Origin","arguments":[argument]}}],"perms":[],"fns":[]
            })).unwrap();
            assert_eq!(
                crate::check_program(&p).is_ok(),
                accepted,
                "unused enum metadata {argument:?}"
            );
            let mut template = p.clone();
            template.generics.enums.push(crate::GenericEnumDecl {
                parameters: vec![],
                indices: vec![],
                bounds: vec![],
                linear: false,
                definition: template.enums.remove(0),
            });
            assert!(
                crate::check_program(&template).is_err(),
                "generic enum template may not override model origin"
            );
        }
    }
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

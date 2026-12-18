//! Models derived from actual runtime declarations. Nominal markers and phantom
//! arguments are ordinary checked terms; no axiom or runtime storage is added.
use crate::proof_kernel::Term;
use num_bigint::BigUint;
use serde::{Deserialize, Serialize};

/// The declaration a model stands for, with its checked arguments: the
/// nominal marker of a runtime type's model.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ModelOrigin {
    pub name: String,
    #[serde(default)]
    pub arguments: Vec<Term>,
}

type Result<T> = std::result::Result<T, String>;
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
        value: (u128::MAX >> (128 - (width - u32::from(signed)))).to_string(),
    };
    let range = lam(domain.clone(), apps(c("Nat.le", &[]), [magnitude, max]));
    Ok((domain, range))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proof_kernel::CheckedLogicEnv;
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

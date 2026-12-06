//! Models derived from actual runtime declarations. Nominal markers and phantom
//! arguments are ordinary checked terms; no axiom or runtime storage is added.
use crate::generics::substitute::Substitution;
use crate::proof_kernel::{CheckedLogicEnv, Term};
use crate::{EnumRangeField, ModelOrigin, Program, Ty};
use num_bigint::BigUint;
use std::collections::HashMap;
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
fn project_pair(name: &str, fields: &[Term], tail: &Term, value: Term) -> Result<Term> {
    let (first, rest) = fields.split_first().ok_or("runtime model: unknown field")?;
    let family = lam(
        first.clone(),
        shift(&product_type(rest, tail.clone())?, 1, 0)?,
    );
    Ok(apps(c(name, &[1, 1]), [first.clone(), family, value]))
}

pub(crate) fn suffix(fields: &[Term], tail: &Term, mut value: Term, count: usize) -> Result<Term> {
    if count > fields.len() {
        return Err("runtime model: unknown field suffix".into());
    }
    for i in 0..count {
        value = project_pair("PSigma.snd", &fields[i..], tail, value)?;
    }
    Ok(value)
}

pub fn project(fields: &[Term], tail: &Term, value: Term, index: usize) -> Result<Term> {
    let rest = fields.get(index..).ok_or("runtime model: unknown field")?;
    project_pair(
        "PSigma.fst",
        rest,
        tail,
        suffix(fields, tail, value, index)?,
    )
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
                    snapshot_complete: declaration.definition.representation
                        == crate::syntax::StructRepresentation::Ordinary
                        && declaration.definition.invariants.is_empty(),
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

pub fn snapshot_field_type(program: &Program, ty: &Ty, field: u32) -> Result<Ty> {
    // A specialized record has a model origin but still has the declared
    // physical field types. This selects one field for a private binder.
    let (record, _) = shape(program, ty)?;
    record
        .fields
        .into_iter()
        .nth(field as usize)
        .map(|(_, ty)| ty)
        .ok_or_else(|| "unknown entry snapshot field".into())
}

pub fn snapshot_payload_type(program: &Program, ty: &Ty, variant: u32, field: u32) -> Result<Ty> {
    let (shape, _) = enum_shape(program, ty)?;
    let (_, fields) = shape
        .variants
        .into_iter()
        .nth(variant as usize)
        .ok_or("unknown entry snapshot variant")?;
    fields
        .into_iter()
        .nth(field as usize)
        .ok_or_else(|| "unknown entry snapshot payload field".into())
}

fn visit_record_leaves(
    program: &Program,
    ty: &Ty,
    active: &mut Vec<String>,
    path: &mut Vec<u32>,
    leaf: &mut impl FnMut(&Ty, &[u32]),
) {
    let (Ty::Named(name) | Ty::Apply(name, ..)) = ty else {
        leaf(ty, path);
        return;
    };
    if active.contains(name) {
        return;
    }
    let Ok((record, _)) = shape(program, ty) else {
        return;
    };
    if !record.snapshot_complete {
        return;
    }
    active.push(name.clone());
    for (index, (_, field)) in record.fields.iter().enumerate() {
        path.push(index as u32);
        visit_record_leaves(program, field, active, path, leaf);
        path.pop();
    }
    active.pop();
}

/// Select abstract type parameters behind transparent record fields. Enum
/// payloads depend on the active tag and need separate evidence.
pub fn record_parameter_fields(program: &Program, ty: &Ty) -> Vec<(Vec<u32>, String)> {
    let mut fields = vec![];
    visit_record_leaves(program, ty, &mut vec![], &mut vec![], &mut |ty, path| {
        if let Ty::Param(name) = ty {
            fields.push((path.to_vec(), name.clone()));
        }
    });
    fields
}

pub fn enum_parameter_fields(program: &Program, ty: &Ty) -> Vec<(u32, Vec<u32>, String)> {
    let Ok((shape, _)) = enum_shape(program, ty) else {
        return vec![];
    };
    if !shape.snapshot_complete {
        return vec![];
    }
    let mut fields = vec![];
    for (variant, (_, payload)) in shape.variants.iter().enumerate() {
        for (index, field) in payload.iter().enumerate() {
            let mut path = vec![index as u32];
            visit_record_leaves(program, field, &mut vec![], &mut path, &mut |ty, path| {
                if let Ty::Param(name) = ty {
                    fields.push((variant as u32, path.to_vec(), name.clone()));
                }
            });
        }
    }
    fields
}

/// Enumerate concrete integer paths through structurally represented records.
/// The certificate stores only paths. Its checker resolves them against the
/// actual declaration again, including after specialization.
pub fn record_integer_fields(program: &Program, ty: &Ty) -> Vec<Vec<u32>> {
    let mut fields = vec![];
    visit_record_leaves(program, ty, &mut vec![], &mut vec![], &mut |ty, path| {
        if !path.is_empty() && matches!(ty, Ty::Int(_) | Ty::SInt(_) | Ty::TargetInt(..)) {
            fields.push(path.to_vec());
        }
    });
    fields
}
fn integer_range(ty: &Ty, value: Term) -> Result<Term> {
    let (width, signed) = match ty {
        Ty::Int(w) => (*w, false),
        Ty::SInt(w) => (*w, true),
        Ty::TargetInt(w @ (32 | 64), signed) => (*w, *signed),
        Ty::TargetInt(..) => return Err("invalid target snapshot width".into()),
        _ => return Err("typed postcondition: entry range requires a concrete integer".into()),
    };
    let (_, range) = integer_snapshot(width, signed)?;
    Ok(app(range, value))
}

/// Derive the physical integer range of a scalar or a selected record field.
pub fn integer_range_at_path(
    program: Option<&crate::Program>,
    models: &Models,
    ty: &Ty,
    mut value: Term,
    path: &[u32],
) -> Result<Term> {
    let mut projected_type;
    let mut ty = ty;
    for field in path {
        let p = program.ok_or("typed postcondition: an entry range field needs a declaration")?;
        let (record, types) = struct_model(p, models, ty)?;
        let field = *field as usize;
        projected_type = record
            .fields
            .into_iter()
            .nth(field)
            .ok_or("typed postcondition: unknown entry range field")?
            .1;
        ty = &projected_type;
        value = project(&types, &marker(&record.origin)?.0, value, field)?;
    }
    integer_range(ty, value)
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
    snapshot_type_in(program, &Models::new(), ty)
}

/// The supplied carriers belong to snapshot parameters of a pure logical
/// telescope. They are independent of the runtime model parameters.
pub fn snapshot_type_in(program: Option<&Program>, snapshots: &Models, ty: &Ty) -> Result<Term> {
    derive::<true>(program, snapshots, ty, &[], &[])
}

fn scalar_snapshot(ty: &Ty) -> Result<Term> {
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
        Ty::Param(name) => models.get(name).cloned().ok_or_else(|| {
            if SNAPSHOT {
                "runtime model: missing abstract snapshot".into()
            } else {
                "runtime model: missing abstract model".into()
            }
        }),
        ty if SNAPSHOT => scalar_snapshot(ty),
        Ty::Int(_) | Ty::TargetInt(_, false) | Ty::Char => Ok(c("Nat", &[])),
        Ty::SInt(_) | Ty::TargetInt(_, true) => Ok(c("Int", &[])),
        Ty::Bool => Ok(c("Bool", &[])),
        Ty::Unit | Ty::FnPtr(..) | Ty::ExternFn(..) => Ok(c("PUnit", &[1])),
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
    struct_snapshot_in(program, &Models::new(), ty)
}

pub fn struct_snapshot_in(
    program: &Program,
    snapshots: &Models,
    ty: &Ty,
) -> Result<(StructShape, Vec<Term>)> {
    struct_representation::<true>(program, snapshots, ty)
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
    enum_snapshot_in(program, &Models::new(), ty)
}

pub fn enum_snapshot_in(
    program: &Program,
    snapshots: &Models,
    ty: &Ty,
) -> Result<(EnumShape, Vec<Vec<Term>>)> {
    enum_representation::<true>(program, snapshots, ty)
}

/// Collect integer paths in each variant, in declaration order. Specialization
/// keeps the paths selected for the declaration's original physical types.
pub fn enum_integer_fields(program: &Program, ty: &Ty) -> Option<Vec<Vec<EnumRangeField>>> {
    let (shape, _) = enum_shape(program, ty).ok()?;
    if !shape.snapshot_complete {
        return None;
    }
    let positions: Vec<Vec<EnumRangeField>> = shape
        .variants
        .iter()
        .map(|(_, fields)| {
            let mut positions = Vec::new();
            for (i, field) in fields.iter().enumerate() {
                let i = i as u32;
                match field {
                    Ty::Int(_) | Ty::SInt(_) | Ty::TargetInt(..) => {
                        positions.push(EnumRangeField::Direct(i));
                    }
                    Ty::Named(_) | Ty::Apply(..) => {
                        positions.extend(record_integer_fields(program, field).into_iter().map(
                            |path| EnumRangeField::Nested(std::iter::once(i).chain(path).collect()),
                        ));
                    }
                    _ => {}
                }
            }
            positions
        })
        .collect();
    positions
        .iter()
        .any(|variant| !variant.is_empty())
        .then_some(positions)
}

/// Select the physical range proposition for the actual modeled constructor.
pub fn enum_range(
    p: &Program,
    models: &Models,
    ty: &Ty,
    root: Term,
    positions: &[Vec<EnumRangeField>],
) -> Result<Term> {
    let (shape, variants) = enum_model(p, models, ty)?;
    let handlers = enum_range_handlers(p, models, &shape, &variants, positions)?;
    let payload_type = enum_payload_type(&variants)?;
    let payload = project(
        std::slice::from_ref(&payload_type),
        &marker(&shape.origin)?.0,
        root,
        0,
    )?;
    enum_payload_range(&variants, &handlers, payload)
}

/// Build one range predicate per modeled variant.
pub fn enum_range_handlers(
    p: &Program,
    models: &Models,
    shape: &EnumShape,
    variants: &[Vec<Term>],
    positions: &[Vec<EnumRangeField>],
) -> Result<Vec<Term>> {
    if positions.len() != variants.len() || positions.iter().all(Vec::is_empty) {
        return Err("typed postcondition: entry range requires positions for every variant".into());
    }
    shape
        .variants
        .iter()
        .zip(variants)
        .zip(positions)
        .map(|(((_, fields), domains), indices)| -> Result<Term> {
            if indices
                .windows(2)
                .any(|pair| pair[0].path() >= pair[1].path())
            {
                return Err(
                    "typed postcondition: entry range positions must be strictly increasing".into(),
                );
            }
            let payload_models = indices
                .iter()
                .any(|field| matches!(field, EnumRangeField::Nested(_)))
                .then(|| {
                    models
                        .iter()
                        .map(|(name, term)| {
                            Ok((name.clone(), shift(term, domains.len() as u32, 0)?))
                        })
                        .collect::<Result<Models>>()
                })
                .transpose()?;
            let facts = indices.iter().map(|field| {
                let (i, path) = match field {
                    EnumRangeField::Direct(i) => (*i, [].as_slice()),
                    EnumRangeField::Nested(positions) => match positions.as_slice() {
                        [i, rest @ ..] if !rest.is_empty() => (*i, rest),
                        _ => {
                            return Err(
                                "typed postcondition: nested entry range needs a record field"
                                    .into(),
                            );
                        }
                    },
                };
                let ty = fields
                    .get(i as usize)
                    .ok_or("typed postcondition: unknown entry range payload")?;
                let index = (domains.len() - 1 - i as usize) as u32;
                integer_range_at_path(
                    Some(p),
                    payload_models.as_ref().unwrap_or(models),
                    ty,
                    Term::Bound { index },
                    path,
                )
            });
            let body = conjoin_ranges(facts)?.unwrap_or_else(|| c("True", &[]));
            domains
                .iter()
                .enumerate()
                .rev()
                .try_fold(body, |body, (i, domain)| {
                    Ok(lam(shift(domain, i as u32, 0)?, body))
                })
        })
        .collect()
}

/// Form the range proposition for a payload under the model's discriminator.
pub fn enum_payload_range(
    variants: &[Vec<Term>],
    handlers: &[Term],
    payload: Term,
) -> Result<Term> {
    enum_elimination::eliminate(
        1,
        variants,
        &lam(enum_payload_type(variants)?, Term::Sort { level: 0 }),
        handlers,
        payload,
    )
}

pub(crate) fn conjoin_ranges(
    mut facts: impl Iterator<Item = Result<Term>>,
) -> Result<Option<Term>> {
    let Some(first) = facts.next().transpose()? else {
        return Ok(None);
    };
    facts
        .try_fold(first, |prior, fact| Ok(apps(c("And", &[]), [prior, fact?])))
        .map(Some)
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

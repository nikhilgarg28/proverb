//! Models derived from actual runtime declarations. Nominal markers and phantom
//! arguments are ordinary checked terms; no axiom or runtime storage is added.
//!
//! The terms are kernel terms in a store, where equal parts are one node. A
//! pair names its first type twice, so written as a tree a snapshot type at
//! least doubles with each level of nesting; in the store it does not.
use crate::chapter13::terms::{Terms, TmId as Tm, View, map_free, mk, shift, shift_at};
use crate::proof_kernel::Term;
use num_bigint::BigUint;
use proverb_store::terms::Store;
use std::cmp::Ordering;

/// The declaration a model stands for, with its checked arguments: the
/// nominal marker of a runtime type's model.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModelOrigin {
    pub name: String,
    pub arguments: Vec<Tm>,
}

type Result<T> = std::result::Result<T, String>;

/// The marker's type and its one value.
pub fn marker(st: &mut Store, origin: &ModelOrigin) -> (Tm, Tm) {
    let bytes: Vec<_> = std::iter::once(1).chain(origin.name.bytes()).collect();
    let identity = mk::nat(st, BigUint::from_bytes_be(&bytes));
    let (eq, nat) = (mk::c(st, "Eq", &[1]), mk::c(st, "Nat", &[]));
    let tag = mk::apps(st, eq, [nat, identity, identity]);
    let mut domains = vec![tag];
    for (i, t) in origin.arguments.iter().enumerate() {
        domains.push(shift(st, *t, i as u32 + 1));
    }
    let mut ty = mk::c(st, "PUnit", &[1]);
    let mut value = mk::c(st, "PUnit.unit", &[1]);
    for domain in domains.into_iter().rev() {
        ty = mk::pi(st, domain, ty);
        value = mk::lam(st, domain, value);
    }
    (ty, value)
}

/// The marker at the end of a telescope is in Type 0.
fn telescope_pair(
    st: &mut Store,
    head: &str,
    u: u32,
    rest: &[(Tm, u32)],
    args: impl IntoIterator<Item = Tm>,
) -> Tm {
    let v = rest.iter().fold(1, |v, &(_, w)| {
        st.level_max(v, w).expect("interned field levels")
    });
    let f = mk::c(st, head, &[u, v]);
    mk::apps(st, f, args)
}

/// `head` at universe levels `[u, 1]`, applied: `PSigma`, its constructor
/// or a projection.
fn pair(st: &mut Store, head: &str, u: u32, args: impl IntoIterator<Item = Tm>) -> Tm {
    let f = mk::c(st, head, &[u, 1]);
    mk::apps(st, f, args)
}

pub fn product_type(st: &mut Store, fields: &[Tm], tail: Tm) -> Tm {
    fields.iter().rev().fold(tail, |rest, &field| {
        let rest = shift(st, rest, 1);
        let family = mk::lam(st, field, rest);
        pair(st, "PSigma", 1, [field, family])
    })
}

pub fn product_value(
    st: &mut Store,
    fields: &[Tm],
    tail_type: Tm,
    values: &[Tm],
    tail: Tm,
) -> Result<Tm> {
    let families = families(st, fields, tail_type);
    product_value_at(st, fields, &families, values, tail)
}

/// The family of each pair of the product `fields` then `tail`, field by
/// field: entry `k` is `fun x: fields[k] => product of fields[k+1..]`, so
/// that the product from `k` is `PSigma fields[k] family[k]`. Built once,
/// from the last field, so a projection costs no rebuilt products.
pub fn families(st: &mut Store, fields: &[Tm], tail: Tm) -> Vec<Tm> {
    let mut out = Vec::with_capacity(fields.len());
    let mut rest = tail;
    for &field in fields.iter().rev() {
        let under = shift(st, rest, 1);
        let family = mk::lam(st, field, under);
        rest = pair(st, "PSigma", 1, [field, family]);
        out.push(family);
    }
    out.reverse();
    out
}

/// [`product_value`] with the product's [`families`] built already.
pub fn product_value_at(
    st: &mut Store,
    fields: &[Tm],
    families: &[Tm],
    values: &[Tm],
    tail: Tm,
) -> Result<Tm> {
    if fields.len() != values.len() || families.len() != fields.len() {
        return Err("runtime model: wrong constructor field arity".into());
    }
    let mut result = tail;
    for ((&field, &family), &value) in fields.iter().zip(families).zip(values).rev() {
        result = pair(st, "PSigma.mk", 1, [field, family, value, result]);
    }
    Ok(result)
}

pub fn project(st: &mut Store, fields: &[Tm], tail: Tm, value: Tm, index: usize) -> Result<Tm> {
    let families = families(st, fields, tail);
    project_at(st, fields, &families, value, index)
}

/// [`project`] with the product's [`families`] built already.
pub fn project_at(
    st: &mut Store,
    fields: &[Tm],
    families: &[Tm],
    value: Tm,
    index: usize,
) -> Result<Tm> {
    if index >= fields.len() || families.len() != fields.len() {
        return Err("runtime model: unknown field".into());
    }
    let mut value = value;
    for i in 0..index {
        value = pair(st, "PSigma.snd", 1, [fields[i], families[i], value]);
    }
    Ok(pair(
        st,
        "PSigma.fst",
        1,
        [fields[index], families[index], value],
    ))
}

/// `term` with the variable `j` binders out replaced by `value`, written
/// outside the term, and the variables beyond it moved one binder in.
pub(crate) fn instantiate_at(st: &mut Store, j: u32, value: Tm, term: Tm) -> Tm {
    map_free(st, term, 0, &mut |st, i, d| match i.cmp(&j) {
        Ordering::Less => mk::bound(st, i + d),
        Ordering::Equal => shift(st, value, d + j),
        Ordering::Greater => mk::bound(st, i + d - 1),
    })
}

// A record's snapshot type is a dependent product: each field's type is
// written under the binders of the fields before it, and is in `Sort u`,
// `u` being the level of the field, zero for proofs. A product whose types
// mention no earlier field and are all in `Type` is the one
// `product_type` builds.

pub fn telescope_type(st: &mut Store, fields: &[(Tm, u32)], tail: Tm) -> Tm {
    let Some((&(first, u), rest)) = fields.split_first() else {
        return tail;
    };
    let family = telescope_family(st, first, rest, tail);
    telescope_pair(st, "PSigma", u, rest, [first, family])
}

/// `fun x: first => product of rest`.
fn telescope_family(st: &mut Store, first: Tm, rest: &[(Tm, u32)], tail: Tm) -> Tm {
    let tail = shift(st, tail, 1);
    let body = telescope_type(st, rest, tail);
    mk::lam(st, first, body)
}

pub fn telescope_value(
    st: &mut Store,
    fields: &[(Tm, u32)],
    tail_type: Tm,
    values: &[Tm],
    tail: Tm,
) -> Result<Tm> {
    match (fields.split_first(), values.split_first()) {
        (None, None) => Ok(tail),
        (Some((&(first, u), rest)), Some((&value, values))) => {
            let family = telescope_family(st, first, rest, tail_type);
            // the fields after the first, with the first's binder replaced
            // by `value`: the `j`th of them is under `j + 1` binders
            let rest: Vec<_> = rest
                .iter()
                .enumerate()
                .map(|(j, &(t, u))| (instantiate_at(st, j as u32, value, t), u))
                .collect();
            let more = telescope_value(st, &rest, tail_type, values, tail)?;
            Ok(telescope_pair(
                st,
                "PSigma.mk",
                u,
                &rest,
                [first, family, value, more],
            ))
        }
        _ => Err("runtime model: wrong constructor field arity".into()),
    }
}

pub fn telescope_project(
    st: &mut Store,
    fields: &[(Tm, u32)],
    tail: Tm,
    value: Tm,
    index: usize,
) -> Result<Tm> {
    // A later field's projection names the value at each step before it,
    // and each step's types name the earlier steps' first projections: a
    // value that is itself a projection would be copied into the term
    // that many times over, so a large one is bound once by a `let`.
    if index > 0
        && !matches!(
            st.tm_view(value),
            View::Bound { .. } | View::Local { .. } | View::Const { .. }
        )
    {
        let fields_in: Vec<_> = fields
            .iter()
            .enumerate()
            .map(|(j, &(t, u))| (shift_at(st, t, 1, j as u32), u))
            .collect();
        let tail_in = shift(st, tail, 1);
        let bound = mk::bound(st, 0);
        let body = telescope_project(st, &fields_in, tail_in, bound, index)?;
        let ty = telescope_type(st, fields, tail);
        return Ok(mk::let_e(st, ty, value, body));
    }
    let Some((&(first, u), rest)) = fields.split_first() else {
        return Err("runtime model: unknown field".into());
    };
    let family = telescope_family(st, first, rest, tail);
    let fst = telescope_pair(st, "PSigma.fst", u, rest, [first, family, value]);
    if index == 0 {
        return Ok(fst);
    }
    // The first projection, which the later fields' types name, bound
    // once: the later fields' types are under its binder already.
    let snd = telescope_pair(st, "PSigma.snd", u, rest, [first, family, value]);
    let (tail, snd) = (shift(st, tail, 1), shift(st, snd, 1));
    let body = telescope_project(st, rest, tail, snd, index - 1)?;
    Ok(mk::let_e(st, first, fst, body))
}

fn enum_family(st: &mut Store, first: Tm, rest: Tm) -> Tm {
    let bool = mk::c(st, "Bool", &[]);
    let level = mk::sort(st, 1);
    let motive = mk::lam(st, bool, level);
    let (first, rest) = (shift(st, first, 1), shift(st, rest, 1));
    let (rec, tag) = (mk::c(st, "Bool.rec", &[2]), mk::bound(st, 0));
    let body = mk::apps(st, rec, [motive, first, rest, tag]);
    mk::lam(st, bool, body)
}

/// `False` and `fun _: False => PUnit`: the pair no variant is left in.
fn no_variant(st: &mut Store) -> [Tm; 2] {
    let (no, unit) = (mk::c(st, "False", &[]), mk::c(st, "PUnit", &[1]));
    [no, mk::lam(st, no, unit)]
}

/// What the nested pairs of an enum's payload are made of
/// ([`enum_types`]).
pub struct EnumTypes {
    /// The types of each variant's fields.
    variants: Vec<Vec<Tm>>,
    /// For each variant, the product of its fields, and the family that
    /// takes a tag to that product or to `rest` after the variant.
    parts: Vec<(Tm, Tm)>,
    /// For each variant, the payloads of it and those after it; last, the
    /// type of no payload.
    rest: Vec<Tm>,
}

impl EnumTypes {
    /// The type of the enum's payloads.
    pub fn payload(&self) -> Tm {
        self.rest[0]
    }

    /// Every term it holds.
    pub fn terms(&self) -> impl Iterator<Item = &Tm> {
        let parts = self
            .parts
            .iter()
            .flat_map(|(fields, family)| [fields, family]);
        self.variants
            .iter()
            .flatten()
            .chain(parts)
            .chain(&self.rest)
    }
}

/// The types that the payloads of an enum are built from, from the last
/// variant to the first, each once.
pub fn enum_types(st: &mut Store, variants: Vec<Vec<Tm>>) -> EnumTypes {
    let none = no_variant(st);
    let mut rest = vec![pair(st, "PSigma", 0, none)];
    let mut parts = Vec::with_capacity(variants.len());
    let (bool, unit) = (mk::c(st, "Bool", &[]), mk::c(st, "PUnit", &[1]));
    for fields in variants.iter().rev() {
        let first = product_type(st, fields, unit);
        let tags = enum_family(st, first, rest[rest.len() - 1]);
        parts.push((first, tags));
        rest.push(pair(st, "PSigma", 1, [bool, tags]));
    }
    parts.reverse();
    rest.reverse();
    EnumTypes {
        variants,
        parts,
        rest,
    }
}

/// The payload of variant `index` made of `values`.
pub fn enum_payload_value(
    st: &mut Store,
    types: &EnumTypes,
    index: usize,
    values: &[Tm],
) -> Result<Tm> {
    let fields = (types.variants.get(index)).ok_or("enum model: unknown variant")?;
    let (bool, unit) = (mk::c(st, "Bool", &[]), mk::c(st, "PUnit", &[1]));
    let end = mk::c(st, "PUnit.unit", &[1]);
    let mut value = product_value(st, fields, unit, values, end)?;
    // a pair for each variant up to this one
    let mk = pair(st, "PSigma.mk", 1, [bool]);
    let mut tag = mk::c(st, "Bool.false", &[]);
    let before = mk::c(st, "Bool.true", &[]);
    for &(_, tags) in types.parts[..=index].iter().rev() {
        value = mk::apps(st, mk, [tags, tag, value]);
        tag = before;
    }
    Ok(value)
}

/// The arm applied to the components of `payload`, a value of the product
/// of `fields`.
fn apply_fields(st: &mut Store, fields: &[Tm], arm: Tm, payload: Tm) -> Result<Tm> {
    let unit = mk::c(st, "PUnit", &[1]);
    let families = families(st, fields, unit);
    let mut out = arm;
    for i in 0..fields.len() {
        let part = project_at(st, fields, &families, payload, i)?;
        out = mk::app(st, out, part);
    }
    Ok(out)
}

/// Case analysis of the enum payload `value` into `family`, a function of
/// the payloads to types of `Sort level` (`EnumModel.cases`): each arm, in
/// variant order, is a function of its variant's components to `family`
/// at the payload made of them, and the whole is of type `family value`.
/// The tag is eliminated with `Bool.rec` at the motive
/// `b ↦ (p : family_b) → family ⟨b, p⟩`; an arm's type agrees with its
/// case's by the eta rules of pairs and of the unit.
pub fn enum_cases(
    st: &mut Store,
    types: &EnumTypes,
    family: Tm,
    level: u32,
    arms: &[Tm],
    value: Tm,
) -> Result<Tm> {
    if types.variants.len() != arms.len() {
        return Err("enum cases: the arms and the variants differ in number".into());
    }
    let cases = Cases { types, arms, level };
    enum_cases_from(st, &cases, 0, family, value)
}

/// The parts of a case analysis that stay the same from one variant to the
/// next ([`enum_cases`]).
struct Cases<'a> {
    types: &'a EnumTypes,
    arms: &'a [Tm],
    level: u32,
}

/// The cases from variant `n` on, under the binder of the payload of each
/// variant before it: `family` and `value` are read here, and what `cases`
/// holds was built outside those `n` binders.
fn enum_cases_from(st: &mut Store, cases: &Cases, n: usize, family: Tm, value: Tm) -> Result<Tm> {
    let Some(fields) = cases.types.variants.get(n) else {
        let [no, none] = no_variant(st);
        let at = mk::app(st, family, value);
        let absurd = pair(st, "PSigma.fst", 0, [no, none, value]);
        let elim = mk::c(st, "False.elim", &[cases.level]);
        return Ok(mk::apps(st, elim, [at, absurd]));
    };
    let depth = u32::try_from(n).expect("fewer variants than binders");
    let bool = mk::c(st, "Bool", &[]);
    let (first, tags) = cases.types.parts[n];
    let (first, tags) = (shift(st, first, depth), shift(st, tags, depth));
    let rest_ty = shift(st, cases.types.rest[n + 1], depth);
    let fst = pair(st, "PSigma.fst", 1, [bool, tags, value]);
    let snd = pair(st, "PSigma.snd", 1, [bool, tags, value]);
    let (near, far) = (mk::bound(st, 0), mk::bound(st, 1));
    // `family ⟨b, p⟩` under `k` more binders
    let at_pair = |st: &mut Store, b: Tm, p: Tm, k: u32| {
        let tags = shift(st, tags, k);
        let made = pair(st, "PSigma.mk", 1, [bool, tags, b, p]);
        let family = shift(st, family, k);
        mk::app(st, family, made)
    };
    let motive = {
        let to = at_pair(st, far, near, 2);
        let tags = shift(st, tags, 1);
        let payload = mk::app(st, tags, near);
        let body = mk::pi(st, payload, to);
        mk::lam(st, bool, body)
    };
    // Under the arm's binder the payload types, which may name outer
    // binders, are shifted with everything else.
    let on_first = {
        let fields: Vec<_> = fields.iter().map(|t| shift(st, *t, depth + 1)).collect();
        let arm = shift(st, cases.arms[n], depth + 1);
        let body = apply_fields(st, &fields, arm, near)?;
        mk::lam(st, first, body)
    };
    // the rest at `fun w => family ⟨true, w⟩`
    let on_rest = {
        let yes = mk::c(st, "Bool.true", &[]);
        let body = at_pair(st, yes, near, 1);
        let rest_family = mk::lam(st, rest_ty, body);
        let rest_family = shift(st, rest_family, 1);
        let body = enum_cases_from(st, cases, n + 1, rest_family, near)?;
        mk::lam(st, rest_ty, body)
    };
    let rec = mk::c(st, "Bool.rec", &[cases.level]);
    Ok(mk::apps(st, rec, [motive, on_first, on_rest, fst, snd]))
}

/// The common domain of an integer snapshot and its named range
/// predicate. Callers using the predicate do not need its body.
pub(crate) fn integer_domain(width: u32, signed: bool) -> Result<&'static str> {
    if !matches!(width, 8 | 16 | 32 | 64 | 128) {
        return Err("invalid integer snapshot width".into());
    }
    Ok(if signed { "Int" } else { "Nat" })
}

/// The scalar snapshot preserves the mathematical value and checked range.
pub fn integer_snapshot(width: u32, signed: bool) -> Result<(Term, Term)> {
    let c = |name: &str, levels: &[u32]| Term::Constant {
        name: name.into(),
        levels: levels.iter().copied().map(Into::into).collect(),
    };
    let apps = |f: Term, args: Vec<Term>| {
        args.into_iter().fold(f, |f, a| Term::App {
            r#fn: Box::new(f),
            arg: Box::new(a),
        })
    };
    let lam = |domain: Term, body: Term| Term::Lam {
        domain: Box::new(domain),
        body: Box::new(body),
    };
    let domain = c(integer_domain(width, signed)?, &[]);
    let parameter = Term::Bound { index: 0 };
    let magnitude = if signed {
        // Int.negSucc(n) represents -(n+1), so n and the positive magnitude
        // have the same upper bound, even at the least representable value.
        let identity = lam(c("Nat", &[]), parameter.clone());
        apps(
            c("Int.rec", &[1]),
            vec![
                lam(domain.clone(), c("Nat", &[])),
                identity.clone(),
                identity,
                parameter,
            ],
        )
    } else {
        parameter
    };
    let max = Term::Nat {
        value: (u128::MAX >> (128 - (width - u32::from(signed)))).to_string(),
    };
    let range = lam(domain.clone(), apps(c("Nat.le", &[]), vec![magnitude, max]));
    Ok((domain, range))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proof_kernel::CheckedLogicEnv;
    #[test]
    fn a_later_field_can_raise_the_level_of_a_snapshot() {
        let st = &mut Store::new();
        let nat = mk::c(st, "Nat", &[]);
        let universe = mk::sort(st, 1);
        let zero = mk::nat(st, 0u32);
        let tail = mk::c(st, "PUnit", &[1]);
        let unit = mk::c(st, "PUnit.unit", &[1]);
        let fields = [(nat, 1), (universe, 2)];
        let ty = telescope_type(st, &fields, tail);
        let value = telescope_value(st, &fields, tail, &[zero, nat], unit).unwrap();
        let first = telescope_project(st, &fields, tail, value, 0).unwrap();
        let second = telescope_project(st, &fields, tail, value, 1).unwrap();
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        env.with_store(st, |env| {
            for (x, t) in [(value, ty), (first, nat), (second, universe)] {
                let x = env.take_here(|_| Ok(x.0))?;
                let t = env.take_here(|_| Ok(t.0))?;
                env.check_ids_here(x, t)?;
            }
            Ok::<(), String>(())
        })
        .unwrap();
    }

    #[test]
    fn declaration_names_and_phantom_models_are_not_definitional_equalities() {
        let st = &mut Store::new();
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        let (nat, bool) = (mk::c(st, "Nat", &[]), mk::c(st, "Bool", &[]));
        let origin = ModelOrigin {
            name: "Pair".into(),
            arguments: vec![nat],
        };
        let (a, value) = marker(st, &origin);
        let mut check = |st: &mut Store, ty: Tm| {
            env.with_store(st, |env| {
                let (value, ty) = (
                    env.take_here(|_| Ok(value.0))?,
                    env.take_here(|_| Ok(ty.0))?,
                );
                env.check_ids_here(value, ty)
            })
        };
        check(st, a).unwrap();
        for other in [
            ModelOrigin {
                name: "Other".into(),
                ..origin.clone()
            },
            ModelOrigin {
                arguments: vec![bool],
                ..origin
            },
        ] {
            let (b, _) = marker(st, &other);
            assert!(check(st, b).is_err());
        }
    }
}

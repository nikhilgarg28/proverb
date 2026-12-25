//! Models derived from actual runtime declarations. Nominal markers and phantom
//! arguments are ordinary checked terms; no axiom or runtime storage is added.
//!
//! The terms are built in the store the proof kernel reads them from
//! ([`Build`]), where a type repeated at each field of a product is one node.
use crate::chapter13::kernel::{kapps, kc};
use crate::proof_kernel::Term;
use num_bigint::BigUint;
use proverb_store::fx::FxMap;
use proverb_store::terms::{Id, Store, View};

/// The declaration a model stands for, with its checked arguments: the
/// nominal marker of a runtime type's model.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModelOrigin {
    pub name: String,
    pub arguments: Vec<Id>,
}

type Result<T> = std::result::Result<T, String>;

/// How a term is moved: what each of its loose variables becomes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Move {
    /// Under this many more binders.
    In(u32),
    /// Outside this many binders, none of which the term may mention.
    Out(u32),
    /// The variable this many binders out is replaced by a term written
    /// outside the term, and the variables beyond it are one binder closer.
    Put(u32, Id),
}

/// What moved terms became, by the term, the move and how many binders of
/// the term being moved are above it. Good for one store.
#[derive(Debug, Default)]
pub struct Moved(FxMap<(Id, Move, u32), Id>);

/// Builds kernel terms in a store.
pub struct Build<'a> {
    pub st: &'a mut Store,
    pub moved: &'a mut Moved,
}

const OVERFLOW: &str = "runtime model: binder overflow";

impl Build<'_> {
    pub fn c(&mut self, name: &str, levels: &[u32]) -> Id {
        self.st.constant(name, levels)
    }
    pub fn apps(&mut self, f: Id, args: impl IntoIterator<Item = Id>) -> Id {
        args.into_iter().fold(f, |f, a| self.st.app(f, a))
    }
    /// The constant `name` applied to `args`.
    pub fn call(&mut self, name: &str, levels: &[u32], args: impl IntoIterator<Item = Id>) -> Id {
        let f = self.c(name, levels);
        self.apps(f, args)
    }

    /// `term` with its loose variables from `depth` on `count` binders
    /// further out.
    pub fn shift(&mut self, term: Id, count: u32, depth: u32) -> Result<Id> {
        match count {
            0 => Ok(term),
            _ => self.moved(term, Move::In(count), depth),
        }
    }
    fn shift_all(&mut self, terms: &[Id], count: u32) -> Result<Vec<Id>> {
        terms.iter().map(|&t| self.shift(t, count, 0)).collect()
    }
    /// `term` with the `count` binders at `depth` taken away: a reference to
    /// one of them is an error, one past them moves down by `count`.
    pub fn unshift(&mut self, term: Id, count: u32, depth: u32) -> Result<Id> {
        match count {
            0 => Ok(term),
            _ => self.moved(term, Move::Out(count), depth),
        }
    }
    /// `term` with the variable `j` binders out replaced by `value`, written
    /// outside the term, and the variables beyond it moved one binder in.
    pub fn instantiate(&mut self, j: u32, value: Id, term: Id) -> Result<Id> {
        self.moved(term, Move::Put(j, value), 0)
    }

    /// `term`, `depth` binders inside the term being moved, moved.
    fn moved(&mut self, term: Id, how: Move, depth: u32) -> Result<Id> {
        if self.st.info(term).loose() <= depth {
            return Ok(term);
        }
        if let Some(&t) = self.moved.0.get(&(term, how, depth)) {
            return Ok(t);
        }
        let under = depth.checked_add(1).ok_or(OVERFLOW)?;
        let out = match self.st.view(term) {
            View::Bound { index } => self.moved_variable(index, how, depth)?,
            View::App { r#fn, arg } => {
                let f = self.moved(r#fn, how, depth)?;
                let a = self.moved(arg, how, depth)?;
                self.st.app(f, a)
            }
            View::Lam { domain, body } => {
                let d = self.moved(domain, how, depth)?;
                let b = self.moved(body, how, under)?;
                self.st.lam(d, b)
            }
            View::Pi { domain, body } => {
                let d = self.moved(domain, how, depth)?;
                let b = self.moved(body, how, under)?;
                self.st.pi(d, b)
            }
            View::LetE {
                r#type,
                value,
                body,
            } => {
                let t = self.moved(r#type, how, depth)?;
                let v = self.moved(value, how, depth)?;
                let b = self.moved(body, how, under)?;
                self.st.let_e(t, v, b)
            }
            View::Sort { .. } | View::Constant { .. } | View::Nat { .. } => term,
        };
        self.moved.0.insert((term, how, depth), out);
        Ok(out)
    }

    /// The loose variable `index`, `depth` binders inside the term being
    /// moved, moved.
    fn moved_variable(&mut self, index: u32, how: Move, depth: u32) -> Result<Id> {
        let index = match how {
            Move::In(count) => index.checked_add(count).ok_or(OVERFLOW)?,
            Move::Out(count) if index - depth < count => {
                return Err(
                    "runtime model: a field's type mentions a field the product leaves out".into(),
                );
            }
            Move::Out(count) => index - count,
            Move::Put(j, value) => match (index - depth).cmp(&j) {
                std::cmp::Ordering::Less => index,
                std::cmp::Ordering::Equal => {
                    let out = depth.checked_add(j).ok_or(OVERFLOW)?;
                    return self.shift(value, out, 0);
                }
                std::cmp::Ordering::Greater => index - 1,
            },
        };
        Ok(self.st.bound(index))
    }

    pub fn marker(&mut self, origin: &ModelOrigin) -> Result<(Id, Id)> {
        let bytes: Vec<_> = std::iter::once(1).chain(origin.name.bytes()).collect();
        let identity = self.st.nat(&BigUint::from_bytes_be(&bytes).to_string());
        let nat = self.c("Nat", &[]);
        let tag = self.call("Eq", &[1], [nat, identity, identity]);
        let mut domains = vec![];
        for (i, &t) in std::iter::once(&tag).chain(&origin.arguments).enumerate() {
            let i = i
                .try_into()
                .map_err(|_| "runtime model: too many arguments")?;
            domains.push(self.shift(t, i, 0)?);
        }
        let mut ty = self.c("PUnit", &[1]);
        let mut value = self.c("PUnit.unit", &[1]);
        for domain in domains.into_iter().rev() {
            ty = self.st.pi(domain, ty);
            value = self.st.lam(domain, value);
        }
        Ok((ty, value))
    }

    /// The family of each pair of the product `fields` then `tail`, field by
    /// field, and the product: entry `k` is `fun x: fields[k] => product of
    /// fields[k+1..]`, so that the product from `k` is
    /// `PSigma fields[k] family[k]`. Built once, from the last field, so a
    /// projection costs no rebuilt products.
    fn product(&mut self, fields: &[Id], tail: Id) -> Result<(Vec<Id>, Id)> {
        let mut families = Vec::with_capacity(fields.len());
        let mut rest = tail;
        for &field in fields.iter().rev() {
            let inner = self.shift(rest, 1, 0)?;
            let family = self.st.lam(field, inner);
            rest = self.call("PSigma", &[1, 1], [field, family]);
            families.push(family);
        }
        families.reverse();
        Ok((families, rest))
    }
    pub fn families(&mut self, fields: &[Id], tail: Id) -> Result<Vec<Id>> {
        Ok(self.product(fields, tail)?.0)
    }
    pub fn product_type(&mut self, fields: &[Id], tail: Id) -> Result<Id> {
        Ok(self.product(fields, tail)?.1)
    }

    /// The value of the product of `fields`, whose [`Build::families`] are
    /// `families`, made of `values` and then `tail`.
    pub fn product_value(
        &mut self,
        fields: &[Id],
        families: &[Id],
        values: &[Id],
        tail: Id,
    ) -> Result<Id> {
        if fields.len() != values.len() || families.len() != fields.len() {
            return Err("runtime model: wrong constructor field arity".into());
        }
        let mut result = tail;
        for ((&field, &family), &value) in fields.iter().zip(families).zip(values).rev() {
            result = self.call("PSigma.mk", &[1, 1], [field, family, value, result]);
        }
        Ok(result)
    }

    /// Field `index` of `value`, of the product of `fields`, whose
    /// [`Build::families`] are `families`.
    pub fn project(
        &mut self,
        fields: &[Id],
        families: &[Id],
        value: Id,
        index: usize,
    ) -> Result<Id> {
        if index >= fields.len() || families.len() != fields.len() {
            return Err("runtime model: unknown field".into());
        }
        let mut value = value;
        for (&field, &family) in fields.iter().zip(families).take(index) {
            value = self.call("PSigma.snd", &[1, 1], [field, family, value]);
        }
        Ok(self.call(
            "PSigma.fst",
            &[1, 1],
            [fields[index], families[index], value],
        ))
    }

    // A record's snapshot type is a dependent product: each field's type is
    // written under the binders of the fields before it, and is in `Sort u`,
    // `u` being 0 for a proof field and 1 otherwise. A product whose types
    // mention no earlier field and are all in `Type` is the one
    // `product_type` builds.

    /// The fields after the first, with the first's binder replaced by
    /// `value`: the `j`th of them is under `j + 1` binders.
    fn telescope_rest(&mut self, rest: &[(Id, u32)], value: Id) -> Result<Vec<(Id, u32)>> {
        rest.iter()
            .enumerate()
            .map(|(j, &(t, u))| Ok((self.instantiate(j as u32, value, t)?, u)))
            .collect()
    }

    /// The family of the pair of the field `first` and the telescope `rest`.
    fn telescope_family(&mut self, first: Id, rest: &[(Id, u32)], tail: Id) -> Result<Id> {
        let tail = self.shift(tail, 1, 0)?;
        let rest = self.telescope_type(rest, tail)?;
        Ok(self.st.lam(first, rest))
    }

    pub fn telescope_type(&mut self, fields: &[(Id, u32)], tail: Id) -> Result<Id> {
        let Some((&(first, u), rest)) = fields.split_first() else {
            return Ok(tail);
        };
        let family = self.telescope_family(first, rest, tail)?;
        Ok(self.call("PSigma", &[u, 1], [first, family]))
    }

    pub fn telescope_value(
        &mut self,
        fields: &[(Id, u32)],
        tail_type: Id,
        values: &[Id],
        tail: Id,
    ) -> Result<Id> {
        match (fields.split_first(), values.split_first()) {
            (None, None) => Ok(tail),
            (Some((&(first, u), rest)), Some((&value, values))) => {
                let family = self.telescope_family(first, rest, tail_type)?;
                let rest = self.telescope_rest(rest, value)?;
                let more = self.telescope_value(&rest, tail_type, values, tail)?;
                Ok(self.call("PSigma.mk", &[u, 1], [first, family, value, more]))
            }
            _ => Err("runtime model: wrong constructor field arity".into()),
        }
    }

    pub fn telescope_project(
        &mut self,
        fields: &[(Id, u32)],
        tail: Id,
        value: Id,
        index: usize,
    ) -> Result<Id> {
        let Some((&(first, u), rest)) = fields.split_first() else {
            return Err("runtime model: unknown field".into());
        };
        let family = self.telescope_family(first, rest, tail)?;
        let fst = self.call("PSigma.fst", &[u, 1], [first, family, value]);
        if index == 0 {
            return Ok(fst);
        }
        let snd = self.call("PSigma.snd", &[u, 1], [first, family, value]);
        let rest = self.telescope_rest(rest, fst)?;
        self.telescope_project(&rest, tail, snd, index - 1)
    }

    fn enum_family(&mut self, first: Id, rest: Id) -> Result<Id> {
        let bool_ = self.c("Bool", &[]);
        let sort = self.st.sort(1);
        let motive = self.st.lam(bool_, sort);
        let (first, rest) = (self.shift(first, 1, 0)?, self.shift(rest, 1, 0)?);
        let tag = self.st.bound(0);
        let body = self.call("Bool.rec", &[2], [motive, first, rest, tag]);
        Ok(self.st.lam(bool_, body))
    }
    /// The type of no payload, after the last variant's.
    fn no_variant(&mut self) -> (Id, Id) {
        let never = self.c("False", &[]);
        let unit = self.c("PUnit", &[1]);
        let family = self.st.lam(never, unit);
        (never, family)
    }
    /// The types that the payloads of an enum are built from, from the last
    /// variant to the first, each once.
    pub fn enum_types(&mut self, variants: Vec<Vec<Id>>) -> Result<EnumTypes> {
        let (never, family) = self.no_variant();
        let mut rest = vec![self.call("PSigma", &[0, 1], [never, family])];
        let mut parts = Vec::with_capacity(variants.len());
        let bool_ = self.c("Bool", &[]);
        let unit = self.c("PUnit", &[1]);
        for fields in variants.iter().rev() {
            let first = self.product_type(fields, unit)?;
            let tags = self.enum_family(first, rest[rest.len() - 1])?;
            parts.push((first, tags));
            rest.push(self.call("PSigma", &[1, 1], [bool_, tags]));
        }
        parts.reverse();
        rest.reverse();
        Ok(EnumTypes {
            variants,
            parts,
            rest,
        })
    }
    /// The payload of variant `index` made of `values`.
    pub fn enum_payload_value(
        &mut self,
        types: &EnumTypes,
        index: usize,
        values: &[Id],
    ) -> Result<Id> {
        let fields = (types.variants.get(index)).ok_or("enum model: unknown variant")?;
        let (bool_, unit_type) = (self.c("Bool", &[]), self.c("PUnit", &[1]));
        let families = self.families(fields, unit_type)?;
        let unit = self.c("PUnit.unit", &[1]);
        let mut value = self.product_value(fields, &families, values, unit)?;
        // a pair for each variant up to this one
        let mk = self.call("PSigma.mk", &[1, 1], [bool_]);
        let (mut tag, before) = (self.c("Bool.false", &[]), self.c("Bool.true", &[]));
        for &(_, tags) in types.parts[..=index].iter().rev() {
            value = self.apps(mk, [tags, tag, value]);
            tag = before;
        }
        Ok(value)
    }

    /// The arm applied to the components of `payload`, a value of the product
    /// of `fields`.
    fn apply_fields(&mut self, fields: &[Id], arm: Id, payload: Id) -> Result<Id> {
        let unit = self.c("PUnit", &[1]);
        let families = self.families(fields, unit)?;
        let mut out = arm;
        for i in 0..fields.len() {
            let field = self.project(fields, &families, payload, i)?;
            out = self.st.app(out, field);
        }
        Ok(out)
    }

    /// `family ⟨tag, payload⟩`, `family` and the payloads' family `tags`
    /// moved under `k` more binders.
    fn enum_goal(&mut self, family: Id, tags: Id, k: u32, tag: Id, payload: Id) -> Result<Id> {
        let (family, tags) = (self.shift(family, k, 0)?, self.shift(tags, k, 0)?);
        let bool_ = self.c("Bool", &[]);
        let pair = self.call("PSigma.mk", &[1, 1], [bool_, tags, tag, payload]);
        Ok(self.st.app(family, pair))
    }

    /// Case analysis of the enum payload `value` into `family`, a function of
    /// the payloads to types of `Sort level` (`EnumModel.cases`): each arm, in
    /// variant order, is a function of its variant's components to `family`
    /// at the payload made of them, and the whole is of type `family value`.
    /// The tag is eliminated with `Bool.rec` at the motive
    /// `b ↦ (p : family_b) → family ⟨b, p⟩`; an arm's type agrees with its
    /// case's by the eta rules of pairs and of the unit.
    pub fn enum_cases(
        &mut self,
        types: &EnumTypes,
        family: Id,
        level: u32,
        arms: &[Id],
        value: Id,
    ) -> Result<Id> {
        if types.variants.len() != arms.len() {
            return Err("enum cases: the arms and the variants differ in number".into());
        }
        let cases = Cases { types, arms, level };
        self.enum_cases_from(&cases, 0, family, value)
    }

    /// The cases from variant `n` on, under the binder of the payload of
    /// each variant before it: `family` and `value` are read here, and what
    /// `cases` holds was built outside those `n` binders.
    fn enum_cases_from(&mut self, cases: &Cases, n: usize, family: Id, value: Id) -> Result<Id> {
        let level = cases.level;
        let Some(fields) = cases.types.variants.get(n) else {
            let goal = self.st.app(family, value);
            let (never, none) = self.no_variant();
            let absurd = self.call("PSigma.fst", &[0, 1], [never, none, value]);
            return Ok(self.call("False.elim", &[level], [goal, absurd]));
        };
        let depth = u32::try_from(n).expect("fewer variants than binders");
        let bool_ = self.c("Bool", &[]);
        let (first, tags) = cases.types.parts[n];
        let first = self.shift(first, depth, 0)?;
        let tags = self.shift(tags, depth, 0)?;
        let rest_type = self.shift(cases.types.rest[n + 1], depth, 0)?;
        let fst = self.call("PSigma.fst", &[1, 1], [bool_, tags, value]);
        let snd = self.call("PSigma.snd", &[1, 1], [bool_, tags, value]);
        let (nearest, next) = (self.st.bound(0), self.st.bound(1));
        let motive = {
            let payloads = self.shift(tags, 1, 0)?;
            let payload = self.st.app(payloads, nearest);
            let goal = self.enum_goal(family, tags, 2, next, nearest)?;
            let goal = self.st.pi(payload, goal);
            self.st.lam(bool_, goal)
        };
        // Under the arm's binder the payload types, which may name outer
        // binders, are shifted with everything else.
        let on_first = {
            let fields = self.shift_all(fields, depth + 1)?;
            let arm = self.shift(cases.arms[n], depth + 1, 0)?;
            let body = self.apply_fields(&fields, arm, nearest)?;
            self.st.lam(first, body)
        };
        // the rest at `fun w => family ⟨true, w⟩`
        let on_rest = {
            let yes = self.c("Bool.true", &[]);
            let goal = self.enum_goal(family, tags, 1, yes, nearest)?;
            let rest_family = self.st.lam(rest_type, goal);
            let rest_family = self.shift(rest_family, 1, 0)?;
            let body = self.enum_cases_from(cases, n + 1, rest_family, nearest)?;
            self.st.lam(rest_type, body)
        };
        Ok(self.call("Bool.rec", &[level], [motive, on_first, on_rest, fst, snd]))
    }
}

/// What the nested pairs of an enum's payload are made of
/// ([`Build::enum_types`]).
pub struct EnumTypes {
    /// The types of each variant's fields.
    variants: Vec<Vec<Id>>,
    /// For each variant, the product of its fields, and the family that
    /// takes a tag to that product or to `rest` after the variant.
    parts: Vec<(Id, Id)>,
    /// For each variant, the payloads of it and those after it; last, the
    /// type of no payload.
    rest: Vec<Id>,
}

impl EnumTypes {
    /// The type of the enum's payloads.
    pub fn payload(&self) -> Id {
        self.rest[0]
    }

    /// Every term it holds.
    pub fn terms(&self) -> impl Iterator<Item = &Id> {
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

/// The parts of a case analysis that stay the same from one variant to the
/// next ([`Build::enum_cases`]).
struct Cases<'a> {
    types: &'a EnumTypes,
    arms: &'a [Id],
    level: u32,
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
    let c = |name: &str| kc(name, &[]);
    let lam = |domain: Term, body: Term| Term::Lam {
        domain: Box::new(domain),
        body: Box::new(body),
    };
    let domain = c(integer_domain(width, signed)?);
    let parameter = Term::Bound { index: 0 };
    let magnitude = if signed {
        // Int.negSucc(n) represents -(n+1), so n and the positive magnitude
        // have the same upper bound, even at the least representable value.
        let identity = lam(c("Nat"), parameter.clone());
        kapps(
            kc("Int.rec", &[1]),
            [
                lam(domain.clone(), c("Nat")),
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
    let range = lam(domain.clone(), kapps(c("Nat.le"), [magnitude, max]));
    Ok((domain, range))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proof_kernel::{CheckedLogicEnv, stored};
    #[test]
    fn declaration_names_and_phantom_models_are_not_definitional_equalities() {
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        let st = &mut Store::new();
        let (nat, boolean) = (st.constant("Nat", &[]), st.constant("Bool", &[]));
        let marker = |st: &mut Store, name: &str, argument: Id| {
            let origin = ModelOrigin {
                name: name.into(),
                arguments: vec![argument],
            };
            let moved = &mut Moved::default();
            let (ty, value) = Build { st, moved }.marker(&origin).unwrap();
            let tree = |t| stored::unfold(st, t).unwrap();
            (tree(ty), tree(value))
        };
        let (a, value) = marker(st, "Pair", nat);
        env.check(value.clone(), a).unwrap();
        for (name, argument) in [("Other", nat), ("Pair", boolean)] {
            let (b, _) = marker(st, name, argument);
            assert!(env.check(value.clone(), b).is_err());
        }
    }
}

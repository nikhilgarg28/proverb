//! Inductive declarations admitted by a request: checked, then added with
//! their constructors and recursor.
//!
//! A declared proposition (RFC 0070, `core.decl.prop`) is an inductive
//! family in `Prop`: parameters, then indices, which a self-reference may
//! change. Its fields are strictly positive as below, with no nested
//! occurrence, and of any size. Its recursor proves only propositions, so
//! it has no universe parameter and no reduction rule: what it makes is a
//! proof, and any two proofs of one proposition are equal.
//!
//! A logical type (RFC 0031) has a recursor whose iota reduction applies it
//! to a constructor application. Admitted: a type in `Type`, or a proof-only
//! record in `Type 1`, with parameters and no indices, whose
//! constructors' fields are strictly positive: a field either does not
//! mention the type, or is the type at its parameters, or a nested
//! occurrence (another admitted inductive applied to arguments that mention
//! the type), possibly under function arguments that do not mention it.
//! A nested occurrence `I Ds` is an auxiliary type of the block, its
//! constructors `I`'s at `Ds`, found in order of first occurrence and
//! checked the same way (Lean 4's kernel, `core.decl.inductive`): the
//! block's recursors `T.rec`, `T.rec_1`, .. take one motive per block type
//! and one minor premise per constructor of the block, and an auxiliary
//! type stays written as `I Ds` with `I`'s own constructors. Mutual types
//! are not admitted (`types.logical.recursive.mutual` rules them out). A
//! logical type with one constructor and no recursive field is a structure,
//! as in Lean: a value of it is its constructor at its fields. The constant
//! `T.proj#i` is field `i` (Lean's `Expr.proj`), what the recursor gives on
//! a value that is not known to be a constructor's.

use super::{Context, Id, Kernel, Node, Result, Term};
use serde::{Deserialize, Serialize};
use std::sync::Arc;

/// A constructor: its name `T.c` and its closed type, a Pi type over the
/// type's parameters then its fields, ending in the type at its parameters
/// (and, for a proposition, at some indices).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Ctor {
    pub name: String,
    pub r#type: Term,
}

/// An inductive declaration: its type is a Pi type over `params` parameters
/// ending in `Type` or `Type 1`, or, for a declared proposition, over its
/// parameters and then its indices, ending in `Prop`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Inductive {
    pub name: String,
    pub params: u32,
    pub r#type: Term,
    pub ctors: Vec<Ctor>,
    /// The definition it is admitted right after, so that its constructors
    /// may use that definition; `None`: before every definition. Those that
    /// follow the same one are admitted in list order.
    #[serde(default)]
    pub after: Option<String>,
}

/// An admitted inductive declaration and the auxiliary types of its block.
#[derive(Clone)]
pub(super) struct Admitted {
    /// The declaration, as this admission's own: a kernel that holds the
    /// same one took it from here.
    pub(super) source: Arc<Inductive>,
    params: u32,
    /// The parameters' types, each under the parameters before it.
    param_types: Vec<Term>,
    /// A declared proposition's indices' types, each under the parameters
    /// and the indices before it; `None` for a logical type.
    prop: Option<Vec<Term>>,
    ctors: Vec<AdmittedCtor>,
    /// The auxiliary types of its nested occurrences, block types 1, 2, ..
    /// in order of first occurrence; `T.rec_k` is the recursor of block
    /// type `k`.
    aux: Vec<Aux>,
}

/// A nested occurrence `I Ds` as a type of the block.
#[derive(Clone)]
struct Aux {
    /// `I Ds`, under the parameters.
    major: Term,
    /// `Ds`, under the parameters.
    args: Vec<Term>,
    /// `I`'s constructors at `Ds`.
    ctors: Vec<AdmittedCtor>,
}

/// The most auxiliary types a block may have.
const MAX_AUX: usize = 64;

#[derive(Clone)]
struct AdmittedCtor {
    name: String,
    /// The fields' types, each under the parameters and the fields before
    /// it.
    fields: Vec<Term>,
    /// For each field, what it is when it is recursive.
    recursive: Vec<Option<Recursive>>,
    /// The indices the constructor proves the proposition at, under the
    /// parameters and the fields; empty for a logical type.
    at: Vec<Term>,
}

/// A recursive field: block type `block` at its parameters and `at` the
/// indices, under `args` function arguments. The indices are under the
/// parameters, the fields before it and those arguments.
#[derive(Clone)]
struct Recursive {
    block: u32,
    args: u32,
    at: Vec<Term>,
}

impl Admitted {
    /// Whether it is a declared proposition.
    pub(super) fn is_prop(&self) -> bool {
        self.prop.is_some()
    }

    /// Whether it is a structure: a logical type with one constructor and no
    /// recursive field.
    fn is_structure(&self) -> bool {
        match &self.ctors[..] {
            [c] => self.prop.is_none() && c.recursive.iter().all(Option::is_none),
            _ => false,
        }
    }

    fn indices(&self) -> &[Term] {
        self.prop.as_deref().unwrap_or_default()
    }

    fn blocks(&self) -> u32 {
        1 + self.aux.len() as u32
    }

    /// The constructors of block type `b`.
    fn ctors_of(&self, b: u32) -> &[AdmittedCtor] {
        match b {
            0 => &self.ctors,
            _ => &self.aux[b as usize - 1].ctors,
        }
    }

    /// The index among all the block's constructors of block type `b`'s
    /// first.
    fn first_ctor(&self, b: u32) -> u32 {
        (0..b).map(|x| self.ctors_of(x).len() as u32).sum()
    }

    fn all_ctors(&self) -> u32 {
        self.first_ctor(self.blocks())
    }

    /// Block type `b` at the parameters, `depth` binders below them.
    fn major(&self, name: &str, b: u32, depth: u32) -> Term {
        match b {
            0 => at_params(name, self.params, depth),
            _ => lift(&self.aux[b as usize - 1].major, depth, 0),
        }
    }

    /// The parameters a constructor of block type `b` is applied to before
    /// its fields, `depth` binders below the parameters.
    fn ctor_params(&self, b: u32, depth: u32) -> Vec<Term> {
        match b {
            0 => (0..self.params)
                .map(|p| bound(depth + self.params - 1 - p))
                .collect(),
            _ => self.aux[b as usize - 1]
                .args
                .iter()
                .map(|a| lift(a, depth, 0))
                .collect(),
        }
    }
}

/// The recursor of block type `b` of `t`.
fn rec_name(t: &str, b: u32) -> String {
    match b {
        0 => format!("{t}.rec"),
        _ => format!("{t}.rec_{b}"),
    }
}

/// The projection of field `i` of the structure `t`.
fn proj_name(t: &str, i: usize) -> String {
    format!("{t}.proj#{i}")
}

/// The type `t` of field `i`, under the structure `name`'s `params`
/// parameters and the fields before it, as one under the parameters and a
/// value: each field before it is that value's. `depth` counts the binders
/// inside `t`.
fn field_of_value(t: &Term, name: &str, params: u32, i: u32, depth: u32) -> Term {
    let at = |t: &Term, depth: u32| Box::new(field_of_value(t, name, params, i, depth));
    match t {
        Term::Bound { index } if *index >= depth => match i.checked_sub(1 + index - depth) {
            Some(j) => app(
                at_params(&proj_name(name, j as usize), params, depth + 1),
                bound(depth),
            ),
            None => bound(index - i + 1),
        },
        Term::App { r#fn, arg } => Term::App {
            r#fn: at(r#fn, depth),
            arg: at(arg, depth),
        },
        Term::Lam { domain, body } => Term::Lam {
            domain: at(domain, depth),
            body: at(body, depth + 1),
        },
        Term::Pi { domain, body } => Term::Pi {
            domain: at(domain, depth),
            body: at(body, depth + 1),
        },
        Term::LetE {
            r#type,
            value,
            body,
        } => Term::LetE {
            r#type: at(r#type, depth),
            value: at(value, depth),
            body: at(body, depth + 1),
        },
        other => other.clone(),
    }
}

/// `t` with its free variables at or above `cutoff` lowered by `by`, or
/// `None` where one below `cutoff + by` is free.
fn lower(t: &Term, by: u32, cutoff: u32) -> Option<Term> {
    Some(match t {
        Term::Bound { index } if *index >= cutoff + by => bound(index - by),
        Term::Bound { index } if *index >= cutoff => return None,
        Term::App { r#fn, arg } => app(lower(r#fn, by, cutoff)?, lower(arg, by, cutoff)?),
        Term::Lam { domain, body } => Term::Lam {
            domain: Box::new(lower(domain, by, cutoff)?),
            body: Box::new(lower(body, by, cutoff + 1)?),
        },
        Term::Pi { domain, body } => pi(lower(domain, by, cutoff)?, lower(body, by, cutoff + 1)?),
        Term::LetE {
            r#type,
            value,
            body,
        } => Term::LetE {
            r#type: Box::new(lower(r#type, by, cutoff)?),
            value: Box::new(lower(value, by, cutoff)?),
            body: Box::new(lower(body, by, cutoff + 1)?),
        },
        other => other.clone(),
    })
}

/// A field type of a constructor of a type with `k` parameters, under
/// those parameters and `r` fields, at the parameters `ds` (each under
/// the block's own parameters): under the block's parameters and the `r`
/// fields.
fn instantiate(t: &Term, ds: &[Term], r: u32, depth: u32) -> Term {
    let k = ds.len() as u32;
    match t {
        Term::Bound { index } if *index >= depth + r => {
            let j = index - depth - r;
            // past the parameters: a closed constructor type has none
            if j >= k {
                return bound(*index);
            }
            lift(&ds[(k - 1 - j) as usize], depth + r, 0)
        }
        Term::App { r#fn, arg } => app(
            instantiate(r#fn, ds, r, depth),
            instantiate(arg, ds, r, depth),
        ),
        Term::Lam { domain, body } => Term::Lam {
            domain: Box::new(instantiate(domain, ds, r, depth)),
            body: Box::new(instantiate(body, ds, r, depth + 1)),
        },
        Term::Pi { domain, body } => pi(
            instantiate(domain, ds, r, depth),
            instantiate(body, ds, r, depth + 1),
        ),
        Term::LetE {
            r#type,
            value,
            body,
        } => Term::LetE {
            r#type: Box::new(instantiate(r#type, ds, r, depth)),
            value: Box::new(instantiate(value, ds, r, depth)),
            body: Box::new(instantiate(body, ds, r, depth + 1)),
        },
        other => other.clone(),
    }
}

/// `f a1 .. an` as `(f, [a1 .. an])`.
fn spine(t: &Term) -> (&Term, Vec<&Term>) {
    let mut args = vec![];
    let mut t = t;
    while let Term::App { r#fn, arg } = t {
        args.push(&**arg);
        t = r#fn;
    }
    args.reverse();
    (t, args)
}

fn bound(index: u32) -> Term {
    Term::Bound { index }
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
fn pi(domain: Term, body: Term) -> Term {
    Term::Pi {
        domain: Box::new(domain),
        body: Box::new(body),
    }
}
fn constant(name: &str, levels: Vec<u32>) -> Term {
    Term::Constant {
        name: name.into(),
        levels,
    }
}

/// `t` with its free variables at or above `cutoff` raised by `by`.
fn lift(t: &Term, by: u32, cutoff: u32) -> Term {
    match t {
        Term::Bound { index } if *index >= cutoff => bound(index + by),
        Term::App { r#fn, arg } => app(lift(r#fn, by, cutoff), lift(arg, by, cutoff)),
        Term::Lam { domain, body } => Term::Lam {
            domain: Box::new(lift(domain, by, cutoff)),
            body: Box::new(lift(body, by, cutoff + 1)),
        },
        Term::Pi { domain, body } => pi(lift(domain, by, cutoff), lift(body, by, cutoff + 1)),
        Term::LetE {
            r#type,
            value,
            body,
        } => Term::LetE {
            r#type: Box::new(lift(r#type, by, cutoff)),
            value: Box::new(lift(value, by, cutoff)),
            body: Box::new(lift(body, by, cutoff + 1)),
        },
        other => other.clone(),
    }
}

/// `t` as `name` at its `params` parameters, `depth` binders below them,
/// and then `indices` arguments that do not mention `name`: those
/// arguments, or `None` when it is something else.
fn self_reference(
    name: &str,
    params: u32,
    indices: usize,
    t: &Term,
    depth: u32,
) -> Option<Vec<Term>> {
    let mut at = vec![];
    let mut t = t;
    for _ in 0..indices {
        let Term::App { r#fn, arg } = t else {
            return None;
        };
        if mentions(arg, name) {
            return None;
        }
        at.push((**arg).clone());
        t = r#fn;
    }
    at.reverse();
    (*t == at_params(name, params, depth)).then_some(at)
}

fn mentions(t: &Term, name: &str) -> bool {
    names_one(t, &|n| n == name)
}

/// Whether `t` names a constant that `is` holds of.
fn names_one(t: &Term, is: &impl Fn(&str) -> bool) -> bool {
    match t {
        Term::Constant { name, .. } => is(name),
        Term::App { r#fn: a, arg: b }
        | Term::Lam { domain: a, body: b }
        | Term::Pi { domain: a, body: b } => names_one(a, is) || names_one(b, is),
        Term::LetE {
            r#type,
            value,
            body,
        } => names_one(r#type, is) || names_one(value, is) || names_one(body, is),
        Term::Sort { .. } | Term::Bound { .. } | Term::Nat { .. } => false,
    }
}

/// Splits `n` Pi binders off `t`: their domains, and the body.
fn telescope(t: &Term, n: u32) -> Option<(Vec<Term>, Term)> {
    let mut domains = vec![];
    let mut t = t;
    for _ in 0..n {
        let Term::Pi { domain, body } = t else {
            return None;
        };
        domains.push((**domain).clone());
        t = body;
    }
    Some((domains, t.clone()))
}

/// All the Pi binders of `t`.
fn all_binders(t: &Term) -> (Vec<Term>, Term) {
    let mut domains = vec![];
    let mut t = t;
    while let Term::Pi { domain, body } = t {
        domains.push((**domain).clone());
        t = body;
    }
    (domains, t.clone())
}

/// `T p1 .. pn` at `depth` binders below the parameters' own.
fn at_params(name: &str, params: u32, depth: u32) -> Term {
    apps(
        constant(name, vec![]),
        (0..params).map(|i| bound(depth + params - 1 - i)),
    )
}

impl Kernel {
    fn name_taken(&self, n: &str) -> bool {
        self.definitions.contains_key(n)
            || self.checked_defs.contains_key(n)
            || self.inductive_of(n).is_some()
            || super::prelude::arity(n).is_some()
    }

    /// The inductive type a constant of an admitted inductive belongs to:
    /// the type itself, one of its constructors, its recursor, or a
    /// structure's projection.
    pub(super) fn inductive_of(&self, n: &str) -> Option<&str> {
        if let Some((name, _)) = self.inductive_types.get_key_value(n) {
            return Some(name);
        }
        if let Some((t, _)) = self.recursor_of(n) {
            return Some(t);
        }
        if let Some((t, _)) = self.projection_of(n) {
            return Some(t);
        }
        self.ctor_of.get(n).map(|(t, _)| t.as_str())
    }

    /// The structure and the field that `n` is the projection of.
    fn projection_of(&self, n: &str) -> Option<(&str, usize)> {
        let (t, i) = n.rsplit_once(".proj#")?;
        let (t, a) = self.inductives.get_key_value(t)?;
        let i = i.parse::<usize>().ok()?;
        let is = a.is_structure() && i < a.ctors[0].fields.len() && proj_name(t, i) == n;
        is.then_some((t.as_str(), i))
    }

    /// The fields of `e`, a value of the structure `t` at `params`.
    fn projections(&mut self, t: &str, params: &[Id], e: Id) -> Vec<Id> {
        let n = self.inductives[t].ctors[0].fields.len();
        (0..n)
            .map(|i| {
                let get = self.mk_constant(&proj_name(t, i), &[]);
                let of = self.apps(get, params);
                self.app(of, e)
            })
            .collect()
    }

    /// Eta for structures: whether `a`, reduced, and `b` are equal because
    /// `a` is the constructor at the fields of `b`, or the structure has no
    /// fields; none where `a` is no such value.
    pub(super) fn structure_eta(
        &mut self,
        context: &mut Context,
        a: Id,
        b: Id,
    ) -> Result<Option<bool>> {
        let (head, args) = self.spine(a);
        let Node::Constant(c, _) = self.node(head) else {
            return Ok(None);
        };
        let Some((t, _)) = self.ctor_of.get(&*c).cloned() else {
            return Ok(None);
        };
        let s = Arc::clone(&self.inductives[&t]);
        let n = s.params as usize;
        if !s.is_structure() || args.len() != n + s.ctors[0].fields.len() {
            return Ok(None);
        }
        let (at, bt) = (self.known_type(context, a)?, self.known_type(context, b)?);
        if !self.equal(context, at, bt)? {
            return Ok(Some(false));
        }
        for (x, y) in (args[n..].iter()).zip(self.projections(&t, &args[..n], b)) {
            if !self.equal(context, *x, y)? {
                return Ok(Some(false));
            }
        }
        Ok(Some(true))
    }

    /// Whether the constant `t` is a structure without fields, all of whose
    /// values are equal.
    pub(super) fn is_unit(&self, t: &str) -> bool {
        (self.inductives.get(t)).is_some_and(|a| a.is_structure() && a.ctors[0].fields.is_empty())
    }

    /// The projection `name` at a structure's constructor is that field.
    pub(super) fn reduce_projection(
        &mut self,
        context: &mut Context,
        name: &str,
        args: &[Id],
    ) -> Result<Option<Id>> {
        let Some((t, i)) = self.projection_of(name) else {
            return Ok(None);
        };
        let a = &self.inductives[t];
        let (n, c) = (a.params as usize, &a.ctors[0]);
        let (ctor, count) = (c.name.clone(), n + c.fields.len());
        let Some(&value) = args.get(n) else {
            return Ok(None);
        };
        let value = self.whnf(context, value)?;
        let (head, fields) = self.spine(value);
        let made = matches!(self.node(head), Node::Constant(c, _) if *c == ctor);
        if !made || fields.len() != count {
            return Ok(None);
        }
        Ok(Some(self.apps(fields[n + i], &args[n + 1..])))
    }

    /// The admitted type and the block type whose recursor `n` is:
    /// `T.rec` is block type 0's, `T.rec_k` block type `k`'s.
    pub(super) fn recursor_of(&self, n: &str) -> Option<(&str, u32)> {
        let (t, b) = match n.rsplit_once(".rec") {
            Some((t, "")) => (t, 0),
            Some((t, k)) => {
                let k = k.strip_prefix('_')?;
                if k.starts_with('0') || !k.as_bytes().first()?.is_ascii_digit() {
                    return None;
                }
                (t, k.parse::<u32>().ok()?)
            }
            None => return None,
        };
        let (t, a) = self.inductives.get_key_value(t)?;
        (b < a.blocks()).then_some((t.as_str(), b))
    }

    /// Whether an admitted inductive declaration is a proposition.
    pub(super) fn is_prop(&self, t: &str) -> bool {
        self.inductives.get(t).is_some_and(|a| a.is_prop())
    }

    /// Admit, in order, those of `inductives` that follow the definition
    /// `after`, or precede every definition.
    pub(super) fn admit_inductives_after(
        &mut self,
        inductives: &[Inductive],
        after: Option<&str>,
    ) -> Result<()> {
        inductives
            .iter()
            .filter(|i| i.after.as_deref() == after)
            .try_for_each(|i| self.admit_inductive(i))
    }

    /// Whether `i` rests on an admitted definition: it follows one, or it
    /// names one.
    pub(super) fn rests_on_definition(&self, i: &Inductive) -> bool {
        let admitted =
            |n: &str| self.definitions.contains_key(n) || self.checked_defs.contains_key(n);
        i.after.as_deref().is_some_and(admitted)
            || names_one(&i.r#type, &admitted)
            || i.ctors.iter().any(|c| names_one(&c.r#type, &admitted))
    }

    /// Take out an admitted inductive declaration, from a kernel that has
    /// checked nothing with it.
    pub(super) fn forget_inductive(&mut self, i: &Inductive) {
        self.inductives.remove(&i.name);
        self.inductive_types.remove(&i.name);
        for c in &i.ctors {
            self.ctor_of.remove(&c.name);
        }
    }

    /// Check and add an inductive declaration (RFC 0031, RFC 0070).
    pub(super) fn admit_inductive(&mut self, i: &Inductive) -> Result<()> {
        // Check this entire block against itself as well as the prefix.
        // The auxiliary recursor names become known only after classification.
        let mut names = std::collections::HashSet::with_capacity(i.ctors.len() + 2);
        let rec = format!("{}.rec", i.name);
        for n in [i.name.as_str(), &rec]
            .into_iter()
            .chain(i.ctors.iter().map(|c| c.name.as_str()))
        {
            if self.name_taken(n) || !names.insert(n) {
                return Err(format!("duplicate logical definition {n}"));
            }
        }
        for c in &i.ctors {
            if !c.name.starts_with(&format!("{}.", i.name)) {
                return Err(format!(
                    "the constructor {} is not named in {}",
                    c.name, i.name
                ));
            }
        }
        let ty = self.input(&i.r#type)?;
        self.sort_of(&mut Context::default(), ty)?;
        let Some((param_types, sort)) = telescope(&i.r#type, i.params) else {
            return Err("an inductive type has fewer parameters than it declares".into());
        };
        // the universe of a logical type; a proposition's fields may be of
        // any
        let (level, prop) = match all_binders(&sort) {
            (none, Term::Sort { level: at @ 1..=2 }) if none.is_empty() => (at, None),
            (indices, Term::Sort { level: 0 }) => (0, Some(indices)),
            _ => {
                return Err(format!(
                    "{} is neither a type without indices nor a proposition",
                    i.name
                ));
            }
        };
        // Recursive fields may refer to the type. Its recursors must
        // remain unknown until all their minor premises have been checked.
        self.inductive_types.insert(i.name.clone(), ty);
        let checked = self
            .admit_block(i, &param_types, level, prop.as_deref())
            .and_then(|(ctors, aux)| {
                for k in 1..=aux.len() {
                    let n = format!("{}.rec_{k}", i.name);
                    if names.contains(n.as_str()) || self.name_taken(&n) {
                        return Err(format!("duplicate logical definition {n}"));
                    }
                }
                Ok((ctors, aux))
            });
        let (ctors, aux) = checked.inspect_err(|_| {
            self.inductive_types.remove(&i.name);
            // A retry may give the same type name a different telescope.
            self.inferred.clear();
            self.known_types.clear();
            self.compared.clear();
        })?;
        for (k, c) in ctors.iter().enumerate() {
            self.ctor_of.insert(c.name.clone(), (i.name.clone(), k));
        }
        self.inductives.insert(
            i.name.clone(),
            Arc::new(Admitted {
                source: Arc::new(i.clone()),
                params: i.params,
                param_types,
                prop,
                ctors,
                aux,
            }),
        );
        Ok(())
    }

    /// The type's constructors and the auxiliary types of its nested
    /// occurrences, each checked: block type 0's constructors are checked
    /// as written, and each nested occurrence `I Ds` adds `I`'s
    /// constructors at `Ds`, whose fields are classified the same way.
    fn admit_block(
        &mut self,
        i: &Inductive,
        param_types: &[Term],
        level: u32,
        prop: Option<&[Term]>,
    ) -> Result<(Vec<AdmittedCtor>, Vec<Aux>)> {
        let n = i.params;
        let mut params = vec![];
        for p in param_types {
            params.push(self.input(p)?);
        }
        let mut own = vec![];
        for c in &i.ctors {
            let ty = self.input(&c.r#type)?;
            self.sort_of(&mut Context::default(), ty)?;
            let Some((ps, rest)) = telescope(&c.r#type, n) else {
                return Err(format!(
                    "the constructor {} does not take the parameters",
                    c.name
                ));
            };
            if ps != param_types {
                return Err(format!("the constructor {} takes other parameters", c.name));
            }
            let (fields, result) = all_binders(&rest);
            let k = fields.len() as u32;
            let indices = prop.map_or(0, <[Term]>::len);
            let Some(at) = self_reference(&i.name, n, indices, &result, k) else {
                return Err(format!(
                    "the constructor {} does not make the type at its parameters",
                    c.name
                ));
            };
            // Each field's universe.
            let mut context = Context::default();
            for p in &params {
                self.bind(&mut context, *p);
            }
            for f in &fields {
                let fid = self.input(f)?;
                // a proposition may quantify over anything
                if self.sort_of(&mut context, fid)? > level && prop.is_none() {
                    return Err(format!(
                        "a field of {} exceeds its declared universe",
                        c.name
                    ));
                }
                // Semantic records may quantify over small types. Keep
                // recursive blocks in the existing single-universe fragment.
                if level == 2 && mentions(f, &i.name) {
                    return Err("recursive large records are unsupported".into());
                }
                self.bind(&mut context, fid);
            }
            own.push((c.name.clone(), fields, at));
        }
        // The block's types, classified in order; a nested occurrence adds
        // a type at the end.
        let mut aux: Vec<Aux> = vec![];
        let mut ctors = vec![];
        for (name, fields, at) in own {
            let recursive = self.classify(i, prop, &name, &fields, &mut aux)?;
            ctors.push(AdmittedCtor {
                name,
                fields,
                recursive,
                at,
            });
        }
        let mut b = 0;
        while b < aux.len() {
            let mut cs = aux[b].ctors.clone();
            for c in &mut cs {
                c.recursive = self.classify(i, prop, &c.name, &c.fields, &mut aux)?;
            }
            aux[b].ctors = cs;
            b += 1;
        }
        Ok((ctors, aux))
    }

    /// For each field of constructor `c` of a type of `i`'s block: `None`
    /// when it does not mention `i`, else the block type it is and the
    /// function arguments it is under (strict positivity). A nested
    /// occurrence not yet in `aux` is added to it. A proposition has none.
    fn classify(
        &self,
        i: &Inductive,
        prop: Option<&[Term]>,
        c: &str,
        fields: &[Term],
        aux: &mut Vec<Aux>,
    ) -> Result<Vec<Option<Recursive>>> {
        let n = i.params;
        let not_positive = || format!("a field of {c} is not strictly positive in {}", i.name);
        let mut out = vec![];
        for (r, f) in fields.iter().enumerate() {
            if !mentions(f, &i.name) {
                out.push(None);
                continue;
            }
            let (args, head) = all_binders(f);
            let m = args.len() as u32;
            let depth = r as u32 + m;
            if args.iter().any(|a| mentions(a, &i.name)) {
                return Err(not_positive());
            }
            let indices = prop.map_or(0, <[Term]>::len);
            if let Some(at) = self_reference(&i.name, n, indices, &head, depth) {
                out.push(Some(Recursive {
                    block: 0,
                    args: m,
                    at,
                }));
                continue;
            }
            if prop.is_some() {
                return Err(not_positive());
            }
            // a nested occurrence: another admitted type at arguments
            // that mention only the parameters
            let (h, xs) = spine(&head);
            let Term::Constant { name: inner, .. } = h else {
                return Err(not_positive());
            };
            let Some(a) = self
                .inductives
                .get(inner)
                .filter(|a| *inner != i.name && !a.is_prop())
            else {
                return Err(not_positive());
            };
            if xs.len() != a.params as usize {
                return Err(not_positive());
            }
            let Some(ds) = xs
                .iter()
                .map(|x| lower(x, depth, 0))
                .collect::<Option<Vec<Term>>>()
            else {
                return Err(format!(
                    "a field of {c} nests {} at an argument that depends on a field",
                    i.name
                ));
            };
            let major = lower(&head, depth, 0).expect("its arguments are lowered");
            let b = match aux.iter().position(|x| x.major == major) {
                Some(b) => b,
                None => {
                    if aux.len() == MAX_AUX {
                        return Err(format!(
                            "{} nests more than {MAX_AUX} types in itself",
                            i.name
                        ));
                    }
                    let ctors = a
                        .ctors
                        .iter()
                        .map(|x| AdmittedCtor {
                            name: x.name.clone(),
                            fields: x
                                .fields
                                .iter()
                                .enumerate()
                                .map(|(r, f)| instantiate(f, &ds, r as u32, 0))
                                .collect(),
                            recursive: vec![],
                            at: vec![],
                        })
                        .collect();
                    aux.push(Aux {
                        major,
                        args: ds,
                        ctors,
                    });
                    aux.len() - 1
                }
            };
            out.push(Some(Recursive {
                block: b as u32 + 1,
                args: m,
                at: vec![],
            }));
        }
        Ok(out)
    }

    /// The type of the recursor of block type `b` of `t` at the motive's
    /// universe `u`, of Lean 4's shape: the parameters, one motive per
    /// block type, one minor premise per constructor of the block, the
    /// indices, the major premise. A motive takes the indices too.
    pub(super) fn recursor_type(&self, t: &str, b: u32, u: u32) -> Option<Term> {
        let a = self.inductives.get(t)?;
        let n = a.params;
        let blocks = a.blocks();
        let m = a.all_ctors();
        // Depth counts binders from the outside: the parameters are 0..n,
        // motive x is n + x, minor j is n + blocks + j, the major
        // n + blocks + m.
        let var = |level: u32, depth: u32| bound(depth - 1 - level);
        let mut binders = a.param_types.clone();
        let indices = a.indices();
        let ni = indices.len() as u32;
        // `T` at the parameters, `depth` binders below them, and at the
        // indices, the innermost binders.
        let major =
            |x: u32, depth: u32| apps(a.major(t, x, depth), (0..ni).map(|q| bound(ni - 1 - q)));
        // The indices' types, moved under the `by` binders between them and
        // the parameters.
        let indices_under = |by: u32| {
            indices
                .iter()
                .enumerate()
                .map(move |(q, d)| lift(d, by, q as u32))
        };
        for x in 0..blocks {
            let motive = pi(major(x, x + ni), Term::Sort { level: u });
            binders.push(indices_under(x).rev().fold(motive, |b, d| pi(d, b)));
        }
        for x in 0..blocks {
            let first = a.first_ctor(x);
            for (i, c) in a.ctors_of(x).iter().enumerate() {
                let j = first + i as u32;
                let base = n + blocks + j;
                let k = c.fields.len() as u32;
                // The fields, moved under the motives and the minors before.
                let fields: Vec<Term> = c
                    .fields
                    .iter()
                    .enumerate()
                    .map(|(r, f)| lift(f, blocks + j, r as u32))
                    .collect();
                let mut minor_binders = fields.clone();
                let rec: Vec<(usize, &Recursive)> = c
                    .recursive
                    .iter()
                    .enumerate()
                    .filter_map(|(r, x)| x.as_ref().map(|x| (r, x)))
                    .collect();
                for (q, (r, field_at)) in rec.iter().enumerate() {
                    let (bt, ar) = (field_at.block, field_at.args);
                    // The hypothesis for field r, at depth base + k + q.
                    let depth = base + k + q as u32;
                    let (args, _) = all_binders(&fields[*r]);
                    // The field's argument types, moved from depth base + r
                    // to depth base + k + q.
                    let args: Vec<Term> = args
                        .iter()
                        .enumerate()
                        .map(|(i, a)| lift(a, depth - (base + *r as u32), i as u32))
                        .collect();
                    let field = var(base + *r as u32, depth + ar);
                    let applied = apps(field, (0..ar).map(|i| bound(ar - 1 - i)));
                    // The field's indices, moved under the motives and
                    // minors before, then as its argument types.
                    let at = field_at.at.iter().map(|t| {
                        let t = lift(t, blocks + j, *r as u32 + ar);
                        lift(&t, depth - (base + *r as u32), ar)
                    });
                    let body = app(apps(var(n + bt, depth + ar), at), applied);
                    minor_binders.push(args.into_iter().rev().fold(body, |b, d| pi(d, b)));
                }
                let depth = base + k + rec.len() as u32;
                let made = apps(
                    constant(&c.name, vec![]),
                    a.ctor_params(x, depth - n)
                        .into_iter()
                        .chain((0..k).map(|r| var(base + r, depth))),
                );
                let at = c.at.iter().map(|t| {
                    let t = lift(t, blocks + j, k);
                    lift(&t, rec.len() as u32, 0)
                });
                let result = app(apps(var(n + x, depth), at), made);
                binders.push(
                    minor_binders
                        .into_iter()
                        .rev()
                        .fold(result, |b, d| pi(d, b)),
                );
            }
        }
        binders.extend(indices_under(blocks + m));
        let depth = n + blocks + m + ni;
        binders.push(major(b, depth - n));
        let at = (0..ni).map(|q| bound(ni - q));
        let result = app(apps(var(n + b, depth + 1), at), bound(0));
        Some(binders.into_iter().rev().fold(result, |b, d| pi(d, b)))
    }

    /// The type of an admitted inductive's constant, at `levels`.
    pub(super) fn inductive_constant_type(
        &mut self,
        n: &str,
        levels: &[u32],
    ) -> Result<Option<Id>> {
        if let Some(&ty) = self.inductive_types.get(n) {
            return Ok(Some(ty));
        }
        if let Some((t, k)) = self.ctor_of.get(n).cloned() {
            let key = (n.to_string(), vec![]);
            if let Some(&id) = self.primitive_types.get(&key) {
                return Ok(Some(id));
            }
            let a = &self.inductives[&t];
            let c = &a.ctors[k];
            let made = apps(
                at_params(&t, a.params, c.fields.len() as u32),
                c.at.iter().cloned(),
            );
            let ty = a
                .param_types
                .iter()
                .chain(&c.fields)
                .rev()
                .fold(made, |b, d| pi(d.clone(), b));
            let id = self.input(&ty)?;
            self.primitive_types.insert(key, id);
            return Ok(Some(id));
        }
        if let Some((t, i)) = self.projection_of(n) {
            let key = (n.to_string(), vec![]);
            if let Some(&id) = self.primitive_types.get(&key) {
                return Ok(Some(id));
            }
            let a = &self.inductives[t];
            let field = &a.ctors[0].fields[i];
            let field = field_of_value(field, t, a.params, i as u32, 0);
            let ty = pi(at_params(t, a.params, 0), field);
            let ty = (a.param_types.iter().rev()).fold(ty, |b, d| pi(d.clone(), b));
            let id = self.input(&ty)?;
            self.primitive_types.insert(key, id);
            return Ok(Some(id));
        }
        if let Some((t, b)) = self.recursor_of(n) {
            let u = match levels {
                [u] if !self.inductives[t].is_prop() => u,
                [] if self.inductives[t].is_prop() => &0,
                _ => return Err(format!("wrong universe arity for {n}")),
            };
            let key = (n.to_string(), levels.to_vec());
            if let Some(&id) = self.primitive_types.get(&key) {
                return Ok(Some(id));
            }
            let ty = self.recursor_type(t, b, *u).expect("an admitted type");
            let id = self.input(&ty)?;
            self.primitive_types.insert(key, id);
            return Ok(Some(id));
        }
        Ok(None)
    }

    /// Iota: the recursor of a block type applied to a constructor
    /// application of that type is the constructor's minor premise at its
    /// fields and the block's recursor at each recursive field. Any value of
    /// a structure is a constructor application, at its projections. A
    /// declared proposition's recursor makes a proof, and is left as it is.
    pub(super) fn reduce_recursor(
        &mut self,
        context: &mut Context,
        head: Id,
        name: &str,
        args: &[Id],
    ) -> Result<Option<Id>> {
        let Some((t, b)) = self.recursor_of(name) else {
            return Ok(None);
        };
        let t = t.to_string();
        if self.inductives[&t].is_prop() {
            return Ok(None);
        }
        let a = Arc::clone(&self.inductives[&t]);
        let n = a.params as usize;
        let blocks = a.blocks() as usize;
        let m = a.all_ctors() as usize;
        let major_at = n + blocks + m;
        if args.len() <= major_at {
            return Ok(None);
        }
        let major = self.whnf(context, args[major_at])?;
        let (ctor, fields) = self.spine(major);
        let known = |k: &Self, c: Id| matches!(k.node(c), Node::Constant(c, _) if k.ctor_of.contains_key(&*c));
        if a.is_structure() && !self.preserve_definitions && !known(self, ctor) {
            let fields = self.projections(&t, &args[..n], major);
            let out = self.apps(args[n + 1], &fields);
            return Ok(Some(self.apps(out, &args[major_at + 1..])));
        }
        let Node::Constant(c, _) = self.node(ctor) else {
            return Ok(None);
        };
        // Use the same constructor index as type lookup. Auxiliary
        // blocks specialize the original constructors in declaration order.
        let Some(&(_, j)) = self.ctor_of.get(&*c) else {
            return Ok(None);
        };
        let Some(ci) = a.ctors_of(b).get(j).filter(|ci| ci.name == *c) else {
            return Ok(None);
        };
        // the arguments of the constructor before its fields: the type's
        // parameters, or the nested type's
        let p = match b {
            0 => n,
            _ => a.aux[b as usize - 1].args.len(),
        };
        if fields.len() != p + ci.fields.len() {
            return Ok(None);
        }
        let Node::Constant(_, levels) = self.node(head) else {
            return Ok(None);
        };
        let levels = self.levels(levels);
        let fixed = &args[..major_at];
        let minor = n + blocks + (a.first_ctor(b) as usize) + j;
        let mut out = self.apps(args[minor], &fields[p..]);
        // The ctor's type at the actual parameters and fields, to read the
        // argument types of a recursive field under functions.
        let ctor_ty = match self.inductive_constant_type(&c, &[])? {
            Some(id) => id,
            None => return Ok(None),
        };
        for (r, rec) in ci.recursive.iter().enumerate() {
            let Some(Recursive {
                block: bt,
                args: ar,
                ..
            }) = *rec
            else {
                continue;
            };
            let rec_head = self.mk_constant(&rec_name(&t, bt), &levels);
            let field = fields[p + r];
            let ih = if ar == 0 {
                let mut xs = fixed.to_vec();
                xs.push(field);
                self.apps(rec_head, &xs)
            } else {
                let mut ty = ctor_ty;
                for _ in &fields[..p + r] {
                    let Node::Pi(_, body) = self.node(ty) else {
                        return Ok(None);
                    };
                    ty = body;
                }
                let Node::Pi(field_ty, _) = self.node(ty) else {
                    return Ok(None);
                };
                let field_ty = self.instantiate(field_ty, &fields[..p + r])?;
                let mut domains = vec![];
                let mut f = field_ty;
                for _ in 0..ar {
                    let Node::Pi(d, b) = self.node(f) else {
                        return Ok(None);
                    };
                    domains.push(d);
                    f = b;
                }
                let mut xs = vec![];
                for x in fixed {
                    xs.push(self.shift(*x, ar, 0)?);
                }
                let mut applied = self.shift(field, ar, 0)?;
                for i in 0..ar {
                    let v = self.intern(Node::Bound(ar - 1 - i));
                    applied = self.app(applied, v);
                }
                xs.push(applied);
                let mut body = self.apps(rec_head, &xs);
                for d in domains.into_iter().rev() {
                    body = self.intern(Node::Lam(d, body));
                }
                body
            };
            out = self.app(out, ih);
        }
        Ok(Some(self.apps(out, &args[major_at + 1..])))
    }
}

#[cfg(test)]
mod tests {
    use super::super::{CheckedLogicEnv, corpus::list_inductive};
    use super::*;

    fn ctor(name: &str, r#type: Term) -> Ctor {
        Ctor {
            name: name.into(),
            r#type,
        }
    }

    #[test]
    fn constructor_names_belong_to_the_whole_block() {
        let mut k = Kernel::default();
        let mut list = list_inductive();
        for name in ["List.nil", "List.rec"] {
            list.ctors[1].name = name.into();
            assert_eq!(
                k.admit_inductive(&list).unwrap_err(),
                format!("duplicate logical definition {name}")
            );
            assert!(k.inductive_of("List").is_none());
        }
        k.admit_inductive(&list_inductive()).unwrap();
    }

    #[test]
    fn semantic_records_do_not_resize_into_their_payload_universe() {
        let record = || constant("Record", vec![]);
        let mut decl = Inductive {
            after: None,
            name: "Record".into(),
            params: 0,
            r#type: Term::Sort { level: 2 },
            ctors: vec![ctor(
                "Record.mk",
                pi(Term::Sort { level: 1 }, pi(bound(0), record())),
            )],
        };
        let mut env = CheckedLogicEnv::with_inductives(&[decl.clone()], vec![]).unwrap();
        let pack = |ty, x| app(app(constant("Record.mk", vec![]), ty), x);
        let nat = constant("Nat", vec![]);
        let zero = constant("Nat.zero", vec![]);
        let value = pack(nat, zero);
        env.check(value.clone(), record()).unwrap();
        assert!(env.check(pack(record(), value), record()).is_err());

        // Even a well-typed constructor cannot quantify over its own universe.
        decl.r#type = Term::Sort { level: 1 };
        assert!(CheckedLogicEnv::with_inductives(&[decl.clone()], vec![]).is_err());
        decl.r#type = Term::Sort { level: 2 };
        decl.ctors[0].r#type = pi(Term::Sort { level: 2 }, record());
        assert!(CheckedLogicEnv::with_inductives(&[decl], vec![]).is_err());
    }

    #[test]
    fn a_small_claim_can_index_a_large_stake_without_resizing_it() {
        let small = Term::Sort { level: 1 };
        let large = Term::Sort { level: 2 };
        let head = |name| constant(name, vec![]);
        let claim = Inductive {
            after: None,
            name: "Claim".into(),
            params: 2,
            r#type: pi(large.clone(), pi(small.clone(), small.clone())),
            ctors: vec![ctor(
                "Claim.mk",
                pi(
                    large,
                    pi(small.clone(), apps(head("Claim"), [bound(1), bound(0)])),
                ),
            )],
        };
        let mut env = CheckedLogicEnv::with_inductives(&[claim], vec![]).unwrap();
        let at = |name, issuer| apps(head(name), [small.clone(), head(issuer)]);
        env.check(at("Claim", "Nat"), small.clone()).unwrap();
        env.check(at("Claim.mk", "Nat"), at("Claim", "Nat"))
            .unwrap();
        assert!(
            env.check(at("Claim.mk", "Nat"), at("Claim", "Bool"))
                .is_err()
        );
        assert!(env.check(small.clone(), small).is_err());
    }

    #[test]
    fn semantic_extensionality_is_for_maps_with_small_keys_and_large_values() {
        let mut env = CheckedLogicEnv::new(vec![]).unwrap();
        let ext = super::super::prelude::signature("semanticFunext", &[]).unwrap();
        env.check(constant("semanticFunext", vec![]), ext.clone())
            .unwrap();
        assert!(env.check(constant("funext", vec![]), ext).is_err());
        let wrong = app(constant("semanticFunext", vec![]), Term::Sort { level: 1 });
        assert!(env.infer(wrong).is_err());
    }

    /// One constructor and no recursive field is a structure, with Lean's
    /// eta rule; a type that mentions itself has none.
    #[test]
    fn a_structure_is_its_constructor_at_its_fields() {
        let pair = Inductive {
            name: "Pair".into(),
            params: 0,
            r#type: Term::Sort { level: 1 },
            after: None,
            ctors: vec![ctor(
                "Pair.mk",
                pi(
                    constant("Nat", vec![]),
                    pi(constant("Nat", vec![]), constant("Pair", vec![])),
                ),
            )],
        };
        let mut chain = pair.clone();
        chain.name = "Chain".into();
        chain.ctors[0] = ctor(
            "Chain.mk",
            pi(
                constant("Chain", vec![]),
                pi(constant("Nat", vec![]), constant("Chain", vec![])),
            ),
        );
        let mut env = CheckedLogicEnv::with_inductives(&[pair, chain], vec![]).unwrap();
        // `(x : T) : rec (fun _ => T) (fun a b [ih] => mk a b) x = x`
        let mut same = |t: &str, first: &str, hypothesis: bool| {
            let c = |n: String| constant(&n, vec![]);
            let ty = || constant(t, vec![]);
            let lam = |domain: Term, body: Term| Term::Lam {
                domain: Box::new(domain),
                body: Box::new(body),
            };
            let by = u32::from(hypothesis);
            let made = apps(c(format!("{t}.mk")), [bound(1 + by), bound(by)]);
            let made = if hypothesis { lam(ty(), made) } else { made };
            let arm = lam(constant(first, vec![]), lam(constant("Nat", vec![]), made));
            let rec = constant(&format!("{t}.rec"), vec![1]);
            let read = apps(rec, [lam(ty(), ty()), arm, bound(0)]);
            let eq = apps(constant("Eq", vec![1]), [ty(), read, bound(0)]);
            let refl = apps(constant("Eq.refl", vec![1]), [ty(), bound(0)]);
            env.check(lam(ty(), refl), pi(ty(), eq)).is_ok()
        };
        assert!(same("Pair", "Nat", false));
        assert!(!same("Chain", "Chain", true));
    }

    /// A nested occurrence (the type as an argument of another inductive)
    /// is an auxiliary type of the block, after the other type; its
    /// recursor is `Rose.rec_1`.
    #[test]
    fn a_nested_occurrence_is_admitted_after_the_other_type() {
        let rose = Inductive {
            name: "Rose".into(),
            params: 0,
            r#type: Term::Sort { level: 1 },
            after: None,
            ctors: vec![
                ctor("Rose.leaf", constant("Rose", vec![])),
                ctor(
                    "Rose.node",
                    pi(
                        app(constant("List", vec![]), constant("Rose", vec![])),
                        constant("Rose", vec![]),
                    ),
                ),
            ],
        };
        let mut k = Kernel::default();
        k.admit_inductive(&list_inductive()).unwrap();
        let mut collision = rose.clone();
        collision.ctors[0].name = "Rose.rec_1".into();
        assert_eq!(
            k.admit_inductive(&collision).unwrap_err(),
            "duplicate logical definition Rose.rec_1"
        );
        assert!(k.inductive_of("Rose").is_none());
        assert!(k.inductive_of("Rose.node").is_none());
        k.admit_inductive(&rose).unwrap();
        assert_eq!(k.recursor_of("Rose.rec_1"), Some(("Rose", 1)));
        assert!(k.recursor_of("Rose.rec_+1").is_none());

        let env = CheckedLogicEnv::with_inductives(&[list_inductive(), rose.clone()], vec![]);
        assert!(env.is_ok(), "{:?}", env.err());
        let e = CheckedLogicEnv::with_inductives(&[rose, list_inductive()], vec![])
            .err()
            .unwrap();
        assert!(e.contains("unknown logical constant List"), "{e}");
    }
}

//! Inductive types admitted by a request (RFC 0031): checked, then added
//! with their constructors and recursor, whose iota reduction applies the
//! recursor to a constructor application.
//!
//! Admitted now: a type in `Type` with parameters and no indices, whose
//! constructors' fields are strictly positive: a field either does not
//! mention the type, or is the type at its parameters, possibly under
//! function arguments that do not mention it. Not yet: mutual and nested
//! types (RFC 0031's auxiliary blocks), and a type with one constructor and
//! no recursive field, which Lean treats as a structure, with eta rules this
//! kernel does not have: such a value is a record of the logic's shapes.

use super::{Context, Id, Kernel, Node, Result, Term};
use serde::{Deserialize, Serialize};

/// A constructor: its name `T.c` and its closed type, a Pi type over the
/// type's parameters then its fields, ending in the type at its parameters.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Ctor {
    pub name: String,
    pub r#type: Term,
}

/// An inductive type: its type is a Pi type over `params` parameters ending
/// in `Type`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Inductive {
    pub name: String,
    pub params: u32,
    pub r#type: Term,
    pub ctors: Vec<Ctor>,
}

/// An admitted inductive type.
#[derive(Clone)]
pub(super) struct Admitted {
    params: u32,
    /// The parameters' types, each under the parameters before it.
    param_types: Vec<Term>,
    ctors: Vec<AdmittedCtor>,
}

#[derive(Clone)]
struct AdmittedCtor {
    name: String,
    /// The fields' types, each under the parameters and the fields before
    /// it.
    fields: Vec<Term>,
    /// For each field, `Some(m)` when it is recursive: the type at its
    /// parameters under `m` function arguments.
    recursive: Vec<Option<u32>>,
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

fn mentions(t: &Term, name: &str) -> bool {
    match t {
        Term::Constant { name: n, .. } => n == name,
        Term::App { r#fn: a, arg: b }
        | Term::Lam { domain: a, body: b }
        | Term::Pi { domain: a, body: b } => mentions(a, name) || mentions(b, name),
        Term::LetE {
            r#type,
            value,
            body,
        } => mentions(r#type, name) || mentions(value, name) || mentions(body, name),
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
            || self.inductive_of(n).is_some()
            || super::prelude::arity(n).is_some()
    }

    /// The inductive type a constant of an admitted inductive belongs to:
    /// the type itself, one of its constructors, or its recursor.
    pub(super) fn inductive_of(&self, n: &str) -> Option<&str> {
        if self.inductives.contains_key(n) {
            return Some(self.inductives.get_key_value(n)?.0);
        }
        if let Some(t) = n.strip_suffix(".rec")
            && self.inductives.contains_key(t)
        {
            return Some(self.inductives.get_key_value(t)?.0);
        }
        self.ctor_of.get(n).map(|(t, _)| t.as_str())
    }

    /// Check and add an inductive type (RFC 0031).
    pub(super) fn admit_inductive(&mut self, i: &Inductive) -> Result<()> {
        let names = std::iter::once(i.name.clone())
            .chain(std::iter::once(format!("{}.rec", i.name)))
            .chain(i.ctors.iter().map(|c| c.name.clone()));
        for n in names {
            if self.name_taken(&n) {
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
        if sort != (Term::Sort { level: 1 }) {
            return Err("an inductive type is not in Type, or has indices".into());
        }
        // The type is known while its constructors are checked.
        self.inductives.insert(
            i.name.clone(),
            Admitted {
                params: i.params,
                param_types: param_types.clone(),
                ctors: vec![],
            },
        );
        self.inductive_types.insert(i.name.clone(), ty);
        let checked = self.admit_ctors(i, &param_types);
        let ctors = match checked {
            Ok(ctors) => ctors,
            Err(e) => {
                self.inductives.remove(&i.name);
                self.inductive_types.remove(&i.name);
                return Err(e);
            }
        };
        if let [only] = &ctors[..]
            && only.recursive.iter().all(Option::is_none)
        {
            self.inductives.remove(&i.name);
            self.inductive_types.remove(&i.name);
            return Err("a structure is a record, not an inductive type".into());
        }
        for (k, c) in ctors.iter().enumerate() {
            self.ctor_of.insert(c.name.clone(), (i.name.clone(), k));
        }
        if let Some(a) = self.inductives.get_mut(&i.name) {
            a.ctors = ctors;
        }
        Ok(())
    }

    fn admit_ctors(&mut self, i: &Inductive, param_types: &[Term]) -> Result<Vec<AdmittedCtor>> {
        let n = i.params;
        let mut out = vec![];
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
            if result != at_params(&i.name, n, k) {
                return Err(format!(
                    "the constructor {} does not make the type at its parameters",
                    c.name
                ));
            }
            // Each field: its universe, and strict positivity.
            let mut context = Context::default();
            for p in param_types {
                let p = self.input(p)?;
                self.bind(&mut context, p);
            }
            let mut recursive = vec![];
            for (r, f) in fields.iter().enumerate() {
                let fid = self.input(f)?;
                if self.sort_of(&mut context, fid)? > 1 {
                    return Err(format!("a field of {} is too large for Type", c.name));
                }
                recursive.push(if mentions(f, &i.name) {
                    let (args, head) = all_binders(f);
                    let m = args.len() as u32;
                    if args.iter().any(|a| mentions(a, &i.name))
                        || head != at_params(&i.name, n, r as u32 + m)
                    {
                        return Err(format!(
                            "a field of {} is not strictly positive in {}",
                            c.name, i.name
                        ));
                    }
                    Some(m)
                } else {
                    None
                });
                self.bind(&mut context, fid);
            }
            out.push(AdmittedCtor {
                name: c.name.clone(),
                fields,
                recursive,
            });
        }
        Ok(out)
    }

    /// The type of the recursor of `t` at the motive's universe `u`, of
    /// Lean 4's shape: the parameters, the motive, one minor premise per
    /// constructor, the major premise.
    pub(super) fn recursor_type(&self, t: &str, u: u32) -> Option<Term> {
        let a = self.inductives.get(t)?;
        let n = a.params;
        let m = a.ctors.len() as u32;
        // Depth counts binders from the outside: the parameters are 0..n,
        // the motive is n, minor j is n + 1 + j, the major n + 1 + m.
        let var = |level: u32, depth: u32| bound(depth - 1 - level);
        let motive_ty = pi(at_params(t, n, 0), Term::Sort { level: u });
        let mut binders = a.param_types.clone();
        binders.push(motive_ty);
        for (j, c) in a.ctors.iter().enumerate() {
            let base = n + 1 + j as u32;
            let k = c.fields.len() as u32;
            // The fields, moved under the motive and the minors before.
            let fields: Vec<Term> = c
                .fields
                .iter()
                .enumerate()
                .map(|(r, f)| lift(f, 1 + j as u32, r as u32))
                .collect();
            let mut minor_binders = fields.clone();
            let rec: Vec<(usize, u32)> = c
                .recursive
                .iter()
                .enumerate()
                .filter_map(|(r, x)| x.map(|m| (r, m)))
                .collect();
            for (q, (r, ar)) in rec.iter().enumerate() {
                // The hypothesis for field r, at depth base + k + q.
                let depth = base + k + q as u32;
                let (args, _) = all_binders(&fields[*r]);
                // The field's argument types, moved from depth base + r to
                // depth base + k + q.
                let args: Vec<Term> = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| lift(a, depth - (base + *r as u32), i as u32))
                    .collect();
                let field = var(base + *r as u32, depth + ar);
                let applied = apps(lift(&field, 0, 0), (0..*ar).map(|i| bound(ar - 1 - i)));
                let body = app(var(n, depth + ar), applied);
                minor_binders.push(args.into_iter().rev().fold(body, |b, d| pi(d, b)));
            }
            let depth = base + k + rec.len() as u32;
            let made = apps(
                constant(&c.name, vec![]),
                (0..n)
                    .map(|p| var(p, depth))
                    .chain((0..k).map(|r| var(base + r, depth))),
            );
            let result = app(var(n, depth), made);
            binders.push(
                minor_binders
                    .into_iter()
                    .rev()
                    .fold(result, |b, d| pi(d, b)),
            );
        }
        let depth = n + 1 + m;
        binders.push(apps(constant(t, vec![]), (0..n).map(|p| var(p, depth))));
        let result = app(var(n, depth + 1), bound(0));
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
            let made = at_params(&t, a.params, c.fields.len() as u32);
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
        if let Some(t) = n.strip_suffix(".rec")
            && self.inductives.contains_key(t)
        {
            let [u] = levels else {
                return Err(format!("wrong universe arity for {n}"));
            };
            let key = (n.to_string(), levels.to_vec());
            if let Some(&id) = self.primitive_types.get(&key) {
                return Ok(Some(id));
            }
            let ty = self.recursor_type(t, *u).expect("an admitted type");
            let id = self.input(&ty)?;
            self.primitive_types.insert(key, id);
            return Ok(Some(id));
        }
        Ok(None)
    }

    /// Iota: the recursor of an admitted type applied to a constructor
    /// application is the constructor's minor premise at its fields and
    /// the recursor at each recursive field.
    pub(super) fn reduce_recursor(
        &mut self,
        context: &mut Context,
        head: Id,
        name: &str,
        args: &[Id],
    ) -> Result<Option<Id>> {
        let Some(t) = name.strip_suffix(".rec") else {
            return Ok(None);
        };
        let Some(a) = self.inductives.get(t).cloned() else {
            return Ok(None);
        };
        let n = a.params as usize;
        let m = a.ctors.len();
        let major_at = n + 1 + m;
        if args.len() <= major_at {
            return Ok(None);
        }
        let major = self.whnf(context, args[major_at])?;
        let (ctor, fields) = self.spine(major);
        let Node::Constant(c, _) = self.node(ctor).clone() else {
            return Ok(None);
        };
        let Some(j) = a.ctors.iter().position(|x| x.name == c) else {
            return Ok(None);
        };
        let ci = &a.ctors[j];
        if fields.len() != n + ci.fields.len() {
            return Ok(None);
        }
        let fixed = &args[..major_at];
        let mut out = self.apps(args[n + 1 + j], &fields[n..]);
        // The ctor's type at the actual parameters and fields, to read the
        // argument types of a recursive field under functions.
        let ctor_ty = match self.inductive_constant_type(&c, &[])? {
            Some(id) => id,
            None => return Ok(None),
        };
        for (r, rec) in ci.recursive.iter().enumerate() {
            let Some(ar) = *rec else { continue };
            let field = fields[n + r];
            let ih = if ar == 0 {
                let mut xs = fixed.to_vec();
                xs.push(field);
                self.apps(head, &xs)
            } else {
                let mut ty = ctor_ty;
                for x in &fields[..n + r] {
                    let Node::Pi(_, body) = self.node(ty).clone() else {
                        return Ok(None);
                    };
                    ty = self.subst(body, *x, 0)?;
                }
                let Node::Pi(field_ty, _) = self.node(ty).clone() else {
                    return Ok(None);
                };
                let mut domains = vec![];
                let mut f = field_ty;
                for _ in 0..ar {
                    let Node::Pi(d, b) = self.node(f).clone() else {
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
                let mut body = self.apps(head, &xs);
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

    /// One constructor and no recursive field is a structure, which Lean
    /// gives eta rules this kernel does not have: refused, as a record of
    /// the logic's shapes stands for it.
    #[test]
    fn a_structure_is_not_admitted() {
        let pair = Inductive {
            name: "Pair".into(),
            params: 0,
            r#type: Term::Sort { level: 1 },
            ctors: vec![ctor(
                "Pair.mk",
                pi(
                    constant("Nat", vec![]),
                    pi(constant("Nat", vec![]), constant("Pair", vec![])),
                ),
            )],
        };
        let e = CheckedLogicEnv::with_inductives(&[pair], vec![])
            .err()
            .unwrap();
        assert!(e.contains("structure"), "{e}");
    }

    /// A nested occurrence (the type as an argument of another inductive)
    /// waits on RFC 0031's auxiliary types.
    #[test]
    fn a_nested_occurrence_is_not_admitted_yet() {
        let rose = Inductive {
            name: "Rose".into(),
            params: 0,
            r#type: Term::Sort { level: 1 },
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
        let e = CheckedLogicEnv::with_inductives(&[list_inductive(), rose], vec![])
            .err()
            .unwrap();
        assert!(e.contains("strictly positive"), "{e}");
    }
}

//! Proofs that stand inside a proposition (`logic.hole`): in
//! `@(b <= a ==> sub(a, b) === 0)`, that `b <= a` holds at the call of `sub`.
//!
//! A proposition is read in more places than one, and before any proof is
//! searched for. So each proof in it is taken out, to a fact over the variables
//! around the place that needs it, and the proposition names that fact there.
//! The proof is searched for once, and each reader of the proposition has the
//! same term.
//!
//! In the signature of a logic fn the fact is a definition ([`Signature`]). In
//! a run-time body it is a `let` before the statement that has the proposition
//! (`Body::logic_with_openings`).

use super::holes::{self, Hole};
use super::{LogicDef, R, search, unsupported};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::tree as t_;
use proverb_typed as t;

/// What stands around a proof: a variable, or a `let` and its value.
enum Around {
    Variable(c::TmTree),
    Let(c::TmTree, c::TmTree),
}

/// A proof taken out of a proposition.
pub(super) struct Lifted {
    pub id: u32,
    pub name: String,
    /// What it proves, over the variables around it.
    pub ty: c::TmTree,
    /// The function of those variables that leaves the proof to the search.
    pub value: c::TmTree,
}

/// The walk of one proposition.
pub(super) struct Lift<'a> {
    /// The name of the fact for the proof with this id, after as many others.
    name: &'a dyn Fn(u32, usize) -> String,
    /// The fact with this name.
    fact: &'a dyn Fn(&str) -> c::TmTree,
    /// Whether to take out a proof under no variable too.
    outermost: bool,
    around: Vec<Around>,
    lifted: Vec<Lifted>,
}

impl<'a> Lift<'a> {
    pub(super) fn new(
        name: &'a dyn Fn(u32, usize) -> String,
        fact: &'a dyn Fn(&str) -> c::TmTree,
    ) -> Self {
        Lift {
            name,
            fact,
            outermost: false,
            around: vec![],
            lifted: vec![],
        }
    }

    /// `t` with the facts in place of its proofs, and those facts. None where
    /// a proof stands in a form that the walk does not look under.
    pub(super) fn run(mut self, t: &c::TmTree) -> Option<(c::TmTree, Vec<Lifted>)> {
        let t = self.term(t)?;
        Some((t, self.lifted))
    }

    fn term(&mut self, t: &c::TmTree) -> Option<c::TmTree> {
        use c::TmTree as T;
        Some(match t {
            T::LetE { ty, value, body }
                if let T::Hole { id } = **value
                    && matches!(**body, T::Bound { i: 0 }) =>
            {
                let goal = self.term(ty)?;
                match self.around.is_empty() && !self.outermost {
                    true => holes::written(goal, id),
                    false => self.lift(goal, id),
                }
            }
            T::Pi { domain, body } => {
                let domain = self.term(domain)?;
                let body = self.under(Around::Variable(domain.clone()), body)?;
                t_::pi(domain, body)
            }
            T::Lam { domain, body } => {
                let domain = self.term(domain)?;
                let body = self.under(Around::Variable(domain.clone()), body)?;
                t_::lam(domain, body)
            }
            T::LetE { ty, value, body } => {
                let (ty, value) = (self.term(ty)?, self.term(value)?);
                let body = self.under(Around::Let(ty.clone(), value.clone()), body)?;
                let_(ty, value, body)
            }
            T::App { f, a } => t_::app(self.term(f)?, self.term(a)?),
            T::IsBool { t, value } => T::IsBool {
                t: Box::new(self.term(t)?),
                value: *value,
            },
            T::Field { t, f } => T::Field {
                t: Box::new(self.term(t)?),
                f: f.clone(),
            },
            // a current value has a number too, but no proof
            t if t.holes().iter().all(|(_, now)| now.is_some()) => t.clone(),
            _ => return None,
        })
    }

    fn under(&mut self, around: Around, body: &c::TmTree) -> Option<c::TmTree> {
        self.around.push(around);
        let body = self.term(body);
        self.around.pop();
        body
    }

    fn lift(&mut self, goal: c::TmTree, id: u32) -> c::TmTree {
        let mut value = holes::written(goal.clone(), id);
        let mut ty = goal;
        for around in self.around.iter().rev() {
            (ty, value) = match around {
                Around::Variable(d) => (t_::pi(d.clone(), ty), t_::lam(d.clone(), value)),
                Around::Let(d, v) => (
                    let_(d.clone(), v.clone(), ty),
                    let_(d.clone(), v.clone(), value),
                ),
            };
        }
        // a proof in the goal of another stands in the proposition twice
        let same = (self.lifted.iter()).find(|other| other.id == id && other.ty == ty);
        let name = match same {
            Some(other) => other.name.clone(),
            None => {
                let name = (self.name)(id, self.lifted.len());
                let lifted = Lifted {
                    id,
                    name: name.clone(),
                    ty,
                    value,
                };
                self.lifted.push(lifted);
                name
            }
        };
        let depth = self.around.len();
        let variables = (self.around.iter().enumerate())
            .filter(|(_, around)| matches!(around, Around::Variable(_)))
            .map(|(at, _)| t_::bound((depth - 1 - at) as u32));
        t_::apps((self.fact)(&name), variables)
    }
}

fn let_(ty: c::TmTree, value: c::TmTree, body: c::TmTree) -> c::TmTree {
    c::TmTree::LetE {
        ty: Box::new(ty),
        value: Box::new(value),
        body: Box::new(body),
    }
}

/// Between a logic fn's name and the number of a proof in its signature.
const STATED: &str = ".stated.";

/// The logic fn whose signature has the proof that `name` defines.
pub(super) fn stated_by(name: &str) -> Option<&str> {
    name.split_once(STATED).map(|(f, _)| f)
}

/// The parts of a logic fn's signature, from the first parameter to the
/// result, and the definitions for the proofs taken out of them.
pub(super) struct Signature<'a> {
    node: t::NodeId,
    path: &'a str,
    /// The fn's type parameters and their evidence, which stand by name in its
    /// signature.
    generic: &'a [(String, c::TmTree)],
    /// The names of the parameters after those, for messages.
    names: Vec<String>,
    parameters: Vec<c::TmTree>,
    proofs: Vec<(String, LogicDef)>,
}

impl<'a> Signature<'a> {
    pub(super) fn new(node: t::NodeId, path: &'a str, generic: &'a [(String, c::TmTree)]) -> Self {
        Signature {
            node,
            path,
            generic,
            names: vec![],
            parameters: vec![],
            proofs: vec![],
        }
    }

    /// The type `ty` of the next part, over the parameters before it, without
    /// the proofs `holes` that it leaves.
    pub(super) fn part(&mut self, ty: c::TmTree, holes: Option<Vec<Hole>>) -> R<c::TmTree> {
        let holes = holes.unwrap_or_default();
        let Some(first) = holes.first() else {
            return Ok(ty);
        };
        let taken = self.proofs.len();
        let name = |_: u32, others: usize| format!("{}{STATED}{}", self.path, taken + others);
        let fact = |name: &str| {
            let generic = self.generic.iter().map(|(x, _)| t_::var(x));
            t_::apps(t_::c(name, &[]), generic)
        };
        let mut lift = Lift::new(&name, &fact);
        lift.outermost = true;
        lift.around = (self.parameters.iter().cloned())
            .map(Around::Variable)
            .collect();
        let Some((ty, lifted)) = lift.run(&ty) else {
            return unsupported(first.node, "a proof under this form in a signature");
        };
        let mut proofs = vec![];
        for proof in lifted {
            let Some(hole) = holes.iter().find(|h| h.id == proof.id) else {
                return unsupported(self.node, "a proof of another declaration");
            };
            let (mut ty, mut value) = (proof.ty, proof.value);
            for (x, domain) in self.generic.iter().rev() {
                let (Some(over_ty), Some(over_value)) = (
                    search::abstract_var(&ty, x, 0),
                    search::abstract_var(&value, x, 0),
                ) else {
                    return unsupported(hole.node, "a proof in this generic signature");
                };
                ty = t_::pi(domain.clone(), over_ty);
                value = t_::lam(domain.clone(), over_value);
            }
            let names = (self.generic.iter().map(|(x, _)| x)).chain(&self.names);
            let def = LogicDef::proof(ty, value, hole.clone(), names.cloned().collect());
            proofs.push((proof.name, def));
        }
        self.proofs.extend(proofs);
        Ok(ty)
    }

    /// The parts after this stand over a parameter `name` of type `ty`.
    pub(super) fn parameter(&mut self, name: String, ty: c::TmTree) {
        self.names.push(name);
        self.parameters.push(ty);
    }

    pub(super) fn finish(self) -> Vec<(String, LogicDef)> {
        self.proofs
    }
}

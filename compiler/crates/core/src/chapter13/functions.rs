//! Canonical storage for callable declarations during checking. Program
//! remains the lossless interchange and construction format: it can express
//! duplicates, orphan bodies and declarations still under construction.
use super::{FnSig, Program, Stmt};
use crate::intern::FxMap;
use std::collections::hash_map::Entry;
use std::sync::OnceLock;

pub(super) struct Function<'p> {
    name: &'p str,
    pub sig: &'p FnSig,
    /// Ordinary signatures are tracked individually by incremental replay.
    /// Inline declarations are part of the frozen environment instead.
    pub signature: Option<usize>,
    pub body: Option<(Slot, &'p Stmt)>,
}

/// The index owns positions, never references into a particular program.
/// It can be used again after the checker proves the same name, signature
/// and body positions, and the same implementations. Ordinary construction
/// still validates duplicates.
pub struct Directory {
    names: FxMap<String, usize>,
    slots: Vec<Option<Slot>>,
    order: Vec<usize>,
    scopes: OnceLock<FxMap<String, ScopeMember>>,
}

/// What a function is to the implementations of the scope traits
/// (`core.check.enter`).
#[derive(Default)]
pub(super) struct ScopeMember {
    /// the first implementation that names it for `enter`
    pub enter: Option<usize>,
    /// that one names it for `exit`
    pub exit: bool,
}

/// `r#trait` is the language item `scope` or `scope_mut`
/// (`Kernel.isScopeTrait`).
pub(super) fn is_scope_trait(p: &Program, r#trait: &str) -> bool {
    [&p.scope_trait, &p.scope_trait_mut]
        .into_iter()
        .any(|t| t.as_deref() == Some(r#trait))
}

fn scope_members(p: &Program) -> FxMap<String, ScopeMember> {
    let mut members: FxMap<String, ScopeMember> = FxMap::default();
    for (i, d) in p.impls.iter().enumerate() {
        if !is_scope_trait(p, &d.r#trait) {
            continue;
        }
        for (member, function) in &d.members {
            match member.as_str() {
                "enter" => {
                    let known = members.entry(function.clone()).or_default();
                    known.enter.get_or_insert(i);
                }
                "exit" => members.entry(function.clone()).or_default().exit = true,
                _ => {}
            }
        }
    }
    members
}

impl Directory {
    /// Ordinary slots only. This requires neither a decoded signature
    /// nor a body. Inline erased functions have no ordinary positions.
    pub fn positions(&self, name: &str) -> Option<(usize, Option<usize>)> {
        let &id = self.names.get(name)?;
        let body = self.slots.get(id)?.map(|slot| {
            let Slot::Ordinary(i) = slot else {
                unreachable!()
            };
            i
        });
        Some((id, body))
    }
}

pub struct Functions<'p> {
    p: &'p Program,
    pub(super) directory: std::sync::Arc<Directory>,
    pub(super) duplicate: Option<String>,
    pub(super) body_error: Option<(&'p str, &'static str)>,
}

impl<'p> Functions<'p> {
    pub fn new(p: &'p Program) -> Self {
        let mut names = FxMap::default();
        names.reserve(p.fns.len() + p.erased_fns.len());
        let mut duplicate = None;
        for (i, n) in p
            .fns
            .names()
            .chain(p.erased_fns.iter().map(|r| &r.0))
            .enumerate()
        {
            match names.entry(n.clone()) {
                Entry::Vacant(e) => {
                    e.insert(i);
                }
                Entry::Occupied(e) => {
                    duplicate.get_or_insert_with(|| e.key().clone());
                }
            }
        }
        let mut slots = vec![None; p.fns.len()];
        let mut order = Vec::with_capacity(p.bodies.len());
        let mut body_error = None;
        for (i, n) in p.bodies.names().enumerate() {
            let Some(&id) = names.get(n).filter(|&&id| id < p.fns.len()) else {
                body_error.get_or_insert((n, "a body with no signature"));
                continue;
            };
            if slots[id].is_some() {
                body_error.get_or_insert((n, "duplicate function body"));
                continue;
            }
            slots[id] = Some(Slot::Ordinary(i));
            order.push(id);
        }
        Self {
            p,
            directory: std::sync::Arc::new(Directory {
                names,
                slots,
                order,
                scopes: OnceLock::new(),
            }),
            duplicate,
            body_error,
        }
    }

    pub fn into_positions(self) -> super::check::FunctionPositions {
        self.directory
    }

    pub(super) fn retained(p: &'p Program, directory: std::sync::Arc<Directory>) -> Self {
        Self {
            p,
            directory,
            duplicate: None,
            body_error: None,
        }
    }

    fn row(&self, id: usize) -> Function<'p> {
        if let Some((name, sig)) = self.p.fns.get(id) {
            let body = self.directory.slots[id].map(|slot| {
                let Slot::Ordinary(i) = slot else {
                    unreachable!()
                };
                (slot, &self.p.bodies[i].1)
            });
            Function {
                name,
                sig,
                signature: Some(id),
                body,
            }
        } else {
            let i = id - self.p.fns.len();
            let (name, (sig, body)) = &self.p.erased_fns[i];
            Function {
                name,
                sig,
                signature: None,
                body: body.as_ref().map(|b| (Slot::Erased(i), b)),
            }
        }
    }

    pub(super) fn scope_member(&self, name: &str) -> Option<&ScopeMember> {
        self.directory
            .scopes
            .get_or_init(|| scope_members(self.p))
            .get(name)
    }

    pub fn runtime(&self, name: &str) -> Option<(&'p FnSig, Option<&'p Stmt>)> {
        let row = self.ordinary_by_name(name)?;
        (!row.sig.erased).then(|| (row.sig, row.body.map(|(_, b)| b)))
    }
    pub fn runtime_names(&self) -> impl Iterator<Item = &'p str> + '_ {
        self.ordinary()
            .filter_map(|(n, s, _)| (!s.erased).then_some(n))
    }
    pub(super) fn ordinary_by_name(&self, name: &str) -> Option<Function<'p>> {
        self.get(name).filter(|r| r.signature.is_some())
    }
    pub(super) fn get(&self, name: &str) -> Option<Function<'p>> {
        self.directory.names.get(name).map(|&id| self.row(id))
    }
    pub(super) fn ordinary(&self) -> impl Iterator<Item = (&'p str, &'p FnSig, bool)> + '_ {
        self.p
            .fns
            .iter()
            .enumerate()
            .map(|(i, (name, sig))| (name.as_str(), sig, self.directory.slots[i].is_some()))
    }
    pub(super) fn defined(&self) -> Vec<bool> {
        self.directory.slots.iter().map(Option::is_some).collect()
    }
    pub(super) fn admission(
        &self,
    ) -> impl Iterator<Item = (usize, (&'p str, &'p FnSig, bool))> + '_ {
        self.p
            .fns
            .admission()
            .map(|(i, (n, s))| (i, (n.as_str(), s, self.directory.slots[i].is_some())))
    }
    pub(super) fn admission_signatures(&self) -> impl Iterator<Item = (&str, &FnSig)> {
        self.admission()
            .map(|(_, (n, s, _))| (n, s))
            .chain(self.erased().map(|(n, s, _)| (n, s)))
    }
    pub(super) fn erased(
        &self,
    ) -> impl Iterator<Item = (&'p str, &'p FnSig, Option<&'p Stmt>)> + '_ {
        self.p
            .erased_fns
            .iter()
            .map(|(n, (s, b))| (n.as_str(), s, b.as_ref()))
    }
    fn ordinary_bodies(&self, checked: usize) -> impl Iterator<Item = Function<'p>> + '_ {
        // Non-erased library bodies have no cycle checks or client jobs.
        self.directory
            .order
            .iter()
            .enumerate()
            .filter(move |&(i, &id)| i >= checked || self.p.fns.erased(id))
            .map(|(_, &id)| self.row(id))
    }
    fn inline_bodies(&self) -> impl Iterator<Item = Function<'p>> + '_ {
        (0..self.p.erased_fns.len()).map(|i| self.row(self.p.fns.len() + i))
    }
    pub(super) fn ordinary_job(&self, i: usize) -> Body<'p> {
        let r = self.row(self.directory.order[i]);
        let (slot, body) = r.body.unwrap();
        Body {
            signature: r.signature,
            slot,
            name: r.name,
            sig: r.sig,
            body,
            checked: false,
        }
    }
    /// The diagnostic order starts with inline bodies.
    pub(super) fn jobs<'a>(
        &'a self,
        base: Option<&'a Program>,
    ) -> impl Iterator<Item = Body<'p>> + 'a {
        self.inline_bodies()
            .chain(self.ordinary_bodies(base.map_or(0, |p| p.bodies.len())))
            .filter_map(move |r| {
                let (slot, body) = r.body?;
                let checked = base.is_some_and(|p| match slot {
                    Slot::Erased(i) => i < p.erased_fns.len(),
                    Slot::Ordinary(i) => i < p.bodies.len(),
                });
                Some(Body {
                    signature: r.signature,
                    slot,
                    name: r.name,
                    sig: r.sig,
                    body,
                    checked,
                })
            })
    }
}

// Positions are local to this exact input. They never cross the checker
// API. Only callers asking for the external format need owned names.
#[derive(Clone, Copy)]
pub(super) enum Slot {
    Ordinary(usize),
    Erased(usize),
}

impl Slot {
    pub fn body_mut(self, p: &mut Program) -> &mut Stmt {
        match self {
            Self::Ordinary(i) => &mut p.bodies[i].1,
            Self::Erased(i) => p.erased_fns[i].1.1.as_mut().expect("admitted erased body"),
        }
    }

    pub fn name(self, p: &Program) -> &str {
        match self {
            Self::Ordinary(i) => &p.bodies[i].0,
            Self::Erased(i) => &p.erased_fns[i].0,
        }
    }
}

/// Normalize the two serialized body representations before checking any
/// calls. No declaration can shadow another source of callable signatures.
pub(super) struct Body<'a> {
    pub signature: Option<usize>,
    pub slot: Slot,
    pub name: &'a str,
    pub sig: &'a FnSig,
    pub body: &'a Stmt,
    pub checked: bool,
}

impl Program {
    /// A single visit to each serialized body, even before admission.
    pub fn function_bodies_mut(&mut self) -> impl Iterator<Item = (&str, &mut Stmt)> {
        self.bodies.iter_mut().map(|(n, b)| (n.as_str(), b)).chain(
            self.erased_fns
                .iter_mut()
                .filter_map(|(n, (_, b))| Some((n.as_str(), b.as_mut()?))),
        )
    }
}

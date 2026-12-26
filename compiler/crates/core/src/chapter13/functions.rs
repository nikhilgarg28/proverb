//! Canonical storage for callable declarations during checking. Program
//! remains the lossless interchange and construction format: it can express
//! duplicates, orphan bodies and declarations still under construction.
use super::{FnSig, Program, Stmt};
use crate::intern::FxMap;
use std::collections::hash_map::Entry;

pub(super) struct Function<'p> {
    name: &'p str,
    pub sig: &'p FnSig,
    /// Ordinary signatures are tracked individually by incremental replay.
    /// Inline declarations are part of the frozen environment instead.
    pub signature: Option<usize>,
    pub body: Option<(Slot, &'p Stmt)>,
}

/// Rows are in signature order. Body order is independent and determines
/// the first diagnostic. Secondary indexes contain only row numbers.
/// A read-only view of a program. Building the view does not validate it.
#[derive(Default)]
pub struct Functions<'p> {
    names: FxMap<&'p str, usize>,
    rows: Vec<Function<'p>>,
    ordinary_end: usize,
    order: Vec<usize>,
    pub(super) duplicate: Option<String>,
    pub(super) body_error: Option<(&'p str, &'static str)>,
}

impl<'p> Functions<'p> {
    pub fn new(p: &'p Program) -> Self {
        let mut rows = Vec::with_capacity(p.fns.len() + p.erased_fns.len());
        rows.extend(p.fns.iter().enumerate().map(|(i, (name, sig))| Function {
            name,
            sig,
            signature: Some(i),
            body: None,
        }));
        let ordinary_end = rows.len();
        rows.extend(
            p.erased_fns
                .iter()
                .enumerate()
                .map(|(i, (name, (sig, b)))| Function {
                    name,
                    sig,
                    signature: None,
                    body: b.as_ref().map(|b| (Slot::Erased(i), b)),
                }),
        );
        let mut names = FxMap::default();
        names.reserve(rows.len());
        let mut duplicate = None;
        for (i, row) in rows.iter().enumerate() {
            // Keep the first match for provisional search. Final checking
            // reports the first collision before any body error.
            match names.entry(row.name) {
                Entry::Vacant(e) => {
                    e.insert(i);
                }
                Entry::Occupied(e) => {
                    duplicate.get_or_insert_with(|| e.key().to_string());
                }
            }
        }
        let mut order = Vec::with_capacity(p.bodies.len());
        let mut body_error = None;
        for (i, (n, b)) in p.bodies.iter().enumerate() {
            let Some(&id) = names.get(n.as_str()).filter(|&&id| id < ordinary_end) else {
                body_error.get_or_insert((n.as_str(), "a body with no signature"));
                continue;
            };
            let slot = &mut rows[id].body;
            if slot.is_some() {
                body_error.get_or_insert((n.as_str(), "duplicate function body"));
                continue;
            }
            *slot = Some((Slot::Ordinary(i), b));
            order.push(id);
        }
        Self {
            names,
            rows,
            ordinary_end,
            order,
            duplicate,
            body_error,
        }
    }
    /// Erasure sees only ordinary declarations with runtime signatures.
    pub fn runtime(&self, name: &str) -> Option<(&'p FnSig, Option<&'p Stmt>)> {
        let row = self.get(name)?;
        (row.signature.is_some() && !row.sig.erased).then(|| (row.sig, row.body.map(|(_, b)| b)))
    }

    pub fn runtime_names(&self) -> impl Iterator<Item = &'p str> + '_ {
        self.ordinary()
            .filter_map(|(n, s, _)| (!s.erased).then_some(n))
    }

    pub(super) fn ordinary_by_name(&self, name: &str) -> Option<&Function<'p>> {
        self.get(name).filter(|r| r.signature.is_some())
    }

    pub(super) fn get(&self, name: &str) -> Option<&Function<'p>> {
        self.names.get(name).map(|&id| &self.rows[id])
    }

    pub(super) fn ordinary(&self) -> impl Iterator<Item = (&'p str, &'p FnSig, bool)> + '_ {
        self.rows[..self.ordinary_end]
            .iter()
            .map(|r| (r.name, r.sig, r.body.is_some()))
    }

    pub(super) fn signatures(&self) -> impl Iterator<Item = (&'p str, &'p FnSig)> + '_ {
        self.rows.iter().map(|r| (r.name, r.sig))
    }

    pub(super) fn erased(
        &self,
    ) -> impl Iterator<Item = (&'p str, &'p FnSig, Option<&'p Stmt>)> + '_ {
        self.rows[self.ordinary_end..]
            .iter()
            .map(|r| (r.name, r.sig, r.body.map(|(_, b)| b)))
    }

    fn ordinary_bodies(&self) -> impl Iterator<Item = &Function<'p>> {
        self.order.iter().map(|&id| &self.rows[id])
    }

    fn inline_bodies(&self) -> impl Iterator<Item = &Function<'p>> {
        self.rows[self.ordinary_end..].iter()
    }

    /// Preserve the model's order of trait value constants.
    pub(super) fn bodies(&self) -> impl Iterator<Item = &'p Stmt> + '_ {
        self.named_bodies().map(|(_, body)| body)
    }

    /// Each body with its function's name, in the order of [`Self::bodies`].
    pub(super) fn named_bodies(&self) -> impl Iterator<Item = (&'p str, &'p Stmt)> + '_ {
        self.ordinary_bodies()
            .chain(self.inline_bodies())
            .filter_map(|r| Some((r.name, r.body?.1)))
    }

    /// The diagnostic order starts with inline bodies.
    pub(super) fn jobs<'a>(
        &'a self,
        base: Option<&'a Program>,
    ) -> impl Iterator<Item = Body<'p>> + 'a {
        self.inline_bodies()
            .chain(self.ordinary_bodies())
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

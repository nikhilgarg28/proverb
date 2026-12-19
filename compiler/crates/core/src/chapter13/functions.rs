//! Canonical storage for callable declarations during checking. Program
//! remains the lossless interchange and construction format: it can express
//! duplicates, orphan bodies and declarations still under construction.
use super::{FnSig, Program, Stmt};
use crate::intern::FxMap;
use std::collections::hash_map::Entry;

pub(super) enum Function<'p> {
    Ordinary(&'p str, &'p FnSig, Option<(usize, &'p Stmt)>),
    Erased(&'p str, &'p FnSig, Option<&'p Stmt>),
}

impl Function<'_> {
    pub fn signature(&self) -> (&str, &FnSig) {
        match self {
            Self::Ordinary(n, s, _) | Self::Erased(n, s, _) => (n, s),
        }
    }
}

/// Rows are in signature order. Body order is independent and determines
/// the first diagnostic. Secondary indexes contain only row numbers.
pub(super) struct Functions<'p> {
    names: FxMap<&'p str, usize>,
    rows: Vec<Function<'p>>,
    ordinary_end: usize,
    order: Vec<usize>,
    pub duplicate: Option<String>,
    pub body_error: Option<(&'p str, &'static str)>,
}

impl<'p> Functions<'p> {
    pub fn new(p: &'p Program) -> Self {
        let mut rows = Vec::with_capacity(p.fns.len() + p.erased_fns.len());
        rows.extend(p.fns.iter().map(|(n, s)| Function::Ordinary(n, s, None)));
        let ordinary_end = rows.len();
        rows.extend(
            p.erased_fns
                .iter()
                .map(|(n, (s, b))| Function::Erased(n, s, b.as_ref())),
        );
        let mut names = FxMap::default();
        names.reserve(rows.len());
        let mut duplicate = None;
        for (i, row) in rows.iter().enumerate() {
            let name = match row {
                Function::Ordinary(n, ..) | Function::Erased(n, ..) => *n,
            };
            // Keep the first match for provisional search. Final checking
            // reports the first collision before any body error.
            match names.entry(name) {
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
            let Function::Ordinary(_, _, slot) = &mut rows[id] else {
                unreachable!()
            };
            if slot.is_some() {
                body_error.get_or_insert((n.as_str(), "duplicate function body"));
                continue;
            }
            *slot = Some((i, b));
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
    pub fn get(&self, name: &str) -> Option<(usize, &Function<'p>)> {
        let &id = self.names.get(name)?;
        Some((id, &self.rows[id]))
    }
    pub fn ordinary(&self) -> impl Iterator<Item = (&'p str, &'p FnSig, bool)> + '_ {
        self.rows[..self.ordinary_end].iter().map(|r| match r {
            Function::Ordinary(n, s, b) => (*n, *s, b.is_some()),
            _ => unreachable!(),
        })
    }
    pub fn signatures(&self) -> impl Iterator<Item = (&str, &FnSig)> {
        self.rows.iter().map(Function::signature)
    }
    pub fn erased(&self) -> impl Iterator<Item = (&'p str, &'p FnSig, Option<&'p Stmt>)> + '_ {
        self.rows[self.ordinary_end..].iter().map(|r| match r {
            Function::Erased(n, s, b) => (*n, *s, *b),
            _ => unreachable!(),
        })
    }
    fn ordinary_bodies(&self) -> impl Iterator<Item = Body<'p>> + '_ {
        self.order.iter().map(|&id| match self.rows[id] {
            Function::Ordinary(name, sig, Some((i, body))) => Body {
                signature: Some(id),
                slot: Slot::Ordinary(i),
                name,
                sig,
                body,
                checked: false,
            },
            _ => unreachable!(),
        })
    }
    fn inline_bodies(&self) -> impl Iterator<Item = Body<'p>> + '_ {
        self.erased().enumerate().filter_map(|(i, (name, sig, b))| {
            Some(Body {
                signature: None,
                slot: Slot::Erased(i),
                name,
                sig,
                body: b?,
                checked: false,
            })
        })
    }
    /// Preserve the model's order of trait value constants.
    pub fn bodies(&self) -> impl Iterator<Item = &'p Stmt> + '_ {
        self.ordinary_bodies()
            .chain(self.inline_bodies())
            .map(|b| b.body)
    }
    /// The diagnostic order starts with inline bodies.
    pub fn jobs<'a>(&'a self, base: Option<&'a Program>) -> impl Iterator<Item = Body<'p>> + 'a {
        self.inline_bodies()
            .chain(self.ordinary_bodies())
            .map(move |mut b| {
                b.checked = base.is_some_and(|p| match b.slot {
                    Slot::Erased(i) => i < p.erased_fns.len(),
                    Slot::Ordinary(i) => i < p.bodies.len(),
                });
                b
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
    pub(super) fn body_slots(&self) -> impl Iterator<Item = (&str, Slot)> {
        self.bodies
            .iter()
            .enumerate()
            .map(|(i, (n, _))| (n.as_str(), Slot::Ordinary(i)))
            .chain(
                self.erased_fns
                    .iter()
                    .enumerate()
                    .filter_map(|(i, (n, (_, b)))| {
                        b.as_ref().map(|_| (n.as_str(), Slot::Erased(i)))
                    }),
            )
    }
}

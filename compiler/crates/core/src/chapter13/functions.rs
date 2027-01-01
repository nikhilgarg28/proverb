//! Canonical storage for callable declarations during checking. Program
//! remains the lossless interchange and construction format: it can express
//! duplicates, orphan bodies and declarations still under construction.
use super::{BodyRow, FnSig, Program, Stmt, bodies::BodyRef};
use crate::intern::FxMap;
use std::collections::hash_map::Entry;
use std::sync::{Arc, OnceLock};

pub(super) struct Function<'p> {
    name: &'p str,
    pub sig: &'p FnSig,
    /// Ordinary signatures are tracked individually by incremental replay.
    /// Inline declarations are part of the frozen environment instead.
    pub signature: Option<usize>,
    pub body: Option<(Slot, BodyRef<'p>)>,
}

/// The index owns positions, never references into a particular program.
/// It can be used again after the checker proves the same name, signature
/// and body positions, and the same implementations. Ordinary construction
/// still validates duplicates, and so does [`Directory::revise`].
#[derive(Default)]
pub struct Directory {
    names: Names,
    /// Where the body of each ordinary signature is.
    slots: Vec<Option<usize>>,
    /// The signature of each ordinary body.
    order: Vec<usize>,
    /// Read from the implementations alone, so revisions share it.
    scopes: Arc<OnceLock<FxMap<String, ScopeMember>>>,
}

/// The table and the position of a function's signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Row {
    Ordinary(usize),
    Erased(usize),
}

/// The row of each name. A revision shares the map of the program it came
/// from, and holds what differs.
#[derive(Clone, Default)]
struct Names {
    first: Arc<FxMap<String, Row>>,
    later: FxMap<String, Option<Row>>,
}

impl Names {
    /// How many differences a revision takes along before they become part
    /// of the map.
    const LATER: usize = 512;

    fn get(&self, name: &str) -> Option<Row> {
        match self.later.get(name) {
            Some(row) => *row,
            None => self.first.get(name).copied(),
        }
    }

    /// The row that had the name before.
    fn set(&mut self, name: &str, row: Option<Row>) -> Option<Row> {
        let old = self.get(name);
        self.later.insert(name.to_owned(), row);
        old
    }

    fn settle(&mut self) {
        if self.later.len() <= Self::LATER {
            return;
        }
        let first = Arc::make_mut(&mut self.first);
        for (name, row) in self.later.drain() {
            match row {
                Some(row) => first.insert(name, row),
                None => first.remove(&name),
            };
        }
    }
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

/// `r#trait` is a scope trait: the language item `scope`, `scope_mut`,
/// `during` or `during_mut` (`Kernel.isScopeTrait`).
pub(super) fn is_scope_trait(p: &Program, r#trait: &str) -> bool {
    [
        &p.scope_trait,
        &p.scope_trait_mut,
        &p.during_trait,
        &p.during_trait_mut,
    ]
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
                    let known = members.entry(function.to_string()).or_default();
                    known.enter.get_or_insert(i);
                }
                "exit" => members.entry(function.to_string()).or_default().exit = true,
                _ => {}
            }
        }
    }
    members
}

impl Directory {
    /// Whether a program has as many functions and bodies as this names. It
    /// finds a mix-up, and proves nothing.
    pub fn fits(&self, p: &Program) -> bool {
        (self.slots.len(), self.order.len()) == (p.fns.len(), p.bodies.len())
    }

    /// Ordinary slots only. This requires neither a decoded signature
    /// nor a body. Inline erased functions have no ordinary positions.
    pub fn positions(&self, name: &str) -> Option<(usize, Option<usize>)> {
        match self.names.get(name)? {
            Row::Ordinary(i) => Some((i, self.slots[i])),
            Row::Erased(_) => None,
        }
    }

    /// The position of an erased function.
    pub fn erased(&self, name: &str) -> Option<usize> {
        match self.names.get(name)? {
            Row::Ordinary(_) => None,
            Row::Erased(i) => Some(i),
        }
    }

    /// Whether the functions at the same places have a body.
    pub(super) fn defines_as(&self, other: &Self) -> bool {
        let defined = |d: &'_ Self| d.slots.iter().map(Option::is_some).collect::<Vec<_>>();
        std::ptr::eq(self, other) || defined(self) == defined(other)
    }

    /// The index of `new`, which differs from the program `old` of this one
    /// in the ordinary signatures and bodies at these positions alone. None
    /// if two functions or two bodies of `new` have one name, or a body has
    /// no signature.
    pub(super) fn revise(
        &self,
        old: &Program,
        new: &Program,
        signatures: &[usize],
        bodies: &[usize],
    ) -> Option<Self> {
        let (mut names, mut slots) = (self.names.clone(), self.slots.clone());
        let mut order = self.order.clone();
        // What stood at a position goes first, for a row can have moved.
        for &b in bodies {
            if let Some(&i) = order.get(b) {
                slots[i] = None;
            }
        }
        let mut unplaced = bodies.to_vec();
        for &i in signatures {
            if i < old.fns.len() {
                names.set(old.fns.name(i), None);
                unplaced.extend(slots[i].take());
            }
        }
        slots.resize(new.fns.len(), None);
        order.resize(new.bodies.len(), 0);
        for &i in signatures {
            if i < new.fns.len() && names.set(new.fns.name(i), Some(Row::Ordinary(i))).is_some() {
                return None;
            }
        }
        for b in unplaced {
            let Some(name) = new.bodies.get(b).map(BodyRow::name) else {
                continue;
            };
            let Some(Row::Ordinary(i)) = names.get(name) else {
                return None;
            };
            if slots[i].replace(b).is_some() {
                return None;
            }
            order[b] = i;
        }
        names.settle();
        Some(Self {
            names,
            slots,
            order,
            scopes: self.scopes.clone(),
        })
    }

    /// Read the implementations again: they are others now.
    pub(super) fn forget_implementations(&mut self) {
        self.scopes = Default::default();
    }

    #[cfg(debug_assertions)]
    pub(super) fn assert_same(&self, whole: &Self) {
        fn rows(names: &Names) -> std::collections::BTreeMap<&str, Row> {
            let first = names.first.iter().map(|(n, row)| (n.as_str(), Some(*row)));
            let later = names.later.iter().map(|(n, row)| (n.as_str(), *row));
            let rows: std::collections::BTreeMap<_, _> = first.chain(later).collect();
            rows.into_iter()
                .filter_map(|(n, row)| Some((n, row?)))
                .collect()
        }
        assert_eq!(rows(&self.names), rows(&whole.names));
        assert_eq!((&self.slots, &self.order), (&whole.slots, &whole.order));
    }
}

pub struct Functions<'p> {
    p: &'p Program,
    pub(super) directory: Arc<Directory>,
    pub(super) duplicate: Option<String>,
    pub(super) body_error: Option<(&'p str, &'static str)>,
}

impl<'p> Functions<'p> {
    pub fn new(p: &'p Program) -> Self {
        let mut names = FxMap::default();
        names.reserve(p.fns.len() + p.erased_fns.len());
        let mut duplicate = None;
        let ordinary = p
            .fns
            .names()
            .enumerate()
            .map(|(i, n)| (n, Row::Ordinary(i)));
        let erased = p.erased_fns.iter().enumerate();
        for (n, row) in ordinary.chain(erased.map(|(i, r)| (&r.0, Row::Erased(i)))) {
            match names.entry(n.clone()) {
                Entry::Vacant(e) => {
                    e.insert(row);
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
            let Some(&Row::Ordinary(id)) = names.get(n) else {
                body_error.get_or_insert((n, "a body with no signature"));
                continue;
            };
            if slots[id].is_some() {
                body_error.get_or_insert((n, "duplicate function body"));
                continue;
            }
            slots[id] = Some(i);
            order.push(id);
        }
        Self {
            p,
            directory: Arc::new(Directory {
                names: Names {
                    first: Arc::new(names),
                    ..Default::default()
                },
                slots,
                order,
                scopes: Default::default(),
            }),
            duplicate,
            body_error,
        }
    }

    pub fn into_positions(self) -> super::check::FunctionPositions {
        self.directory
    }

    pub(super) fn retained(p: &'p Program, directory: Arc<Directory>) -> Self {
        Self {
            p,
            directory,
            duplicate: None,
            body_error: None,
        }
    }

    fn row(&self, row: Row) -> Function<'p> {
        match row {
            Row::Ordinary(id) => {
                let (name, sig) = &self.p.fns[id];
                let body = self.directory.slots[id];
                Function {
                    name,
                    sig,
                    signature: Some(id),
                    body: body.map(|i| (Slot::Ordinary(i), BodyRef::Row(self.p.bodies.row(i)))),
                }
            }
            Row::Erased(i) => {
                let (name, (sig, body)) = &self.p.erased_fns[i];
                Function {
                    name,
                    sig,
                    signature: None,
                    body: (body.as_ref()).map(|b| (Slot::Erased(i), BodyRef::Erased(b))),
                }
            }
        }
    }

    pub(super) fn scope_member(&self, name: &str) -> Option<&ScopeMember> {
        self.directory
            .scopes
            .get_or_init(|| scope_members(self.p))
            .get(name)
    }

    pub fn runtime(&self, name: &str) -> Option<(&'p FnSig, Option<BodyRef<'p>>)> {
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
        self.directory.names.get(name).map(|row| self.row(row))
    }
    pub(super) fn ordinary(&self) -> impl Iterator<Item = (&'p str, &'p FnSig, bool)> + '_ {
        self.p
            .fns
            .iter()
            .enumerate()
            .map(|(i, (name, sig))| (name.as_str(), sig, self.directory.slots[i].is_some()))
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
    /// Every signature but those of the ordinary functions before `from`.
    pub(super) fn signatures(
        &self,
        from: usize,
    ) -> impl Iterator<Item = (&'p str, &'p FnSig)> + '_ {
        let ordinary = self.p.fns.iter().skip(from).map(|(n, s)| (n.as_str(), s));
        ordinary.chain(self.erased().map(|(n, s, _)| (n, s)))
    }
    /// The bodies that are to be checked, by their function's name.
    pub(super) fn named_bodies<'a>(
        &'a self,
        base: Option<&'a Program>,
    ) -> impl Iterator<Item = (&'p str, BodyRef<'p>)> + 'a {
        let jobs = self.jobs(base).filter(|b| !b.checked);
        jobs.map(|b| (b.name, b.body))
    }
    fn ordinary_bodies(&self, checked: usize) -> impl Iterator<Item = Function<'p>> + '_ {
        // Non-erased library bodies have no cycle checks or client jobs.
        self.directory
            .order
            .iter()
            .enumerate()
            .filter(move |&(i, &id)| i >= checked || self.p.fns.erased(id))
            .map(|(_, &id)| self.row(Row::Ordinary(id)))
    }
    fn inline_bodies(&self) -> impl Iterator<Item = Function<'p>> + '_ {
        (0..self.p.erased_fns.len()).map(|i| self.row(Row::Erased(i)))
    }
    pub(super) fn ordinary_job(&self, i: usize) -> Body<'p> {
        let r = self.row(Row::Ordinary(self.directory.order[i]));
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
    pub fn edit(self, p: &mut Program, change: impl FnOnce(&mut Stmt)) {
        match self {
            Self::Ordinary(i) => p.bodies.edit(i, change),
            Self::Erased(i) => change(p.erased_fns[i].1.1.as_mut().expect("admitted erased body")),
        }
    }

    pub fn ordinary(self) -> Option<usize> {
        match self {
            Self::Ordinary(i) => Some(i),
            Self::Erased(_) => None,
        }
    }

    pub fn name(self, p: &Program) -> &str {
        match self {
            Self::Ordinary(i) => p.bodies.name(i),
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
    pub body: BodyRef<'a>,
    pub checked: bool,
}

impl Program {
    /// Change the statements of each body, with the name of its function.
    pub fn edit_bodies(&mut self, mut change: impl FnMut(&str, &mut Stmt)) {
        for i in 0..self.bodies.len() {
            let name = self.bodies.name(i).to_owned();
            self.bodies.edit(i, |body| change(&name, body));
        }
        for (name, (_, body)) in self.erased_fns.iter_mut() {
            body.iter_mut().for_each(|body| change(name, body));
        }
    }
}

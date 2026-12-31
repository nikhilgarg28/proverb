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
//! occurrence (another admitted inductive, or `PSigma`, applied to arguments
//! that mention the type), possibly under function arguments that do not mention it.
//! A nested occurrence `I Ds` is an auxiliary type of the block, its
//! constructors `I`'s at `Ds`, found in order of first occurrence and
//! checked the same way (Lean 4's kernel, `core.decl.inductive`). With `I`
//! come the types declared together with it, at `Ds` too and in their own
//! order (`core.decl.inductive.group`). The block's recursors `T.rec`, `T.rec_1`, .. take one motive per block type
//! and one minor premise per constructor of the block, and an auxiliary
//! type stays written as `I Ds` with `I`'s own constructors.
//!
//! Several types may be declared together, a group (RFC 0127): they are the
//! first types of one block, and each has a recursor `T.rec` of its own. The
//! recursors of the auxiliary types are named after the first of them.
//!
//! A logical type with one constructor, in a block without a recursive field,
//! is a structure, as in Lean: a value of it is its constructor at its
//! fields. The constant
//! `T.proj#i` is field `i` (Lean's `Expr.proj`), what the recursor gives on
//! a value that is not known to be a constructor's.

use super::memo::Reach;
use super::{Context, Counts, Definition, HashMap, Id, Kernel, Node, Result, Values};
use crate::layered::LayeredVec;
use crate::shared::SharedTerm;
use proverb_store::terms::{Ids, List, Sym};
use serde::{Deserialize, Serialize};
use std::sync::Arc;

/// A constructor: its name `T.c` and its closed type, a Pi type over the
/// type's parameters then its fields, ending in the type at its parameters
/// (and, for a proposition, at some indices).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Ctor {
    pub name: String,
    pub r#type: SharedTerm,
}

/// An inductive declaration: its type is a Pi type over `params` parameters
/// ending in `Type` or `Type 1`, or, for a declared proposition, over its
/// parameters and then its indices, ending in `Prop`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Inductive {
    #[serde(
        default,
        rename = "levelParams",
        skip_serializing_if = "crate::proof_kernel::omit_zero"
    )]
    pub level_params: u32,
    pub name: String,
    pub params: u32,
    pub r#type: SharedTerm,
    pub ctors: Vec<Ctor>,
    /// The definition it is admitted right after, so that its constructors
    /// may use that definition; `None`: before every definition. Those that
    /// follow the same one are admitted in list order.
    #[serde(default)]
    pub after: Option<String>,
    /// The names of the types it is declared together with, itself among
    /// them, in the order in which the declarations list them; empty for a
    /// type declared alone. Those types are listed next to each other, and
    /// each has the same level parameters, the same parameters, the same
    /// `after` and this same list.
    #[serde(default)]
    pub group: Vec<String>,
}

/// `declared` cut into what is admitted at once: a type alone, or a group.
fn groups<'i>(
    declared: impl IntoIterator<Item = &'i Inductive>,
) -> impl Iterator<Item = Result<Vec<&'i Inductive>>> {
    let mut rest = declared.into_iter();
    std::iter::from_fn(move || {
        let first = rest.next()?;
        let mut group = vec![first];
        group.extend(rest.by_ref().take(first.group.len().saturating_sub(1)));
        Some(first.is_group(&group).then_some(group).ok_or_else(|| {
            format!(
                "the types declared with {} are not listed together",
                first.name
            )
        }))
    })
}

impl Inductive {
    /// Whether `types`, whose first is this one, are what it is declared
    /// together with.
    fn is_group(&self, types: &[&Inductive]) -> bool {
        let together = |i: &&Inductive| {
            i.group == self.group
                && (i.level_params, i.params, &i.after)
                    == (self.level_params, self.params, &self.after)
        };
        let names = types.iter().map(|i| &i.name);
        types.iter().all(together)
            && match &self.group[..] {
                [] => true,
                group => group.iter().eq(names),
            }
    }

    /// Its type and its constructors' types.
    pub fn terms(&self) -> impl Iterator<Item = &SharedTerm> {
        std::iter::once(&self.r#type).chain(self.ctors.iter().map(|c| &c.r#type))
    }

    fn constants(&self) -> impl Iterator<Item = &str> {
        self.terms().flat_map(SharedTerm::constants)
    }
}

/// Where each declaration stands in the order of admission: a definition at
/// its number, counted from one, and an inductive type at the place of the
/// definition that it follows, or at 0 before them all. Types that share a
/// place are in list order.
pub(super) struct Places<'d> {
    of: HashMap<&'d str, usize>,
}

impl<'d> Places<'d> {
    /// Those of `definitions` and of the `inductives` declared with them.
    pub(super) fn new(
        definitions: &'d LayeredVec<Arc<Definition>>,
        inductives: impl Iterator<Item = &'d Inductive>,
    ) -> Self {
        let definitions = definitions.iter().map(|d| d.name.as_str());
        let mut places = Self {
            of: definitions.zip(1..).collect(),
        };
        for i in inductives {
            if let Some(at) = places.after(i) {
                places.of.insert(&i.name, at);
            }
        }
        places
    }

    /// The place of `i`, unless it follows no definition here.
    pub(super) fn after(&self, i: &Inductive) -> Option<usize> {
        match &i.after {
            None => Some(0),
            Some(d) => self.of.get(d.as_str()).copied(),
        }
    }
}

/// An admitted type of a block.
#[derive(Clone)]
pub(super) struct Admitted {
    /// The declaration, as this admission's own: a kernel that holds the
    /// same one took it from here, and with it the rest of its block.
    pub(super) source: Arc<Inductive>,
    /// Its block, and which type of the block it is.
    block: Arc<Block>,
    at: u32,
}

/// The types admitted at once: those declared, then the auxiliary types of
/// their nested occurrences. Its terms are the kernel's own, so a part that
/// occurs many times is read once.
struct Block {
    /// How many level parameters its types share.
    level_params: u32,
    params: u32,
    /// The parameters' types, each under the parameters before it.
    param_types: Vec<Id>,
    /// A declared proposition's indices' types, each under the parameters
    /// and the indices before it; `None` for a logical type.
    prop: Option<Vec<Id>>,
    /// The declared types, block types 0, 1, .. .
    own: Vec<Own>,
    /// The auxiliary types, the block types after those, in order of first
    /// occurrence, each with the group it was declared in; `T.rec_k`, for the first declared type `T`, is the
    /// recursor of the `k`th.
    aux: Vec<Aux>,
}

/// A declared type of a block.
struct Own {
    name: String,
    ctors: Vec<AdmittedCtor>,
}

/// A nested occurrence `I Ds` as a type of the block.
#[derive(Clone)]
struct Aux {
    /// `I Ds`, under the parameters.
    major: Id,
    /// `Ds`, under the parameters.
    args: Vec<Id>,
    /// `I`'s constructors at `Ds`.
    ctors: Vec<AdmittedCtor>,
    /// The universes of `I` and its constructors, which a pair has and an
    /// admitted type does not.
    levels: Vec<u32>,
}

/// The type of pairs and its constructor. The kernel has them as constants
/// of its own, and Lean 4 as an inductive type, in which another may nest.
const PAIR: &str = "PSigma";
const PAIR_CTOR: &str = "PSigma.mk";

/// The most auxiliary types a block may have.
const MAX_AUX: usize = 4096;

#[derive(Clone)]
struct AdmittedCtor {
    name: String,
    /// The fields' types, each under the parameters and the fields before
    /// it.
    fields: Vec<Id>,
    /// For each field, what it is when it is recursive.
    recursive: Vec<Option<Recursive>>,
    /// The indices the constructor proves the proposition at, under the
    /// parameters and the fields; empty for a logical type.
    at: Vec<Id>,
}

/// A recursive field: block type `block` at its parameters and `at` the
/// indices, under `args` function arguments. The indices are under the
/// parameters, the fields before it and those arguments.
#[derive(Clone)]
struct Recursive {
    block: u32,
    args: u32,
    at: Vec<Id>,
}

impl Reach for Admitted {
    fn reach(&self) -> Counts {
        let block = &self.block;
        let fields = |c: &AdmittedCtor| {
            let recursive = c.recursive.iter().flatten().flat_map(|r| &r.at);
            reach(c.fields.iter().chain(&c.at).chain(recursive))
        };
        let declared = reach(block.param_types.iter().chain(block.indices()));
        let aux = |a: &Aux| reach(a.args.iter().chain([&a.major]));
        let ctors = (0..block.types()).flat_map(|b| block.ctors_of(b).iter().map(fields));
        ctors
            .chain(block.aux.iter().map(aux))
            .fold(declared, Counts::max)
    }
}

/// How much of a store holds all of `terms`.
fn reach<'a>(terms: impl Iterator<Item = &'a Id>) -> Counts {
    terms
        .map(|t| t.reach())
        .fold(Counts::default(), Counts::max)
}

impl Admitted {
    /// Whether it is a declared proposition.
    pub(super) fn is_prop(&self) -> bool {
        self.block.prop.is_some()
    }

    /// Its constructors.
    fn ctors(&self) -> &[AdmittedCtor] {
        self.block.ctors_of(self.at)
    }

    /// Whether it is a structure: a logical type with one constructor, in a
    /// block without a recursive field.
    fn is_structure(&self) -> bool {
        let plain = |c: &AdmittedCtor| c.recursive.iter().all(Option::is_none);
        self.block.prop.is_none()
            && self.ctors().len() == 1
            && self.block.own.iter().all(|t| t.ctors.iter().all(plain))
    }
}

impl Block {
    fn indices(&self) -> &[Id] {
        self.prop.as_deref().unwrap_or_default()
    }

    /// How many types it has.
    fn types(&self) -> u32 {
        (self.own.len() + self.aux.len()) as u32
    }

    /// The auxiliary type that block type `b` is; `None` for a declared one.
    fn aux(&self, b: u32) -> Option<&Aux> {
        (b as usize)
            .checked_sub(self.own.len())
            .map(|k| &self.aux[k])
    }

    /// The constructors of block type `b`.
    fn ctors_of(&self, b: u32) -> &[AdmittedCtor] {
        match self.aux(b) {
            None => &self.own[b as usize].ctors,
            Some(aux) => &aux.ctors,
        }
    }

    /// The index among all the block's constructors of block type `b`'s
    /// first.
    fn first_ctor(&self, b: u32) -> u32 {
        (0..b).map(|x| self.ctors_of(x).len() as u32).sum()
    }

    fn all_ctors(&self) -> u32 {
        self.first_ctor(self.types())
    }

    /// The name of block type `b`'s recursor.
    fn rec_name(&self, b: u32) -> String {
        match (b as usize).checked_sub(self.own.len()) {
            None => format!("{}.rec", self.own[b as usize].name),
            Some(k) => format!("{}.rec_{}", self.own[0].name, k + 1),
        }
    }
}

/// The projection of field `i` of the structure `t`.
fn proj_name(t: &str, i: usize) -> String {
    format!("{t}.proj#{i}")
}

/// Which terms name one of some constants, the types being declared, found
/// once for each part.
struct Mentions {
    names: Vec<Sym>,
    known: HashMap<Id, bool>,
}

/// What a block is made from while it is checked.
struct Making<'a> {
    types: &'a [&'a Inductive],
    params: u32,
    /// Its indices' types, when it is a proposition.
    prop: Option<&'a [Id]>,
    mentions: Mentions,
    aux: Vec<Aux>,
}

impl Kernel {
    /// Whether `t` names a constant of `m`.
    fn mentions(&self, m: &mut Mentions, t: Id) -> bool {
        if let Some(&known) = m.known.get(&t) {
            return known;
        }
        let found = match self.node(t) {
            Node::Constant(name, _) => m.names.contains(&name.sym),
            Node::App(f, args) => {
                self.mentions(m, f) || (self.store.args(args).iter()).any(|&a| self.mentions(m, a))
            }
            Node::Lam(a, b) | Node::Pi(a, b) => self.mentions(m, a) || self.mentions(m, b),
            Node::Let(a, b, c) => self.mentions(m, a) || self.mentions(m, b) || self.mentions(m, c),
            Node::Local(_, ty, value) => {
                self.mentions(m, ty) || value.is_some_and(|v| self.mentions(m, v))
            }
            Node::Sort(_) | Node::Bound(_) | Node::Nat(_) => false,
        };
        m.known.insert(t, found);
        found
    }

    /// `t` with its free variables at or above `cutoff` lowered by `by`, or
    /// `None` where one below `cutoff + by` is free. `done` has the parts
    /// lowered before by the same `by`, each at its cutoff.
    fn lower(
        &mut self,
        t: Id,
        by: u32,
        cutoff: u32,
        done: &mut HashMap<(Id, u32), Option<Id>>,
    ) -> Option<Id> {
        if cutoff >= self.binders(t) {
            return Some(t);
        }
        if let Some(&known) = done.get(&(t, cutoff)) {
            return known;
        }
        let lowered = self.lower_parts(t, by, cutoff, done);
        done.insert((t, cutoff), lowered);
        lowered
    }

    fn lower_parts(
        &mut self,
        t: Id,
        by: u32,
        cutoff: u32,
        done: &mut HashMap<(Id, u32), Option<Id>>,
    ) -> Option<Id> {
        let node = match self.node(t) {
            // not below `cutoff`: `t` needs more binders than that
            Node::Bound(i) if i < cutoff + by => return None,
            Node::Bound(i) => Node::Bound(i - by),
            Node::App(f, args) => {
                let f = self.lower(f, by, cutoff, done)?;
                let args = self.store.args(args).into_iter();
                let args: Option<Ids> = args.map(|a| self.lower(a, by, cutoff, done)).collect();
                return Some(self.apps(f, &args?));
            }
            Node::Lam(a, b) => Node::Lam(
                self.lower(a, by, cutoff, done)?,
                self.lower(b, by, cutoff + 1, done)?,
            ),
            Node::Pi(a, b) => Node::Pi(
                self.lower(a, by, cutoff, done)?,
                self.lower(b, by, cutoff + 1, done)?,
            ),
            Node::Let(ty, v, b) => Node::Let(
                self.lower(ty, by, cutoff, done)?,
                self.lower(v, by, cutoff, done)?,
                self.lower(b, by, cutoff + 1, done)?,
            ),
            other => other,
        };
        Some(self.intern(node))
    }

    /// The type `name` at its `params` parameters, `depth` binders below
    /// them.
    fn at_params(&mut self, name: &str, params: u32, depth: u32) -> Id {
        let args: Ids = (0..params)
            .map(|p| self.bound(depth + params - 1 - p))
            .collect();
        let own = self.own_levels(name);
        let name = self.mk_constant(name, &own);
        self.apps(name, &args)
    }

    /// The level parameters of the inductive type `t`, as levels.
    fn own_levels(&mut self, t: &str) -> Vec<u32> {
        (0..self.inductive_params(t) as u32)
            .map(|i| {
                self.store
                    .level_param(i)
                    .expect("a declared level parameter")
            })
            .collect()
    }

    pub(super) fn inductive_params(&self, t: &str) -> usize {
        self.inductives
            .get(t)
            .map_or(self.pending_params, |a| a.block.level_params) as usize
    }

    /// `t` as a type being declared, at its parameters, `depth` binders below
    /// them, and then at arguments for its indices that mention none of the
    /// types: which one it is and those arguments, or `None` when it is
    /// something else.
    fn self_reference(
        &mut self,
        making: &mut Making<'_>,
        t: Id,
        depth: u32,
    ) -> Option<(u32, Vec<Id>)> {
        let indices = making.prop.map_or(0, <[Id]>::len);
        let (head, args) = self.spine(t);
        let (own, at) = args.split_at(args.len().checked_sub(indices)?);
        if at
            .iter()
            .any(|&arg| self.mentions(&mut making.mentions, arg))
        {
            return None;
        }
        let Node::Constant(name, _) = self.node(head) else {
            return None;
        };
        let names = &making.mentions.names;
        let b = names.iter().position(|n| *n == name.sym)?;
        let this = self.at_params(&making.types[b].name, making.params, depth);
        (self.apps(head, own) == this).then(|| (b as u32, at.to_vec()))
    }

    /// Splits `n` Pi binders off `t`: their domains, and the body.
    fn telescope(&self, mut t: Id, n: u32) -> Option<(Vec<Id>, Id)> {
        let mut domains = vec![];
        for _ in 0..n {
            let Node::Pi(domain, body) = self.node(t) else {
                return None;
            };
            domains.push(domain);
            t = body;
        }
        Some((domains, t))
    }

    /// All the Pi binders of `t`.
    fn all_binders(&self, mut t: Id) -> (Vec<Id>, Id) {
        let mut domains = vec![];
        while let Node::Pi(domain, body) = self.node(t) {
            domains.push(domain);
            t = body;
        }
        (domains, t)
    }

    fn bound(&mut self, index: u32) -> Id {
        self.intern(Node::Bound(index))
    }

    /// `body` under a Pi binder for each of `domains`, outermost first.
    fn pis(&mut self, domains: &[Id], body: Id) -> Id {
        let under = |body, &domain| self.intern(Node::Pi(domain, body));
        domains.iter().rev().fold(body, under)
    }

    /// Block type `b` of `a` at the parameters, `depth` binders below them.
    fn major(&mut self, a: &Block, b: u32, depth: u32) -> Result<Id> {
        match a.aux(b) {
            None => Ok(self.at_params(&a.own[b as usize].name, a.params, depth)),
            Some(aux) => self.shift(aux.major, depth, 0),
        }
    }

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
        let is = a.is_structure() && i < a.ctors()[0].fields.len() && proj_name(t, i) == n;
        is.then_some((t.as_str(), i))
    }

    /// The fields of `e`, a value of the structure `t` at `params`.
    fn projections(&mut self, t: &str, levels: &[u32], params: &[Id], e: Id) -> Vec<Id> {
        let n = self.inductives[t].ctors()[0].fields.len();
        (0..n)
            .map(|i| {
                let get = self.mk_constant(&proj_name(t, i), levels);
                let of = self.apps(get, params);
                self.app(of, e)
            })
            .collect()
    }

    /// Eta for structures: whether `a`, reduced, and `b` are equal because
    /// `a` is the constructor at the fields of `b`, or the structure has no
    /// fields; none where `a` is no such value.
    pub(super) fn structure_eta(&mut self, a: Id, b: Id) -> Result<Option<bool>> {
        let (head, args) = self.spine(a);
        let Node::Constant(c, levels) = self.node(head) else {
            return Ok(None);
        };
        let levels = self.levels(levels);
        let Some((t, _)) = self.ctor_of.get(&*c).cloned() else {
            return Ok(None);
        };
        let s = Arc::clone(&self.inductives[&t]);
        let n = s.block.params as usize;
        if !s.is_structure() || args.len() != n + s.ctors()[0].fields.len() {
            return Ok(None);
        }
        let (at, bt) = (self.known_type(a)?, self.known_type(b)?);
        if !self.equal(at, bt)? {
            return Ok(Some(false));
        }
        for (x, y) in (args[n..].iter()).zip(self.projections(&t, &levels, &args[..n], b)) {
            if !self.equal(*x, y)? {
                return Ok(Some(false));
            }
        }
        Ok(Some(true))
    }

    /// Whether the constant `t` is a structure without fields, all of whose
    /// values are equal.
    pub(super) fn is_unit(&self, t: &str) -> bool {
        (self.inductives.get(t)).is_some_and(|a| a.is_structure() && a.ctors()[0].fields.is_empty())
    }

    /// The projection `name` at a structure's constructor is that field.
    pub(super) fn reduce_projection(&mut self, name: &str, args: &[Id]) -> Result<Option<Id>> {
        let Some((t, i)) = self.projection_of(name) else {
            return Ok(None);
        };
        let a = &self.inductives[t];
        let (n, c) = (a.block.params as usize, &a.ctors()[0]);
        let (ctor, count) = (c.name.clone(), n + c.fields.len());
        let Some(&value) = args.get(n) else {
            return Ok(None);
        };
        let value = self.whnf(value)?;
        let (head, fields) = self.spine(value);
        let made = matches!(self.node(head), Node::Constant(c, _) if *c == ctor);
        if !made || fields.len() != count {
            return Ok(None);
        }
        Ok(Some(self.apps(fields[n + i], &args[n + 1..])))
    }

    /// The admitted type and the block type whose recursor `n` is: `T.rec` is
    /// that of `T`, and `T.rec_k` that of the `k`th auxiliary type of the
    /// block whose first type is `T`.
    pub(super) fn recursor_of(&self, n: &str) -> Option<(&str, u32)> {
        let (t, k) = match n.rsplit_once(".rec") {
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
        let b = match k {
            0 => a.at,
            _ if a.at == 0 => (a.block.own.len() as u32 - 1).checked_add(k)?,
            _ => return None,
        };
        (b < a.block.types()).then_some((t.as_str(), b))
    }

    /// Whether an admitted inductive declaration is a proposition.
    pub(super) fn is_prop(&self, t: &str) -> bool {
        self.inductives.get(t).is_some_and(|i| i.is_prop())
    }

    /// Admit those declared, in order, each group at once.
    pub(super) fn admit_inductives<'i>(
        &mut self,
        declared: impl IntoIterator<Item = &'i Inductive>,
    ) -> Result<()> {
        groups(declared).try_for_each(|group| self.admit_together(&group?))
    }

    /// Whether `n` is an admitted definition.
    pub(super) fn is_definition(&self, n: &str) -> bool {
        self.definitions.contains_key(n) || self.checked_defs.contains_key(n)
    }

    /// Whether `i` rests on an admitted definition: it follows one, or it
    /// names one.
    pub(super) fn rests_on_definition(&self, i: &Inductive) -> bool {
        i.after.as_deref().is_some_and(|d| self.is_definition(d))
            || i.constants().any(|n| self.is_definition(n))
    }

    /// A constant that `i` names whose declaration comes after `place`.
    pub(super) fn named_past<'i>(
        &self,
        places: &Places<'_>,
        place: usize,
        i: &'i Inductive,
    ) -> Option<&'i str> {
        i.constants().find(|&n| {
            let declaration = self.inductive_of(n).unwrap_or(n);
            (places.of.get(declaration)).is_some_and(|at| *at > place)
        })
    }

    /// Check and add an inductive declaration (RFC 0031, RFC 0070): a type,
    /// or the types of a group (RFC 0127).
    fn admit_together(&mut self, types: &[&Inductive]) -> Result<()> {
        // Check this entire block against itself as well as the prefix.
        // The auxiliary recursor names become known only after classification.
        let mut names = std::collections::HashSet::new();
        for i in types {
            let rec = format!("{}.rec", i.name);
            let ctors = i.ctors.iter().map(|c| c.name.clone());
            for n in [i.name.clone(), rec].into_iter().chain(ctors) {
                if self.name_taken(&n) || names.contains(&n) {
                    return Err(format!("duplicate logical definition {n}"));
                }
                names.insert(n);
            }
            for c in &i.ctors {
                if !c.name.starts_with(&format!("{}.", i.name)) {
                    return Err(format!(
                        "the constructor {} is not named in {}",
                        c.name, i.name
                    ));
                }
            }
        }
        let (level_params, params) = (types[0].level_params, types[0].params);
        let mut declared: Option<(Vec<Id>, u32, Vec<Id>)> = None;
        let mut own_types = vec![];
        for i in types {
            let ty = self.input_shared(&i.r#type, level_params)?;
            if !stored() {
                self.sort_of(ty)?;
            }
            let Some((param_types, sort)) = self.telescope(ty, params) else {
                return Err("an inductive type has fewer parameters than it declares".into());
            };
            // the universe of a logical type; a proposition's fields may be
            // of any
            let (indices, result) = self.all_binders(sort);
            let level = match self.node(result) {
                Node::Sort(0) => 0,
                Node::Sort(at) if indices.is_empty() => at,
                _ => {
                    return Err(format!(
                        "{} is neither a type without indices nor a proposition",
                        i.name
                    ));
                }
            };
            let this = (param_types, level, indices);
            if declared.as_ref().is_some_and(|first| *first != this) {
                return Err(format!(
                    "{} has other parameters or another universe than {}",
                    i.name, types[0].name
                ));
            }
            declared = Some(this);
            own_types.push(ty);
        }
        let (param_types, level, indices) = declared.expect("a type is declared");
        let prop = (level == 0).then_some(indices);
        if prop.is_some() && types.len() > 1 {
            return Err("propositions may not be declared together".into());
        }
        // Recursive fields may refer to the types. Their recursors must
        // remain unknown until all their minor premises have been checked.
        self.pending_params = level_params;
        for (i, ty) in types.iter().zip(own_types) {
            self.inductive_types.insert(i.name.clone(), ty);
        }
        let checked = self
            .admit_block(types, &param_types, level, prop.as_deref())
            .and_then(|(own, aux)| {
                for k in 1..=aux.len() {
                    let n = format!("{}.rec_{k}", types[0].name);
                    if names.contains(n.as_str()) || self.name_taken(&n) {
                        return Err(format!("duplicate logical definition {n}"));
                    }
                }
                Ok((own, aux))
            });
        self.pending_params = 0;
        let (own, aux) = checked.inspect_err(|_| {
            for i in types {
                self.inductive_types.remove(&i.name);
            }
            // A retry may give the same type name a different telescope.
            self.inferred.clear();
            self.known_types.clear();
            self.compared.clear();
        })?;
        for t in &own {
            for (k, c) in t.ctors.iter().enumerate() {
                self.ctor_of.insert(c.name.clone(), (t.name.clone(), k));
            }
        }
        let block = Arc::new(Block {
            level_params,
            params,
            param_types,
            prop,
            own,
            aux,
        });
        for (at, i) in types.iter().enumerate() {
            self.inductives.insert(
                i.name.clone(),
                Arc::new(Admitted {
                    source: Arc::new((*i).clone()),
                    block: Arc::clone(&block),
                    at: at as u32,
                }),
            );
        }
        Ok(())
    }

    /// Take an admitted type away, and with it, before it is used again, the
    /// rest of its group. Nothing that stays may name it, and no table may
    /// hold anything worked out while it was there.
    pub(super) fn withdraw_inductive(&mut self, i: &Inductive) {
        self.inductive_types.remove(&i.name);
        self.inductives.remove(&i.name);
        for c in &i.ctors {
            self.ctor_of.remove(&c.name);
        }
    }

    /// The declared types' constructors and the auxiliary types of their
    /// nested occurrences, each checked: a declared type's constructors are
    /// checked as written, and each nested occurrence `I Ds` adds the types
    /// of `I`'s group at `Ds`, whose constructors' fields are classified the
    /// same way.
    fn admit_block(
        &mut self,
        types: &[&Inductive],
        param_types: &[Id],
        level: u32,
        prop: Option<&[Id]>,
    ) -> Result<(Vec<Own>, Vec<Aux>)> {
        let mut making = Making {
            types,
            params: types[0].params,
            prop,
            mentions: Mentions {
                names: types.iter().map(|i| self.sym(&i.name)).collect(),
                known: HashMap::default(),
            },
            aux: vec![],
        };
        let mut own = vec![];
        for (b, i) in types.iter().enumerate() {
            let ctors = (i.ctors.iter())
                .map(|c| self.admit_ctor(&mut making, b as u32, c, param_types, level))
                .collect::<Result<Vec<_>>>()?;
            own.push(Own {
                name: i.name.clone(),
                ctors,
            });
        }
        // The block's types, classified in order; a nested occurrence adds
        // types at the end.
        for c in own.iter_mut().flat_map(|t| &mut t.ctors) {
            c.recursive = self.classify(&mut making, &c.name, &c.fields)?;
        }
        let mut k = 0;
        while k < making.aux.len() {
            let mut ctors = std::mem::take(&mut making.aux[k].ctors);
            for c in &mut ctors {
                c.recursive = self.classify(&mut making, &c.name, &c.fields)?;
            }
            making.aux[k].ctors = ctors;
            k += 1;
        }
        // A large type may have parts of itself, as any type may. The types it
        // could nest in take small arguments.
        if level == 2 && !making.aux.is_empty() {
            let first = &types[0].name;
            return Err(format!("{first} is large and nests in another type"));
        }
        Ok((own, making.aux))
    }

    /// Constructor `c` of declared type `b`, its fields not yet classified.
    fn admit_ctor(
        &mut self,
        making: &mut Making<'_>,
        b: u32,
        c: &Ctor,
        param_types: &[Id],
        level: u32,
    ) -> Result<AdmittedCtor> {
        let level_params = making.types[0].level_params;
        let ty = self.input_shared(&c.r#type, level_params)?;
        if !stored() {
            self.sort_of(ty)?;
        }
        let Some((ps, rest)) = self.telescope(ty, making.params) else {
            return Err(format!(
                "the constructor {} does not take the parameters",
                c.name
            ));
        };
        if ps != param_types {
            return Err(format!("the constructor {} takes other parameters", c.name));
        }
        let (fields, result) = self.all_binders(rest);
        let made = self.self_reference(making, result, fields.len() as u32);
        let Some((_, at)) = made.filter(|(made, _)| *made == b) else {
            return Err(format!(
                "the constructor {} does not make the type at its parameters",
                c.name
            ));
        };
        if stored() {
            return Ok(AdmittedCtor {
                name: c.name.clone(),
                fields,
                recursive: vec![],
                at,
            });
        }
        // Each field's universe.
        let mut context = Context {
            level_params,
            ..Default::default()
        };
        for p in param_types {
            let p = self.open(&context, *p)?;
            self.bind(&mut context, p, None)?;
        }
        for &f in &fields {
            let ty = self.open(&context, f)?;
            // a proposition may quantify over anything
            let field_sort = self.sort_of(ty)?;
            if making.prop.is_none() && !self.store.level_le(field_sort, level) {
                return Err(format!(
                    "a field of {} exceeds its declared universe",
                    c.name
                ));
            }
            self.bind(&mut context, ty, None)?;
        }
        Ok(AdmittedCtor {
            name: c.name.clone(),
            fields,
            recursive: vec![],
            at,
        })
    }

    /// For each field of constructor `c` of a type of the block: `None` when
    /// it mentions no declared type, else the block type it is and the
    /// function arguments it is under (strict positivity). A nested
    /// occurrence not yet known is added to the auxiliary types. A
    /// proposition has none.
    fn classify(
        &mut self,
        making: &mut Making<'_>,
        c: &str,
        fields: &[Id],
    ) -> Result<Vec<Option<Recursive>>> {
        let first = &making.types[0].name;
        let not_positive = || format!("a field of {c} is not strictly positive in {first}");
        let mut out = vec![];
        for (r, &f) in fields.iter().enumerate() {
            if !self.mentions(&mut making.mentions, f) {
                out.push(None);
                continue;
            }
            let (args, head) = self.all_binders(f);
            let under = args.len() as u32;
            let depth = r as u32 + under;
            if (args.iter()).any(|&a| self.mentions(&mut making.mentions, a)) {
                return Err(not_positive());
            }
            if let Some((block, at)) = self.self_reference(making, head, depth) {
                out.push(Some(Recursive {
                    block,
                    args: under,
                    at,
                }));
                continue;
            }
            if making.prop.is_some() {
                return Err(not_positive());
            }
            // a nested occurrence: another admitted type at arguments
            // that mention only the parameters
            let (h, xs) = self.spine(head);
            let Node::Constant(inner, levels) = self.node(h) else {
                return Err(not_positive());
            };
            // the types being declared are not admitted yet
            let nested = self.inductives.get(inner.as_str());
            let nested = nested.filter(|a| !a.is_prop()).cloned();
            let params = match &nested {
                Some(a) => a.block.params as usize,
                None if &*inner == PAIR => 2,
                None => return Err(not_positive()),
            };
            if xs.len() != params {
                return Err(not_positive());
            }
            let mut done = HashMap::default();
            let Some(ds) = xs
                .iter()
                .map(|&x| self.lower(x, depth, 0, &mut done))
                .collect::<Option<Vec<Id>>>()
            else {
                return Err(format!(
                    "a field of {c} nests {first} at an argument that depends on a field"
                ));
            };
            let major = self.apps(h, &ds);
            let k = match making.aux.iter().position(|x| x.major == major) {
                Some(k) => k,
                None => {
                    // The whole group that the type was declared in comes in,
                    // so a member at `ds` is there only if all are.
                    let first_new = making.aux.len();
                    let group = nested.as_ref().map_or(1, |a| a.block.own.len());
                    if first_new + group > MAX_AUX {
                        return Err(format!("{first} nests more than {MAX_AUX} types in itself"));
                    }
                    match &nested {
                        None => {
                            let pair = self.pair_ctor(ds[0], ds[1])?;
                            making.aux.push(Aux {
                                major,
                                args: ds,
                                ctors: vec![pair],
                                levels: self.levels(levels),
                            });
                            first_new
                        }
                        Some(a) => {
                            for t in &a.block.own {
                                let aux = self.nested_type(t, levels, &ds)?;
                                making.aux.push(aux);
                            }
                            first_new + a.at as usize
                        }
                    }
                }
            };
            out.push(Some(Recursive {
                block: (making.types.len() + k) as u32,
                args: under,
                at: vec![],
            }));
        }
        Ok(out)
    }

    /// The admitted type `t` at `levels` and the arguments `ds`, as an
    /// auxiliary type whose fields are not classified yet.
    fn nested_type(&mut self, t: &Own, levels: List, ds: &[Id]) -> Result<Aux> {
        let name = self.sym(&t.name);
        let head = self.constant_at(name, levels);
        let mut ctors = vec![];
        for x in &t.ctors {
            // each field under the parameters, and the fields before it
            let mut fields = vec![];
            for (r, &f) in x.fields.iter().enumerate() {
                let f = self.at_levels(f, levels)?;
                fields.push(self.instantiate_under(f, ds, r as u32)?);
            }
            ctors.push(AdmittedCtor {
                name: x.name.clone(),
                fields,
                recursive: vec![],
                at: vec![],
            });
        }
        Ok(Aux {
            major: self.apps(head, ds),
            args: ds.to_vec(),
            ctors,
            levels: self.levels(levels),
        })
    }

    /// `PSigma.mk` at the parameters `a` and `b`, as a constructor of the
    /// inductive type that Lean 4 declares `PSigma` to be: a first component
    /// of `a`, and a second of `b` at the first.
    fn pair_ctor(&mut self, a: Id, b: Id) -> Result<AdmittedCtor> {
        let second = match self.node(b) {
            Node::Lam(_, body) => body,
            _ => {
                let (b, first) = (self.shift(b, 1, 0)?, self.bound(0));
                self.app(b, first)
            }
        };
        Ok(AdmittedCtor {
            name: PAIR_CTOR.into(),
            fields: vec![a, second],
            recursive: vec![],
            at: vec![],
        })
    }

    /// The type of the recursor of block type `b` of `t` at the motive's
    /// universe `u`, of Lean 4's shape: the parameters, one motive per
    /// block type, one minor premise per constructor of the block, the
    /// indices, the major premise. A motive takes the indices too.
    fn recursor_type(&mut self, t: &str, b: u32, u: u32) -> Result<Id> {
        let a = Arc::clone(&self.inductives[t].block);
        let n = a.params;
        let blocks = a.types();
        let m = a.all_ctors();
        // Depth counts binders from the outside: the parameters are 0..n,
        // motive x is n + x, minor j is n + blocks + j, the major
        // n + blocks + m.
        let mut binders = a.param_types.clone();
        let ni = a.indices().len() as u32;
        let own_indices = self.variables(ni);
        for x in 0..blocks {
            // `T` at the parameters and at the indices, the innermost
            // binders
            let major = self.major(&a, x, x + ni)?;
            let major = self.apps(major, &own_indices);
            let sort = self.sort(u)?;
            let motive = self.pis(&[major], sort);
            let indices = self.indices_under(&a, x)?;
            binders.push(self.pis(&indices, motive));
        }
        for x in 0..blocks {
            let first = a.first_ctor(x);
            for (i, c) in a.ctors_of(x).iter().enumerate() {
                let j = first + i as u32;
                let base = n + blocks + j;
                let k = c.fields.len() as u32;
                // The fields, moved under the motives and the minors before.
                let mut fields = vec![];
                for (r, &f) in c.fields.iter().enumerate() {
                    fields.push(self.shift(f, blocks + j, r as u32)?);
                }
                let mut minor_binders = fields.clone();
                let rec = c.recursive.iter().enumerate();
                let rec: Vec<(usize, &Recursive)> =
                    rec.filter_map(|(r, x)| Some((r, x.as_ref()?))).collect();
                for (q, &(r, field_at)) in rec.iter().enumerate() {
                    let (bt, ar) = (field_at.block, field_at.args);
                    // The hypothesis for field r, at depth base + k + q.
                    let depth = base + k + q as u32;
                    // The field's argument types and its indices, moved from
                    // depth base + r to depth base + k + q.
                    let down = depth - (base + r as u32);
                    let (mut args, _) = self.all_binders(fields[r]);
                    for (i, a) in args.iter_mut().enumerate() {
                        *a = self.shift(*a, down, i as u32)?;
                    }
                    let mut body = self.variable(n + bt, depth + ar);
                    for &t in &field_at.at {
                        // under the motives and minors before, first
                        let t = self.shift(t, blocks + j, r as u32 + ar)?;
                        let t = self.shift(t, down, ar)?;
                        body = self.app(body, t);
                    }
                    let field = self.variable(base + r as u32, depth + ar);
                    let of = self.variables(ar);
                    let applied = self.apps(field, &of);
                    let body = self.app(body, applied);
                    minor_binders.push(self.pis(&args, body));
                }
                let depth = base + k + rec.len() as u32;
                // the constructor at the parameters, or at the nested
                // type's arguments, and at the fields
                let aux = a.aux(x);
                let levels = match aux {
                    None => self.own_levels(t),
                    Some(aux) => aux.levels.clone(),
                };
                let mut made = self.mk_constant(&c.name, &levels);
                match aux {
                    None => {
                        for p in 0..n {
                            let p = self.variable(p, depth);
                            made = self.app(made, p);
                        }
                    }
                    Some(aux) => {
                        for &d in &aux.args {
                            let d = self.shift(d, depth - n, 0)?;
                            made = self.app(made, d);
                        }
                    }
                }
                for r in 0..k {
                    let field = self.variable(base + r, depth);
                    made = self.app(made, field);
                }
                let mut result = self.variable(n + x, depth);
                for &t in &c.at {
                    let t = self.shift(t, blocks + j, k)?;
                    let t = self.shift(t, rec.len() as u32, 0)?;
                    result = self.app(result, t);
                }
                let result = self.app(result, made);
                binders.push(self.pis(&minor_binders, result));
            }
        }
        binders.extend(self.indices_under(&a, blocks + m)?);
        let depth = n + blocks + m + ni;
        let major = self.major(&a, b, depth - n)?;
        binders.push(self.apps(major, &own_indices));
        let mut result = self.variable(n + b, depth + 1);
        for q in 0..=ni {
            let q = self.bound(ni - q);
            result = self.app(result, q);
        }
        Ok(self.pis(&binders, result))
    }

    /// The variable bound at `level`, counted from the outside, below
    /// `depth` binders.
    fn variable(&mut self, level: u32, depth: u32) -> Id {
        self.bound(depth - 1 - level)
    }

    /// The `n` innermost variables, outermost first.
    fn variables(&mut self, n: u32) -> Vec<Id> {
        (0..n).rev().map(|i| self.bound(i)).collect()
    }

    /// The types of `a`'s indices, moved under `by` binders between them and
    /// the parameters.
    fn indices_under(&mut self, a: &Block, by: u32) -> Result<Vec<Id>> {
        let types = a.indices().iter().enumerate();
        types.map(|(q, &d)| self.shift(d, by, q as u32)).collect()
    }

    /// `e`, under binders for `values` and then `depth` more, with every
    /// name of a value replaced by it ([`Self::instantiate`]).
    fn instantiate_under(&mut self, e: Id, values: &[Id], depth: u32) -> Result<Id> {
        let push = |list, &v| self.values.push(list, v);
        let list = values.iter().fold(Values::NONE, push);
        self.put_values(e, values, list, depth)
    }

    /// The type of an admitted inductive's constant, at `levels`.
    pub(super) fn inductive_constant_type(
        &mut self,
        n: &str,
        levels: &[u32],
    ) -> Result<Option<Id>> {
        let us = self.store.list(levels);
        if let Some(&ty) = self.inductive_types.get(n) {
            return self.at_levels(ty, us).map(Some);
        }
        if let Some((t, k)) = self.ctor_of.get(n).cloned() {
            let key = (n.to_string(), vec![]);
            if let Some(&id) = self.primitive_types.get(&key) {
                return self.at_levels(id, us).map(Some);
            }
            let a = Arc::clone(&self.inductives[&t]);
            let c = &a.ctors()[k];
            let made = self.at_params(&t, a.block.params, c.fields.len() as u32);
            let made = self.apps(made, &c.at);
            let made = self.pis(&c.fields, made);
            let id = self.pis(&a.block.param_types, made);
            self.primitive_types.insert(key, id);
            return self.at_levels(id, us).map(Some);
        }
        if let Some((t, i)) = self.projection_of(n) {
            let key = (n.to_string(), vec![]);
            if let Some(&id) = self.primitive_types.get(&key) {
                return self.at_levels(id, us).map(Some);
            }
            let t = t.to_string();
            let a = Arc::clone(&self.inductives[&t]);
            // under the parameters and the value, whose own fields are those
            // before this one
            let mut under = self.variables(a.block.params + 1);
            let value = under.pop().expect("the value");
            let own = self.own_levels(&t);
            let before = self.projections(&t, &own, &under, value);
            under.extend(&before[..i]);
            let field = self.instantiate(a.ctors()[0].fields[i], &under)?;
            let of = self.at_params(&t, a.block.params, 0);
            let read = self.pis(&[of], field);
            let id = self.pis(&a.block.param_types, read);
            self.primitive_types.insert(key, id);
            return self.at_levels(id, us).map(Some);
        }
        if let Some((t, b)) = self.recursor_of(n) {
            // the parameters of the type come first here, then the motive's
            let own = self.inductives[t].block.level_params;
            let t = t.to_owned();
            let prop = self.inductives[&t].is_prop();
            if levels.len() != own as usize + usize::from(!prop) {
                return Err(format!("wrong universe arity for {n}"));
            }
            if own == 0 {
                let key = (n.to_owned(), levels.to_vec());
                if let Some(&id) = self.primitive_types.get(&key) {
                    return Ok(Some(id));
                }
                let id = self.recursor_type(&t, b, levels.first().copied().unwrap_or_default())?;
                self.primitive_types.insert(key, id);
                return Ok(Some(id));
            }
            let u = if prop {
                0
            } else {
                self.store.level_param(own)?
            };
            let key = (n.to_string(), vec![]);

            if let Some(&id) = self.primitive_types.get(&key) {
                return self.at_levels(id, us).map(Some);
            }
            let id = self.recursor_type(&t, b, u)?;
            self.primitive_types.insert(key, id);
            return self.at_levels(id, us).map(Some);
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
        let structure = self.inductives[&t].is_structure();
        let a = Arc::clone(&self.inductives[&t].block);
        let n = a.params as usize;
        let blocks = a.types() as usize;
        let m = a.all_ctors() as usize;
        let major_at = n + blocks + m;
        if args.len() <= major_at {
            return Ok(None);
        }
        let major = self.whnf(args[major_at])?;
        let (ctor, fields) = self.spine(major);
        let known = |k: &Self, c: Id| matches!(k.node(c), Node::Constant(c, _) if k.ctor_of.contains_key(&*c));
        if structure && !self.preserve_definitions && !known(self, ctor) {
            let Node::Constant(_, levels) = self.node(head) else {
                return Ok(None);
            };
            let levels = self.levels(levels);
            let own = &levels[..a.level_params as usize];
            let fields = self.projections(&t, own, &args[..n], major);
            let minor = n + blocks + a.first_ctor(b) as usize;
            let out = self.apps(args[minor], &fields);
            return Ok(Some(self.apps(out, &args[major_at + 1..])));
        }
        let Node::Constant(c, ctor_levels) = self.node(ctor) else {
            return Ok(None);
        };
        // Use the same constructor index as type lookup. Auxiliary
        // blocks specialize the original constructors in declaration order.
        let j = match self.ctor_of.get(&*c) {
            Some(&(_, j)) => j,
            None if &*c == PAIR_CTOR => 0,
            None => return Ok(None),
        };
        let Some(ci) = a.ctors_of(b).get(j).filter(|ci| ci.name == *c) else {
            return Ok(None);
        };
        // the arguments of the constructor before its fields: the type's
        // parameters, or the nested type's
        let p = a.aux(b).map_or(n, |x| x.args.len());
        if fields.len() != p + ci.fields.len() {
            return Ok(None);
        }
        let minor = n + blocks + (a.first_ctor(b) as usize) + j;
        // Reading a field of a struct, without putting the others in.
        if ci.recursive.iter().all(Option::is_none)
            && let Some(at) = self.picked(args[minor], ci.fields.len())
        {
            return Ok(Some(self.apps(fields[p + at], &args[major_at + 1..])));
        }
        let Node::Constant(_, levels) = self.node(head) else {
            return Ok(None);
        };
        let levels = self.levels(levels);
        let fixed = &args[..major_at];
        let mut out = self.apps(args[minor], &fields[p..]);
        // The ctor's type at the actual parameters and fields, to read the
        // argument types of a recursive field under functions.
        let at = self.levels(ctor_levels);
        let ctor_ty = match self.inductive_constant_type(&c, &at)? {
            Some(id) => id,
            None => self.primitive_type(&c, &self.levels(ctor_levels))?,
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
            let rec_head = self.mk_constant(&a.rec_name(bt), &levels);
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
                if !matches!(self.node(f), Node::Pi(..)) {
                    // that of a pair's second component is a function at
                    // the first
                    f = self.whnf(f)?;
                }
                for _ in 0..ar {
                    let Node::Pi(d, b) = self.node(f) else {
                        return Ok(None);
                    };
                    domains.push(d);
                    f = b;
                }
                // none of these names a binder, so they are the same below
                let mut xs = fixed.to_vec();
                let mut applied = field;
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
    use super::super::{CheckedLogicEnv, Term, corpus::list_inductive};
    use super::*;

    fn ctor(name: &str, r#type: Term) -> Ctor {
        Ctor {
            name: name.into(),
            r#type: r#type.into(),
        }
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
            levels: levels.iter().copied().map(Into::into).collect(),
        }
    }

    #[test]
    fn constructor_names_belong_to_the_whole_block() {
        let mut k = Kernel::default();
        let mut list = list_inductive();
        for name in ["List.nil", "List.rec"] {
            list.ctors[1].name = name.into();
            assert_eq!(
                k.admit_inductives(&[list.clone()]).unwrap_err(),
                format!("duplicate logical definition {name}")
            );
            assert!(k.inductive_of("List").is_none());
        }
        k.admit_inductives(&[list_inductive()]).unwrap();
    }

    #[test]
    fn semantic_records_do_not_resize_into_their_payload_universe() {
        let record = || constant("Record", vec![]);
        let mut decl = Inductive {
            level_params: 0,
            group: vec![],
            after: None,
            name: "Record".into(),
            params: 0,
            r#type: Term::Sort { level: 2.into() }.into(),
            ctors: vec![ctor(
                "Record.mk",
                pi(Term::Sort { level: 1.into() }, pi(bound(0), record())),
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
        decl.r#type = Term::Sort { level: 1.into() }.into();
        assert!(CheckedLogicEnv::with_inductives(&[decl.clone()], vec![]).is_err());
        decl.r#type = Term::Sort { level: 2.into() }.into();
        decl.ctors[0].r#type = pi(Term::Sort { level: 2.into() }, record()).into();
        assert!(CheckedLogicEnv::with_inductives(&[decl], vec![]).is_err());
    }

    /// A type that quantifies over small types may have parts of itself, and
    /// its recursor goes through them into a large type too.
    #[test]
    fn a_large_type_may_be_recursive() {
        let c = |n: &str| constant(n, vec![]);
        let lam = |domain: Term, body: Term| Term::Lam {
            domain: Box::new(domain),
            body: Box::new(body),
        };
        let large = |ctors: Vec<Ctor>| Inductive {
            level_params: 0,
            after: None,
            group: vec![],
            name: "Code".into(),
            params: 0,
            r#type: Term::Sort { level: 2.into() }.into(),
            ctors,
        };
        let code = || c("Code");
        let name = ctor("Code.Name", pi(Term::Sort { level: 1.into() }, code()));
        let join = ctor("Code.Join", pi(code(), pi(code(), code())));
        let decl = large(vec![name.clone(), join]);
        let mut env = CheckedLogicEnv::with_inductives(&[decl], vec![]).unwrap();
        let of = |t: Term| app(c("Code.Name"), t);
        let both = apps(c("Code.Join"), [of(c("Nat")), of(c("Bool"))]);
        // the type that the left part names
        let left = apps(
            constant("Code.rec", vec![2]),
            [
                lam(code(), Term::Sort { level: 1.into() }),
                lam(Term::Sort { level: 1.into() }, bound(0)),
                lam(
                    code(),
                    lam(
                        code(),
                        lam(
                            Term::Sort { level: 1.into() },
                            lam(Term::Sort { level: 1.into() }, bound(1)),
                        ),
                    ),
                ),
                both,
            ],
        );
        env.check(c("Nat.zero"), left.clone()).unwrap();
        assert!(env.check(c("Bool.true"), left).is_err());

        let nested = app(constant("List", vec![]), code());
        let decl = large(vec![name, ctor("Code.All", pi(nested, code()))]);
        assert!(CheckedLogicEnv::with_inductives(&[list_inductive(), decl], vec![]).is_err());
        let negative = ctor("Code.Fn", pi(pi(code(), c("Nat")), code()));
        assert!(CheckedLogicEnv::with_inductives(&[large(vec![negative])], vec![]).is_err());
    }

    /// A function that returns a field of a constructor gets that field, and
    /// one that does more, or takes more than the fields, is called.
    #[test]
    fn a_recursor_reads_the_field_that_is_asked_for() {
        let nat = || constant("Nat", vec![]);
        let number = |n: u32| Term::Nat {
            value: n.to_string(),
        };
        let lams = |n: usize, body: Term| {
            (0..n).fold(body, |body, _| Term::Lam {
                domain: Box::new(nat()),
                body: Box::new(body),
            })
        };
        let either = || constant("Either", vec![]);
        let of = |name: &str, n: usize| ctor(name, (0..n).fold(either(), |t, _| pi(nat(), t)));
        let decl = Inductive {
            level_params: 0,
            group: vec![],
            after: None,
            name: "Either".into(),
            params: 0,
            r#type: Term::Sort { level: 1.into() }.into(),
            ctors: vec![of("Either.Two", 2), of("Either.Three", 3)],
        };
        let mut k = Kernel::default();
        k.admit_inductives(&[decl]).unwrap();
        let two = apps(constant("Either.Two", vec![]), [10, 11].map(number));
        let three = apps(constant("Either.Three", vec![]), [20, 21, 22].map(number));
        let mut read = |result: Term, minors: [Term; 2], of: &Term, more: Option<u32>| {
            let motive = Term::Lam {
                domain: Box::new(either()),
                body: Box::new(result),
            };
            let [a, b] = minors;
            let call = apps(constant("Either.rec", vec![1]), [motive, a, b, of.clone()]);
            let e = k.input(&apps(call, more.map(number))).unwrap();
            let v = k.whnf(e).unwrap();
            let Node::Nat(n) = k.node(v) else {
                panic!("not a number")
            };
            k.number(n).into_owned()
        };
        for i in 0..2 {
            for j in 0..3 {
                let minors = || [lams(2, bound(1 - i)), lams(3, bound(2 - j))];
                assert_eq!(read(nat(), minors(), &two, None), (10 + i).into());
                assert_eq!(read(nat(), minors(), &three, None), (20 + j).into());
            }
        }
        let next = |i| app(constant("Nat.succ", vec![]), bound(i));
        let minors = || [lams(2, next(1)), lams(3, number(7))];
        assert_eq!(read(nat(), minors(), &two, None), 11_u32.into());
        assert_eq!(read(nat(), minors(), &three, None), 7_u32.into());
        // each returns a function of one more number
        let to_nat = || pi(nat(), nat());
        for (i, want) in [(0, 9_u32), (1, 22), (2, 21), (3, 20)] {
            let minors = [lams(3, bound(1)), lams(4, bound(i))];
            assert_eq!(read(to_nat(), minors, &three, Some(9)), want.into());
        }
    }

    #[test]
    fn a_small_claim_can_index_a_large_stake_without_resizing_it() {
        let small = Term::Sort { level: 1.into() };
        let large = Term::Sort { level: 2.into() };
        let head = |name| constant(name, vec![]);
        let claim = Inductive {
            level_params: 0,
            group: vec![],
            after: None,
            name: "Claim".into(),
            params: 2,
            r#type: pi(large.clone(), pi(small.clone(), small.clone())).into(),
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
        let ext = super::super::prelude::signature("funext", &[1, 2]).unwrap();
        env.check(constant("funext", vec![1, 2]), ext.clone())
            .unwrap();
        assert!(
            env.check(constant("funext", vec![1, 1]), ext.clone())
                .is_err()
        );
        assert!(env.check(constant("funext", vec![]), ext).is_err());
        let wrong = app(
            constant("funext", vec![1, 2]),
            Term::Sort { level: 1.into() },
        );
        assert!(env.infer(wrong).is_err());
    }

    /// One constructor and no recursive field is a structure, with Lean's
    /// eta rule; a type that mentions itself has none.
    #[test]
    fn a_structure_is_its_constructor_at_its_fields() {
        let pair = Inductive {
            level_params: 0,
            group: vec![],
            name: "Pair".into(),
            params: 0,
            r#type: Term::Sort { level: 1.into() }.into(),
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
            level_params: 0,
            group: vec![],
            name: "Rose".into(),
            params: 0,
            r#type: Term::Sort { level: 1.into() }.into(),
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
        k.admit_inductives(&[list_inductive()]).unwrap();
        let mut collision = rose.clone();
        collision.ctors[0].name = "Rose.rec_1".into();
        assert_eq!(
            k.admit_inductives(&[collision]).unwrap_err(),
            "duplicate logical definition Rose.rec_1"
        );
        assert!(k.inductive_of("Rose").is_none());
        assert!(k.inductive_of("Rose.node").is_none());
        k.admit_inductives(std::slice::from_ref(&rose)).unwrap();
        assert_eq!(k.recursor_of("Rose.rec_1"), Some(("Rose", 1)));
        assert!(k.recursor_of("Rose.rec_+1").is_none());

        let env = CheckedLogicEnv::with_inductives(&[list_inductive(), rose.clone()], vec![]);
        assert!(env.is_ok(), "{:?}", env.err());
        let e = CheckedLogicEnv::with_inductives(&[rose, list_inductive()], vec![])
            .err()
            .unwrap();
        assert!(e.contains("unknown logical constant List"), "{e}");
    }

    /// A type that nests in one of two types declared together takes both into
    /// its block, side by side and in their own order, as in Lean 4. It does
    /// so whichever it holds, also where the one doesn't contain the other.
    #[test]
    fn a_nested_type_brings_its_group() {
        let list = |t: Term| app(constant("List", vec![]), t);
        let type_ = |level: u32| Term::Sort {
            level: level.into(),
        };
        let group = vec!["Dir".to_string(), "Entry".to_string()];
        // `Dir<T> { mk(List<Entry<T>>) }` and `Entry<T> { mk(back) }`
        let container = |name: &str, field: Term| Inductive {
            level_params: 0,
            group: group.clone(),
            name: name.into(),
            params: 1,
            r#type: pi(type_(1), type_(1)).into(),
            after: None,
            ctors: vec![ctor(
                &format!("{name}.mk"),
                pi(type_(1), pi(field, app(constant(name, vec![]), bound(1)))),
            )],
        };
        let of = |t: &str, x: Term| app(constant(t, vec![]), x);
        let t = || constant("T", vec![]);
        let (dirs, entries) = (|| list(of("Dir", t())), || list(of("Entry", t())));
        let both = || [of("Dir", t()), of("Entry", t())];
        // what `Entry` holds, what `T` holds a list of, and the lists in the
        // block before and after the two
        for (back, held, before, after) in [
            (list(of("Dir", bound(0))), "Dir", dirs(), vec![entries()]),
            (list(of("Dir", bound(0))), "Entry", entries(), vec![dirs()]),
            (bound(0), "Dir", dirs(), vec![entries()]),
            (bound(0), "Entry", entries(), vec![]),
        ] {
            let mut k = Kernel::default();
            k.admit_inductives(&[list_inductive()]).unwrap();
            k.admit_inductives(&[
                container("Dir", list(of("Entry", bound(0)))),
                container("Entry", back),
            ])
            .unwrap();
            k.admit_inductives(&[tree_over(list(of(held, t())))])
                .unwrap();
            let block = Arc::clone(&k.inductives["T"].block);
            let found: Vec<Id> = block.aux.iter().map(|a| a.major).collect();
            let expected = [before].into_iter().chain(both()).chain(after);
            let expected: Vec<Id> = expected.map(|t| k.input(&t).unwrap()).collect();
            assert_eq!(found, expected, "{held}");
            // `T.leaf`, `T.node`, two for each kind of list, one each for the
            // two types
            assert_eq!(block.all_ctors() as usize, 2 + 2 * (expected.len() - 2) + 2);
        }
    }

    /// `PSigma (_ : first), second`, with `second` under the first component.
    fn pair_of(first: Term, second: Term) -> Term {
        let second = Term::Lam {
            domain: Box::new(first.clone()),
            body: Box::new(second),
        };
        apps(constant("PSigma", vec![1, 1]), [first, second])
    }

    /// `T.leaf : T` and `T.node : (field) -> T`.
    fn tree_over(field: Term) -> Inductive {
        let t = || constant("T", vec![]);
        Inductive {
            level_params: 0,
            group: vec![],
            name: "T".into(),
            params: 0,
            r#type: Term::Sort { level: 1.into() }.into(),
            after: None,
            ctors: vec![ctor("T.leaf", t()), ctor("T.node", pi(field, t()))],
        }
    }

    /// A type may nest in a pair, as in Lean 4, and the recursor goes through
    /// the pair to the part inside it.
    #[test]
    fn a_type_may_nest_in_a_pair() {
        let c = |n: &str| constant(n, vec![]);
        let lam = |domain: Term, body: Term| Term::Lam {
            domain: Box::new(domain),
            body: Box::new(body),
        };
        let pair = || pair_of(c("Nat"), c("T"));
        let tree = tree_over(pair());
        let mut env = CheckedLogicEnv::with_inductives(&[tree], vec![]).unwrap();
        // a leaf counts 0, and a node one more than the tree in its pair
        let one_more = app(c("Nat.succ"), bound(0));
        let depth = |t: Term| {
            apps(
                constant("T.rec", vec![1]),
                [
                    lam(c("T"), c("Nat")),
                    lam(pair(), c("Nat")),
                    c("Nat.zero"),
                    lam(pair(), lam(c("Nat"), one_more.clone())),
                    lam(c("Nat"), lam(c("T"), lam(c("Nat"), bound(0)))),
                    t,
                ],
            )
        };
        let node = |t: Term| {
            let second = lam(c("Nat"), c("T"));
            let mk = constant("PSigma.mk", vec![1, 1]);
            app(c("T.node"), apps(mk, [c("Nat"), second, c("Nat.zero"), t]))
        };
        let one = || app(c("Nat.succ"), c("Nat.zero"));
        let two = || app(c("Nat.succ"), one());
        let mut is = |t: Term, n: Term| {
            let eq = apps(constant("Eq", vec![1]), [c("Nat"), depth(t), n.clone()]);
            let refl = apps(constant("Eq.refl", vec![1]), [c("Nat"), n]);
            env.check(refl, eq).is_ok()
        };
        assert!(is(c("T.leaf"), c("Nat.zero")));
        assert!(is(node(node(c("T.leaf"))), two()));
        assert!(!is(node(node(c("T.leaf"))), one()));

        // a list of pairs, and a pair in a pair
        let listed = tree_over(app(c("List"), pair()));
        CheckedLogicEnv::with_inductives(&[list_inductive(), listed], vec![]).unwrap();
        let twice = tree_over(pair_of(c("Nat"), pair_of(c("T"), c("T"))));
        CheckedLogicEnv::with_inductives(&[twice], vec![]).unwrap();
    }

    /// A pair hides no occurrence that is not strictly positive, in either
    /// component.
    #[test]
    fn a_pair_does_not_make_an_occurrence_positive() {
        let c = |n: &str| constant(n, vec![]);
        let takes = || pi(c("T"), c("Nat"));
        for field in [
            takes(),
            pair_of(takes(), c("Nat")),
            pair_of(c("Nat"), takes()),
            pair_of(c("Nat"), pair_of(c("Nat"), takes())),
            pair_of(c("Nat"), pi(takes(), c("T"))),
        ] {
            let e = CheckedLogicEnv::with_inductives(&[tree_over(field)], vec![])
                .err()
                .unwrap();
            assert!(e.contains("positive"), "{e}");
        }
    }

    /// `n` enums, each held by others in a box, an option of a box and a
    /// vector, as `std`'s are (13 types for each enum, 18 constructors).
    fn group_of(k: &mut Kernel, n: usize) -> Vec<Inductive> {
        let c = |n: &str| constant(n, vec![]);
        let ty = || Term::Sort { level: 1.into() };
        // `name (T : Type)` with the constructors' fields, each a number or
        // a container of `T`
        let mut container = |name: &str, ctors: &[&[&str]]| {
            let field = |f: &str, r: u32| {
                f.split(' ')
                    .rev()
                    .fold(None, |of: Option<Term>, x| match (x, of) {
                        ("T", _) => Some(bound(r)),
                        (x, None) => Some(c(x)),
                        (x, Some(of)) => Some(app(c(x), of)),
                    })
            };
            let ctors = ctors.iter().enumerate().map(|(j, fields)| {
                let made = app(c(name), bound(fields.len() as u32));
                let made = (fields.iter().enumerate().rev())
                    .fold(made, |t, (r, f)| pi(field(f, r as u32).unwrap(), t));
                ctor(&format!("{name}.c{j}"), pi(ty(), made))
            });
            let i = Inductive {
                level_params: 0,
                name: name.into(),
                params: 1,
                r#type: pi(ty(), ty()).into(),
                ctors: ctors.collect(),
                after: None,
                group: vec![],
            };
            k.admit_inductives(&[i]).unwrap();
        };
        container("Opt", &[&[], &["T"]]);
        container("Slot", &[&[], &["T"]]);
        container("L", &[&[], &["T", "L T"]]);
        container("Full", &[&["T"]]);
        container("ClaimF", &[&["Full T", "Nat"]]);
        container("LiveF", &[&["ClaimF T"]]);
        container("Box", &[&["Nat", "Nat", "LiveF T"]]);
        container("Slots", &[&["L Slot T"]]);
        container("ClaimS", &[&["Slots T", "Nat"]]);
        container("LiveS", &[&["ClaimS T"]]);
        container("Run", &[&["Nat", "LiveS T"]]);
        container("Vec", &[&["Nat", "Nat", "Nat", "Run T"]]);
        let group: Vec<String> = (0..n).map(|i| format!("T{i}")).collect();
        let at = |i: usize| c(&format!("T{}", i % n));
        (0..n)
            .map(|i| {
                let held = |x: &str, t: Term| app(c(x), t);
                let b = pi(
                    held("Box", at(i + 1)),
                    pi(held("Opt", held("Box", at(i + 2))), at(i)),
                );
                Inductive {
                    level_params: 0,
                    name: group[i].clone(),
                    params: 0,
                    r#type: ty().into(),
                    ctors: vec![
                        ctor(&format!("T{i}.a"), pi(c("Nat"), at(i))),
                        ctor(&format!("T{i}.b"), b),
                        ctor(&format!("T{i}.c"), pi(held("Vec", at(i + 3)), at(i))),
                    ],
                    after: None,
                    group: group.clone(),
                }
            })
            .collect()
    }

    /// `T.rec` of type `b` of a block without parameters, at `motive` for
    /// each type and `minor` for each constructor, both under `under`
    /// binders. A minor is given under its fields and hypotheses.
    fn by_recursor(
        k: &mut Kernel,
        a: &Block,
        b: u32,
        mut motive: impl FnMut(&mut Kernel, u32) -> Id,
        mut minor: impl FnMut(&mut Kernel, u32, usize, &AdmittedCtor) -> Id,
    ) -> Id {
        let mut motives = vec![];
        for x in 0..a.types() {
            let major = k.major(a, x, 0).unwrap();
            let result = motive(k, x);
            motives.push(k.intern(Node::Lam(major, result)));
        }
        let mut args = motives.clone();
        for x in 0..a.types() {
            for (j, c) in a.ctors_of(x).iter().enumerate() {
                let mut t = minor(k, x, j, c);
                let count = c.fields.len() as u32;
                let recursive: Vec<_> = (c.recursive.iter().enumerate())
                    .filter_map(|(r, x)| Some((r as u32, x.as_ref()?.block)))
                    .collect();
                for (q, &(r, block)) in recursive.iter().enumerate().rev() {
                    let field = k.bound(count + q as u32 - 1 - r);
                    let m = k
                        .shift(motives[block as usize], count + q as u32, 0)
                        .unwrap();
                    let Node::Lam(_, body) = k.node(m) else {
                        unreachable!()
                    };
                    let ih = k.instantiate(body, &[field]).unwrap();
                    t = k.intern(Node::Lam(ih, t));
                }
                for &f in c.fields.iter().rev() {
                    t = k.intern(Node::Lam(f, t));
                }
                args.push(t);
            }
        }
        let rec = k.mk_constant(&a.rec_name(b), &[1]);
        k.apps(rec, &args)
    }

    /// The measure of declared type `b`: one more than those of its parts.
    fn measure(k: &mut Kernel, a: &Block, b: u32) -> Id {
        let nat = k.constant("Nat");
        by_recursor(
            k,
            a,
            b,
            |_, _| nat,
            |k, _, _, c| {
                let mut sum = k.constant("Nat.zero");
                for i in 0..c.recursive.iter().flatten().count() as u32 {
                    let (add, part) = (k.constant("Nat.add"), k.bound(i));
                    sum = k.apps(add, &[sum, part]);
                }
                let succ = k.constant("Nat.succ");
                k.app(succ, sum)
            },
        )
    }

    /// `T.cases` of declared type `b`: `fun C m_1 .. => T.rec ..`, with the
    /// minor premise `m_j` of constructor `j` taking its fields alone, or, to
    /// be refused, that of the constructor `other` after it.
    fn cases(k: &mut Kernel, a: &Block, b: u32, other: usize) -> Id {
        let own = &a.own[b as usize];
        let n = own.ctors.len() as u32;
        let (nat, zero) = (k.constant("Nat"), k.constant("Nat.zero"));
        let motive = |k: &mut Kernel, x: u32| match x == b {
            true => {
                let (motive, value) = (k.bound(n + 1), k.bound(0));
                k.app(motive, value)
            }
            false => nat,
        };
        let mut t = by_recursor(k, a, b, motive, |k, x, j, c| {
            if x != b {
                return zero;
            }
            let fields = c.fields.len() as u32;
            let parts = c.recursive.iter().flatten().count() as u32;
            let j = ((j + other) % own.ctors.len()) as u32;
            let minor = k.bound(fields + parts + n - 1 - j);
            let of: Vec<Id> = (0..fields).rev().map(|r| k.bound(parts + r)).collect();
            k.apps(minor, &of)
        });
        for (j, c) in own.ctors.iter().enumerate().rev() {
            let fields = c.fields.len() as u32;
            let (head, xs) = (k.constant(&c.name), k.variables(fields));
            let made = k.apps(head, &xs);
            let motive = k.bound(fields + j as u32);
            let made = k.app(motive, made);
            let ty = k.pis(&c.fields, made);
            t = k.intern(Node::Lam(ty, t));
        }
        let (ty, small) = (k.constant(&own.name), k.intern(Node::Sort(1)));
        let motive = k.pis(&[ty], small);
        k.intern(Node::Lam(motive, t))
    }

    /// `cases` of type `b` at its first constructor, with minor premises that
    /// give a number for each constructor.
    fn read(k: &mut Kernel, a: &Block, b: u32, cases: Id) -> Id {
        let own = &a.own[b as usize];
        let (nat, zero) = (k.constant("Nat"), k.constant("Nat.zero"));
        let ty = k.constant(&own.name);
        let mut args = vec![k.intern(Node::Lam(ty, nat))];
        let mut n = zero;
        for c in &own.ctors {
            let succ = k.constant("Nat.succ");
            n = k.app(succ, n);
            let lam = |m, &f| k.intern(Node::Lam(f, m));
            args.push(c.fields.iter().rev().fold(n, lam));
        }
        let first = k.constant(&own.ctors[0].name);
        args.push(k.app(first, zero));
        k.apps(cases, &args)
    }

    /// The recursors of a group's types take the whole block, and case
    /// analysis defined by one is refused when two constructors are swapped.
    #[test]
    fn types_that_contain_each_other_are_admitted_together() {
        let mut k = Kernel::default();
        let types = group_of(&mut k, 4);
        for (i, wrong) in [
            types[..3].to_vec(),
            types[1..].to_vec(),
            types.iter().rev().cloned().collect(),
        ]
        .iter()
        .enumerate()
        {
            let e = k.admit_inductives(wrong).unwrap_err();
            assert!(e.contains("not listed together"), "{i}: {e}");
        }
        k.admit_inductives(&types).unwrap();
        assert_eq!(k.recursor_of("T2.rec"), Some(("T2", 2)));
        assert_eq!(k.recursor_of("T0.rec_1"), Some(("T0", 4)));
        assert_eq!(k.recursor_of("T0.rec_48"), Some(("T0", 51)));
        assert_eq!(k.recursor_of("T0.rec_49"), None);
        assert_eq!(k.recursor_of("T1.rec_1"), None);
        let a = Arc::clone(&k.inductives["T0"].block);
        assert_eq!((a.types(), a.all_ctors()), (13 * 4, 18 * 4));
        for b in 0..4 {
            let t = measure(&mut k, &a, b);
            k.infer(t).unwrap();
            let wrong = cases(&mut k, &a, b, 1);
            assert!(k.infer(wrong).is_err());
            let t = cases(&mut k, &a, b, 0);
            k.infer(t).unwrap();
            let read = read(&mut k, &a, b, t);
            let ty = k.infer(read).unwrap();
            let (nat, zero, succ) = (
                k.constant("Nat"),
                k.constant("Nat.zero"),
                k.constant("Nat.succ"),
            );
            assert!(k.equal(ty, nat).unwrap());
            let one = k.app(succ, zero);
            assert!(k.equal(read, one).unwrap());
            assert!(!k.equal(read, zero).unwrap());
        }
    }

    /// What a large group costs. Run it alone.
    #[test]
    #[ignore = "prints times"]
    fn time_of_a_large_group() {
        let sizes = std::env::var("SIZES").unwrap_or("5 20 60".into());
        for n in sizes.split(' ').map(|n| n.parse::<usize>().unwrap()) {
            let mut k = Kernel::default();
            let types = group_of(&mut k, n);
            let timed = |k: &mut Kernel, what: &str, run: &mut dyn FnMut(&mut Kernel)| {
                let start = std::time::Instant::now();
                run(k);
                let took = start.elapsed().as_secs_f64() * 1e3;
                eprintln!("{n} types: {what} {took:.1} ms");
            };
            timed(&mut k, "admission", &mut |k| {
                k.admit_inductives(&types).unwrap()
            });
            let a = Arc::clone(&k.inductives["T0"].block);
            let all = |k: &mut Kernel, f: &dyn Fn(&mut Kernel, u32) -> Id| -> Vec<Id> {
                (0..n as u32).map(|b| f(k, b)).collect()
            };
            let mut terms = vec![];
            timed(&mut k, "measures made", &mut |k| {
                terms = all(k, &|k, b| measure(k, &a, b))
            });
            timed(&mut k, "measures checked", &mut |k| {
                for &t in &terms {
                    k.infer(t).unwrap();
                }
            });
            timed(&mut k, "cases made", &mut |k| {
                terms = all(k, &|k, b| cases(k, &a, b, 0))
            });
            timed(&mut k, "cases checked", &mut |k| {
                for &t in &terms {
                    k.infer(t).unwrap();
                }
            });
            let zero = k.constant("Nat.zero");
            timed(&mut k, "one match unfolded for each type", &mut |k| {
                for (b, &t) in terms.iter().enumerate() {
                    let read = read(k, &a, b as u32, t);
                    assert!(!k.equal(read, zero).unwrap());
                }
            });
        }
    }
}

thread_local!(pub(crate) static STORED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) });
fn stored() -> bool {
    STORED.get()
}

//! How much a logic fn uses of its run-time type parameters.
//!
//! Core gives a run-time type parameter `T` the following variables: its snapshot
//! type, its model type, its model function, its layout, its exact type, and
//! those of `Snap<T>`, `ModelOf<T>` and `T` as arguments (`k::ExactAs`). A
//! logic fn takes those that it uses. `Ptr<T>::loc` is about an address and
//! uses none, `layout_size<T>` uses the layout, and only what is about records
//! in memory, as a `Box<T>` is, uses the exact type. So neither `@(ptr.loc() === a)` nor
//! `@(n === layout_size<T>())` mentions the snapshot type of `T`, and a type
//! that holds itself behind a pointer can have such fields
//! (`core.decl.inductive` allows no mention of it there).
//!
//! What a fn uses is read off its typed tree before any logic is lowered,
//! since a call has to pass what the callee takes. This may say more than
//! what is used, never less: a form that is not read here uses all of every
//! parameter. Were it to say less, the kernel would refuse the fn, whose
//! value would name a variable that it does not bind.

use super::visit::Visit;
use super::{BTreeMap, BTreeSet, t};

/// How much is used of a type parameter, each more than the one before.
#[derive(
    Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize,
)]
pub enum Used {
    Nothing,
    Layout,
    /// All but its exact types.
    Values,
    /// These and its own exact type.
    Exact,
    All,
    /// The observation of a fixed union, in addition to the ordinary
    /// type variables. A logic fn passes it only to one that needs it.
    Storage,
}

impl Used {
    /// How many of the exact types (`ExactAs::ALL`) it takes.
    pub(super) fn exact(self) -> usize {
        match self {
            Used::All | Used::Storage => 4,
            Used::Exact => 1,
            _ => 0,
        }
    }

    /// Of `vars`, one for each of the variables of a type parameter
    /// (`logic::type_vars`), those that a logic fn that uses this much takes.
    pub(super) fn taken<T>(self, vars: impl IntoIterator<Item = T>) -> impl Iterator<Item = T> {
        let (from, to) = match self {
            Used::Nothing => (0, 0),
            Used::Layout => (3, 4),
            Used::Values => (0, 4),
            Used::Exact => (0, 5),
            Used::All => (0, 8),
            Used::Storage => (0, 9),
        };
        vars.into_iter().take(to).skip(from)
    }
}

/// Of the run-time type parameters of a logic fn, by name, those of which it
/// does not use all.
pub type UsedParams = BTreeMap<String, Used>;

/// Whether the snapshot type of a declared type names the exact types of its
/// argument at a type parameter. Its fields' proofs may be about records.
#[derive(
    Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize,
)]
pub enum Exact {
    Unused,
    /// Only where the argument is no type parameter: that it meets the
    /// parameter's bounds is shown by an implementation at all of its parts.
    Bounds,
    /// Its own exact type.
    Used,
    /// Also those of the types of the logic made from it.
    Logic,
}

impl Exact {
    /// Whether it is named whatever the argument is.
    pub(super) fn always(self) -> bool {
        self >= Exact::Used
    }

    /// Of the exact types that `at` works out, one for each of
    /// `ExactAs::ALL`, those that are named whatever the argument is.
    pub(super) fn named<T>(self, at: impl FnOnce() -> [Option<T>; 4]) -> [Option<T>; 4] {
        let none = || [const { None }; 4];
        match self {
            Exact::Unused | Exact::Bounds => none(),
            Exact::Used => {
                let [itself, ..] = at();
                [itself, None, None, None]
            }
            Exact::Logic => at(),
        }
    }
}

/// [`Exact`] for each type parameter of a declared type, in order.
pub type ExactParams = Vec<Exact>;

/// What was found out of each of some declarations, by its path.
type ByPath<T> = Vec<(String, T)>;

/// How much of its type parameter `a` a logic fn uses.
pub(super) fn of_param(used: Option<&UsedParams>, a: &str) -> Used {
    used.and_then(|u| u.get(a)).copied().unwrap_or(Used::All)
}

/// A logic fn: its path, its declaration and its tree.
pub(super) type LogicFn<'a> = (&'a str, &'a t::TypedDecl, &'a t::FnDecl);

/// What was found out before of the declarations that are not read.
pub(super) trait Known {
    /// What the logic fn at a path uses of its type parameter at a position.
    fn of_fn(&self, path: &str, i: usize) -> Used;

    /// That of the snapshot type of the type at a path.
    fn of_type(&self, path: &str, i: usize) -> Exact;

    /// Whether the type at a path has its own `Model` implementation, which
    /// takes all of its parameters.
    fn own_model(&self, path: &str) -> bool;

    /// Whether the type at a path is of the logic.
    fn logical(&self, path: &str) -> bool;
}

/// What each of `fns` uses of its run-time type parameters, for those that
/// do not use all, and what the snapshot types of the types that `types`
/// declare use. The declarations are read together, from nothing up.
pub(super) fn of(
    fns: &[LogicFn<'_>],
    types: &[&t::TypedDecl],
    known: &impl Known,
) -> (ByPath<UsedParams>, ByPath<ExactParams>) {
    // of each of its parameters in order, what is known to be used
    let mut used: Uses<'_> = Uses {
        fns: fns
            .iter()
            .map(|&(path, d, f)| (path, start(d, f)))
            .collect(),
        types: (types.iter())
            .map(|d| {
                let path = d.path_of(d.path);
                let used = match known.own_model(path) {
                    true => Used::All,
                    false => Used::Values,
                };
                (path, vec![used; type_params(d).len()])
            })
            .collect(),
    };
    loop {
        let mut changed = false;
        for &(path, d, f) in fns {
            if let Some(after) = used.after(&used.fns[path], d, Some(f), known) {
                used.fns.insert(path, after);
                changed = true;
            }
        }
        for d in types {
            let path = d.path_of(d.path);
            if let Some(after) = used.after(&used.types[path], d, None, known) {
                used.types.insert(path, after);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut out = vec![];
    for &(path, _, f) in fns {
        let used: UsedParams = (f.type_params.iter().zip(&used.fns[path]))
            .filter(|(_, used)| **used != Used::All)
            .map(|(q, used)| (q.name.clone(), *used))
            .collect();
        if !used.is_empty() {
            out.push((path.to_string(), used));
        }
    }
    let types = (types.iter())
        .map(|d| {
            let path = d.path_of(d.path);
            let exact = (type_params(d).iter().zip(&used.types[path])).map(|(q, u)| exact(q, *u));
            (path.to_string(), exact.collect())
        })
        .collect();
    (out, types)
}

fn exact(q: &t::TyParam, used: Used) -> Exact {
    match used {
        Used::All | Used::Storage => Exact::Logic,
        Used::Exact => Exact::Used,
        _ if q.bounds.is_empty() => Exact::Unused,
        _ => Exact::Bounds,
    }
}

fn type_params(d: &t::TypedDecl) -> &[t::TyParam] {
    match &d.kind {
        t::DeclKind::Struct(s) => &s.type_params,
        t::DeclKind::Enum(e) => &e.type_params,
        _ => &[],
    }
}

/// What the declarations that are read together are known to use so far.
struct Uses<'a> {
    fns: BTreeMap<&'a str, Vec<Used>>,
    types: BTreeMap<&'a str, Vec<Used>>,
}

impl<'d> Uses<'d> {
    /// What the logic fn `f` in `d`, or else the type that `d` declares, uses
    /// of its type parameters: `before` and what it says, where that is more.
    fn after<'a, K: Known>(
        &'a self,
        before: &[Used],
        d: &'a t::TypedDecl,
        f: Option<&'a t::FnDecl>,
        known: &'a K,
    ) -> Option<Vec<Used>>
    where
        'd: 'a,
    {
        if before.iter().all(|u| *u == Used::Storage) {
            return None;
        }
        let params = f.map_or_else(|| type_params(d), |f| &f.type_params);
        let mut walk = Walk {
            d,
            names: params.iter().map(|q| q.name.as_str()).collect(),
            used: before.to_vec(),
            seen: BTreeSet::new(),
            uses: self,
            known,
        };
        match f {
            Some(f) => walk.logic_fn(f),
            None => walk.fields(d),
        }
        Some(walk.used).filter(|after| after != before)
    }
}

/// What `f` uses whatever its tree says, by parameter. A language item is a
/// definition of Core's, over what its values are, or a part of a type's
/// layout, or makes a record. A logic fn with neither a body nor a definition
/// of Core's says something of a type itself if no value that it takes or
/// gives has the type in its own. A bound's evidence is over its parameter.
fn start(d: &t::TypedDecl, f: &t::FnDecl) -> Vec<Used> {
    let lang = f.attrs.lang.as_deref();
    let layout = lang.is_some_and(|l| l.starts_with("layout."));
    let record =
        lang == Some("typed.record.mk") || lang.is_some_and(|name| name.starts_with("parts."));
    let opaque = lang.is_none() && f.body.is_none();
    let signed = |a: &str| {
        let locals = f.locals.iter().map(|l| l.ty);
        locals.chain([f.ret]).any(|ty| mentions(d, ty, a))
    };
    let whole = (lang.is_some() && !layout)
        || f.decidable.is_some()
        || f.decreases.is_some()
        || !f.wheres.is_empty();
    let used = |q: &t::TyParam| {
        if lang == Some("parts.common_observe") {
            Used::Storage
        } else if record || q.logical || q.r#const || (opaque && !signed(&q.name)) {
            Used::All
        } else if whole || !q.bounds.is_empty() {
            Used::Values
        } else if layout {
            Used::Layout
        } else {
            Used::Nothing
        }
    };
    f.type_params.iter().map(used).collect()
}

/// Whether the type `ty` has the type parameter `a` in it.
fn mentions(d: &t::TypedDecl, ty: t::TyId, a: &str) -> bool {
    let any = |tys: &[t::TyId]| tys.iter().any(|u| mentions(d, *u, a));
    match d.ty(ty) {
        t::Ty::Param(b) => a == b,
        t::Ty::Ptr(u) | t::Ty::Static(u) | t::Ty::Slice(u) | t::Ty::Snap(u) => any(&[*u]),
        t::Ty::Array { elem, .. } => any(&[*elem]),
        t::Ty::Tuple(parts) | t::Ty::Dependent { parts, .. } => any(parts),
        t::Ty::Adt { args, .. } | t::Ty::Assoc { args, .. } => any(args),
        t::Ty::Arrow { param, ret } => any(&[*param, *ret]),
        t::Ty::FnPtr { params, ret, .. } | t::Ty::ExternFn { params, ret, .. } => {
            any(params) || any(&[*ret])
        }
        _ => false,
    }
}

struct Walk<'a, K> {
    d: &'a t::TypedDecl,
    names: Vec<&'a str>,
    used: Vec<Used>,
    /// The types already read, and how much of each was used: many
    /// expressions have the same type, which may hold expressions itself.
    seen: BTreeSet<(u32, Used)>,
    uses: &'a Uses<'a>,
    known: &'a K,
}

impl<'a, K: Known> Walk<'a, K> {
    /// What the logic fn at `path` uses of its type parameter at `i`.
    fn callee(&self, path: &str, i: usize) -> Used {
        match self.uses.fns.get(path) {
            Some(own) => own.get(i).copied().unwrap_or(Used::All),
            None => self.known.of_fn(path, i),
        }
    }

    /// What a type that names the type at `path` uses of its argument `u` at
    /// `i`, where it uses `how` much of the whole.
    fn argument(&self, path: &str, i: usize, u: t::TyId, how: Used) -> Used {
        let exact = match self.uses.types.get(path) {
            // whether it has bounds matters only for an argument that is no
            // type parameter, of which this says more than is used
            Some(own) => match own.get(i) {
                Some(Used::All | Used::Storage) | None => Exact::Logic,
                Some(Used::Exact) => Exact::Used,
                Some(_) => Exact::Bounds,
            },
            None => self.known.of_type(path, i),
        };
        let least = match exact {
            Exact::Logic => Used::All,
            Exact::Used => Used::Exact,
            Exact::Bounds if !matches!(self.d.ty(u), t::Ty::Param(_)) => Used::All,
            Exact::Bounds | Exact::Unused => Used::Values,
        };
        match how {
            Used::Nothing | Used::Layout => how,
            // how it stands in a type of the logic is part of that one's
            // exact type (`core.type.logical`)
            Used::Exact if self.known.logical(path) => Used::All,
            _ => how.max(least),
        }
    }

    /// How much of `T` the exact type of `Snap<T>` uses, or that of a function
    /// type of the logic with `T` in it, where `how` much of the whole is used.
    fn in_logic(how: Used) -> Used {
        match how >= Used::Exact {
            true => Used::All,
            false => Used::Values,
        }
    }

    /// The types of the fields of the type that `d` declares.
    fn fields(&mut self, d: &'a t::TypedDecl) {
        match &d.kind {
            t::DeclKind::Struct(s) => s.fields.iter().for_each(|f| self.ty(f.ty)),
            t::DeclKind::Enum(e) => {
                let fields = e.variants.iter().flat_map(|(_, fields)| fields);
                fields.for_each(|f| self.ty(f.ty));
            }
            _ => self.every(),
        }
    }

    fn logic_fn(&mut self, f: &'a t::FnDecl) {
        for l in &f.locals {
            self.ty(l.ty);
        }
        for (_, default) in &f.generic {
            self.exprs(default);
        }
        for ty in (f.needs.iter().map(|n| n.ty)).chain(f.gives.iter().map(|g| g.ty)) {
            self.ty(ty);
        }
        self.ty(f.ret);
        if let Some(b) = &f.body {
            self.block(b);
        }
    }

    fn every(&mut self) {
        for u in &mut self.used {
            *u = (*u).max(Used::All);
        }
    }

    /// Uses the type `ty`: all of it, what its values are, or its layout alone.
    fn of_type(&mut self, ty: t::TyId, how: Used) {
        if how == Used::Nothing || !self.seen.insert((ty.0, how)) {
            return;
        }
        match self.d.ty(ty) {
            t::Ty::Param(a) => {
                for (name, used) in self.names.iter().zip(&mut self.used) {
                    if name == a {
                        *used = how.max(*used);
                    }
                }
            }
            // The logic has one type of pointers, whatever they point at
            // (`core.check.snapshot.ptr`). Their exact types differ.
            t::Ty::Ptr(u) if how >= Used::Exact => self.of_type(*u, how),
            t::Ty::Ptr(_) => {}
            // a handle's snapshot is that of what it leads to
            t::Ty::Static(u) => self.of_type(*u, how),
            t::Ty::Int(_)
            | t::Ty::Bool
            | t::Ty::Char
            | t::Ty::Float { .. }
            | t::Ty::Str
            | t::Ty::Never
            | t::Ty::Nat
            | t::Ty::IntLogic
            | t::Ty::Prop
            | t::Ty::Const(_) => {}
            t::Ty::Tuple(parts) | t::Ty::Dependent { parts, .. } => {
                parts.iter().for_each(|u| self.of_type(*u, how));
            }
            t::Ty::Array { elem, .. } => self.of_type(*elem, how),
            t::Ty::Slice(u) => self.of_type(*u, how.max(Used::Values)),
            t::Ty::Snap(u) => self.of_type(*u, Self::in_logic(how)),
            t::Ty::Arrow { param, ret } => {
                [*param, *ret]
                    .iter()
                    .for_each(|u| self.of_type(*u, Self::in_logic(how)));
            }
            t::Ty::Adt {
                path,
                args,
                indices,
                ..
            } => {
                let path = self.d.path_of(*path);
                for (i, u) in args.iter().enumerate() {
                    self.of_type(*u, self.argument(path, i, *u, how));
                }
                self.terms(indices);
            }
            // `ModelOf<T>` among them
            t::Ty::Assoc { args, indices, .. } => {
                args.iter()
                    .for_each(|u| self.of_type(*u, Self::in_logic(how)));
                self.terms(indices);
            }
            t::Ty::Proof(p) => self.expr(self.d.term(*p)),
            // found from the call's arguments, which are read
            t::Ty::Infer => {}
            t::Ty::Any { .. } => self.every(),
            t::Ty::Bound { .. } => {}
            t::Ty::FnPtr { .. } | t::Ty::ExternFn { .. } | t::Ty::Closure(_) => self.every(),
        }
    }
}

impl<'a, K: Known> Visit<'a> for Walk<'a, K> {
    fn tree(&self) -> &'a t::TypedDecl {
        self.d
    }

    fn ty(&mut self, ty: t::TyId) {
        self.of_type(ty, Used::Values);
    }

    // A proposition's parameters precede its indices. Constructors
    // and elimination use the same arguments, including exact types.
    fn proposition(&mut self, prop: t::PathId, types: &[t::TyId]) {
        let path = self.d.path_of(prop);
        for (i, u) in types.iter().enumerate() {
            self.of_type(*u, self.callee(path, i));
        }
    }

    fn call(&mut self, callee: &'a t::Callee) {
        let path = self.d.path_of(callee.item);
        for (i, u) in callee.types.iter().enumerate() {
            let how = self.callee(path, i);
            self.of_type(*u, how);
        }
        self.exprs(&callee.logical);
        self.exprs(callee.agree.iter().map(|a| &a.term));
        self.impls(&callee.impls);
        if !callee.outputs.is_empty() {
            self.every();
        }
    }

    /// An implementation says what it says of all of its type arguments.
    fn impls(&mut self, impls: &'a [t::ImplRef]) {
        for r in impls {
            match r {
                t::ImplRef::Impl {
                    args,
                    indices,
                    impls,
                    ..
                } => {
                    args.iter().for_each(|u| self.of_type(*u, Used::All));
                    self.terms(indices);
                    self.impls(impls);
                }
                t::ImplRef::Bound(r, ty) => {
                    self.tys(&r.args);
                    self.ty(*ty);
                }
                t::ImplRef::Builtin { elems, impls, .. } => {
                    elems.iter().for_each(|u| self.of_type(*u, Used::All));
                    self.impls(impls);
                }
            }
        }
    }

    fn unread(&mut self) {
        self.every();
    }
}

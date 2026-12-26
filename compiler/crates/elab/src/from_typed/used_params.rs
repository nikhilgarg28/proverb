//! How much a logic fn uses of its run-time type parameters.
//!
//! Core gives a run-time type parameter `T` four variables: its snapshot
//! type, its model type, its model function and its layout. A logic fn takes
//! those that it uses. `Ptr<T>::loc` is about an address and uses none, and
//! `layout_size<T>` uses the layout. So neither `@(ptr.loc() === a)` nor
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
    All,
}

/// Of the run-time type parameters of a logic fn, by name, those of which it
/// does not use all.
pub type UsedParams = BTreeMap<String, Used>;

/// Of `vars`, one for each of the four variables of the type parameter `a`
/// (`logic::type_vars`), those that a logic fn takes.
pub(super) fn taken<T>(
    used: Option<&UsedParams>,
    a: &str,
    vars: impl IntoIterator<Item = T>,
) -> impl Iterator<Item = T> {
    let used = used.and_then(|u| u.get(a)).copied();
    let left_out = match used.unwrap_or(Used::All) {
        Used::All => 0,
        // the last of the four
        Used::Layout => 3,
        Used::Nothing => 4,
    };
    vars.into_iter().skip(left_out)
}

/// A logic fn: its path, its declaration and its tree.
pub(super) type LogicFn<'a> = (&'a str, &'a t::TypedDecl, &'a t::FnDecl);

/// What each of `fns` uses of its run-time type parameters, for those that
/// do not use all. The calls among `fns` are read together, from nothing up.
/// `known(path, i)` is what a logic fn that is none of `fns` uses of its
/// type parameter at `i`.
pub(super) fn of(
    fns: &[LogicFn<'_>],
    known: impl Fn(&str, usize) -> Used,
) -> Vec<(String, UsedParams)> {
    // of each of its parameters in order, what is known to be used
    let mut used: BTreeMap<&str, Vec<Used>> =
        fns.iter().map(|&(path, _, f)| (path, start(f))).collect();
    loop {
        let mut changed = false;
        for &(path, d, f) in fns {
            let before = &used[path];
            if before.iter().all(|u| *u == Used::All) {
                continue;
            }
            let mut walk = Walk {
                d,
                names: f.type_params.iter().map(|q| q.name.as_str()).collect(),
                used: before.clone(),
                seen: BTreeSet::new(),
                callee: |path: &str, i: usize| match used.get(path) {
                    Some(own) => own.get(i).copied().unwrap_or(Used::All),
                    None => known(path, i),
                },
            };
            walk.logic_fn(f);
            let after = walk.used;
            if after != *before {
                used.insert(path, after);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut out = vec![];
    for &(path, _, f) in fns {
        let used: UsedParams = (f.type_params.iter().zip(&used[path]))
            .filter(|(_, used)| **used != Used::All)
            .map(|(q, used)| (q.name.clone(), *used))
            .collect();
        if !used.is_empty() {
            out.push((path.to_string(), used));
        }
    }
    out
}

/// What `f` uses whatever its tree says, by parameter. A language item is a
/// definition of Core's, which has all of its parameters, or a part of a
/// type's layout. A bound's evidence is over its parameter.
fn start(f: &t::FnDecl) -> Vec<Used> {
    let lang = f.attrs.lang.as_deref();
    let layout = lang.is_some_and(|l| l.starts_with("layout."));
    let whole = (lang.is_some() && !layout)
        || f.decidable.is_some()
        || f.decreases.is_some()
        || !f.wheres.is_empty();
    let used = |q: &t::TyParam| {
        if whole || q.logical || q.r#const || !q.bounds.is_empty() {
            Used::All
        } else if layout {
            Used::Layout
        } else {
            Used::Nothing
        }
    };
    f.type_params.iter().map(used).collect()
}

struct Walk<'a, F> {
    d: &'a t::TypedDecl,
    names: Vec<&'a str>,
    used: Vec<Used>,
    /// The types already read, and how much of each was used: many
    /// expressions have the same type, which may hold expressions itself.
    seen: BTreeSet<(u32, Used)>,
    /// What the logic fn at a path uses of its type parameter at a position.
    callee: F,
}

impl<'a, F: Fn(&str, usize) -> Used> Walk<'a, F> {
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
        self.used.fill(Used::All);
    }

    /// Uses the type `ty`: all of it, or its layout alone.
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
            // (`core.check.snapshot.ptr`).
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
            t::Ty::Slice(u) | t::Ty::Snap(u) => self.ty(*u),
            t::Ty::Arrow { param, ret } => self.tys(&[*param, *ret]),
            t::Ty::Adt { args, indices, .. } => {
                args.iter().for_each(|u| self.of_type(*u, how));
                self.terms(indices);
            }
            t::Ty::Assoc { args, indices, .. } => {
                self.tys(args);
                self.terms(indices);
            }
            t::Ty::Proof(p) => self.expr(self.d.term(*p)),
            // found from the call's arguments, which are read
            t::Ty::Infer => {}
            t::Ty::FnPtr { .. } | t::Ty::Closure(_) => self.every(),
        }
    }
}

impl<'a, F: Fn(&str, usize) -> Used> Visit<'a> for Walk<'a, F> {
    fn tree(&self) -> &'a t::TypedDecl {
        self.d
    }

    fn ty(&mut self, ty: t::TyId) {
        self.of_type(ty, Used::All);
    }

    fn call(&mut self, callee: &'a t::Callee) {
        let path = self.d.path_of(callee.item);
        for (i, u) in callee.types.iter().enumerate() {
            let how = (self.callee)(path, i);
            self.of_type(*u, how);
        }
        self.exprs(&callee.logical);
        self.exprs(callee.agree.iter().map(|a| &a.term));
        self.impls(&callee.impls);
        if !callee.outputs.is_empty() {
            self.every();
        }
    }

    fn unread(&mut self) {
        self.every();
    }
}

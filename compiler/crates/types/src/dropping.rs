//! What may become of a value nobody uses (`values.drop.discard`): whether
//! any code may let it go, only code that has what its `drop` borrows, or
//! none.

use crate::items::{Equality, Generic, ImplSig, Sigs, TraitApplication};
use crate::ty::{Kind, List, Std, Store, Ty};
use proverb_resolve::{Def, ItemId, Resolved};

/// How values of a type end, the most permissive first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) enum Ending {
    /// `Discard`: any code may let one go.
    Free,
    /// Its `drop` borrows or gives something, so letting one go is a call
    /// that needs it in scope (`values.drop.call`).
    Called,
    /// Linear: each is used exactly once.
    Linear,
}

/// The most that is followed under one type, which only a type in error
/// passes.
const DEPTH: usize = 64;

/// The bounds in scope where a type is read.
type Bounds<'a> = &'a [TraitApplication];

/// How values of `t` end where `bounds` are in scope. `None`: not known
/// here. A type parameter ends as its bound by `Drop` says, and without one
/// counts as `Discard`, since one marked `?Discard` does not count
/// (`types.class.discard.param`).
pub(crate) fn ending(
    store: &mut impl Store,
    sigs: &Sigs,
    bounds: Bounds<'_>,
    t: Ty,
) -> Option<Ending> {
    walk(store, sigs, bounds, t, DEPTH)
}

fn walk<S: Store>(
    store: &mut S,
    sigs: &Sigs,
    bounds: Bounds<'_>,
    t: Ty,
    depth: usize,
) -> Option<Ending> {
    let depth = depth.checked_sub(1)?;
    if asks(sigs, bounds, t) {
        return Some(Ending::Called);
    }
    match store.kind(t) {
        Kind::Int(_) | Kind::Float(_) | Kind::Bool | Kind::Char | Kind::Str | Kind::Never => {
            Some(Ending::Free)
        }
        Kind::Std(Std::Ptr, _) | Kind::FnPtr(..) => Some(Ending::Free),
        // logical values are copied and dropped freely
        k if k.logical() => Some(Ending::Free),
        Kind::Nat | Kind::LogicInt | Kind::Prop | Kind::Proof | Kind::Arrow(..) => {
            Some(Ending::Free)
        }
        Kind::Tuple(l) => worst(store, sigs, bounds, types(store, l), depth),
        Kind::Array(e, _) | Kind::Slice(e) => walk(store, sigs, bounds, e, depth),
        Kind::Adt(id, l) => {
            let adt = sigs.adts.get(&id)?;
            if adt.not_discard {
                return Some(Ending::Linear);
            }
            let args = types(store, l);
            if let Some(imp) = sigs.drop_impl(id) {
                // it applies to an instance whose parts can be dropped
                let bounded: Vec<Ty> = (imp.bounds.iter())
                    .filter(|b| Some(b.interface) == sigs.drop_trait)
                    .map(|b| store.subst(b.receiver, &args))
                    .collect();
                if worst(store, sigs, bounds, bounded, depth)? == Ending::Linear {
                    return Some(Ending::Linear);
                }
                let free = ["Needs", "NeedsMut", "Gives"].into_iter().all(|name| {
                    imp.associated_value(name).is_none_or(|value| {
                        let value = store.subst(value, &args);
                        partless(store, sigs, bounds, value, depth)
                    })
                });
                return Some(if free { Ending::Free } else { Ending::Called });
            }
            // a `?Discard` parameter counts as what it is given
            // (`types.class.discard.param`)
            let open: Vec<(u32, Ty)> = (0..)
                .zip(args)
                .zip(&adt.generics)
                .filter(|(_, g)| g.maybe_linear)
                .map(|(arg, _)| arg)
                .collect();
            let mut end = worst(
                store,
                sigs,
                bounds,
                open.iter().map(|a| a.1).collect(),
                depth,
            );
            // a `Copy` value is `Discard` (`types.class.copy`), and one of a
            // type declared so is `Copy` whatever the parameters are that
            // none of its parts asks to be (`types.class.copy.param`)
            if adt.copy
                && end != Some(Ending::Free)
                && let Some(asked) = crate::copy_asks(store.view(), sigs, id, adt)
            {
                let open = open.iter().filter(|a| asked.contains(&a.0)).map(|a| a.1);
                end = worst(store, sigs, bounds, open.collect(), depth);
            }
            // no `drop` is supplied for it, so one with a part that needs
            // something to end is taken apart (`values.drop.discard`)
            end.map(|end| match end {
                Ending::Free => Ending::Free,
                Ending::Called | Ending::Linear => Ending::Linear,
            })
        }
        Kind::Param(_) => Some(Ending::Free),
        _ => None,
    }
}

/// The types of the parts that a value of `t` has: the components of a tuple,
/// the elements of an array, the fields of a struct and the payloads of an
/// enum.
pub(crate) fn parts(store: &mut impl Store, sigs: &Sigs, t: Ty) -> Vec<Ty> {
    match store.kind(t) {
        Kind::Tuple(l) => types(store, l),
        Kind::Array(e, _) | Kind::Slice(e) => vec![e],
        Kind::Adt(id, l) => {
            let Some(adt) = sigs.adts.get(&id) else {
                return vec![];
            };
            let args = types(store, l);
            let fields = (adt.fields.iter()).filter(|f| !f.proof).map(|f| f.ty);
            let payloads = adt.variants.iter().flat_map(|v| v.payload.iter().copied());
            (fields.chain(payloads))
                .map(|part| store.subst(part, &args))
                .collect()
        }
        _ => vec![],
    }
}

fn types(store: &impl Store, l: List) -> Vec<Ty> {
    (0..store.len(l)).map(|i| store.at(l, i)).collect()
}

/// Whether only a bound by `Drop` says how a value of `t` ends
/// (`values.drop.param`).
fn asks(sigs: &Sigs, bounds: Bounds<'_>, t: Ty) -> bool {
    (bounds.iter()).any(|b| Some(b.interface) == sigs.drop_trait && b.receiver == t)
}

/// How a value ends that has a part of each of these types.
fn worst<S: Store>(
    store: &mut S,
    sigs: &Sigs,
    bounds: Bounds<'_>,
    parts: Vec<Ty>,
    depth: usize,
) -> Option<Ending> {
    let mut all = Some(Ending::Free);
    for t in parts {
        match walk(store, sigs, bounds, t, depth) {
            Some(Ending::Linear) => return Some(Ending::Linear),
            found => all = all.zip(found).map(|(x, y)| x.max(y)),
        }
    }
    all
}

/// Whether a list of permissions has no parts (`perm.tuple.parts`), so that
/// nothing has to be in scope for it. What a type that is let go freely has
/// no `drop` of its own for is such a list.
fn partless<S: Store>(store: &mut S, sigs: &Sigs, bounds: Bounds<'_>, t: Ty, depth: usize) -> bool {
    let Some(depth) = depth.checked_sub(1) else {
        return false;
    };
    let kind = store.kind(t);
    match kind {
        Kind::Tuple(l) => {
            (types(store, l).into_iter()).all(|t| partless(store, sigs, bounds, t, depth))
        }
        Kind::Adt(_, l) if sigs.merged(kind) => {
            (types(store, l).into_iter()).all(|t| partless(store, sigs, bounds, t, depth))
        }
        Kind::Associated(id, _, l, _) if Some(id) == sigs.drop_trait => {
            // what a parameter needs depends on the type it is given
            (types(store, l).first())
                .is_some_and(|&t| walk(store, sigs, bounds, t, depth) == Some(Ending::Free))
        }
        _ => false,
    }
}

/// Works out the implementations that `#[derive(Drop)]` writes: `Needs`,
/// `NeedsMut` and the bounds follow from the types of the fields
/// (`values.drop.derive`). The implementations of each type have to be
/// known.
pub(crate) fn derive(sigs: &mut Sigs, resolved: &Resolved) {
    let world = &resolved.world;
    let (Some(drop), Some(merged)) = (sigs.drop_trait, world.lang_item("perm.merged")) else {
        return;
    };
    let mut store = std::mem::take(&mut sigs.interner);
    let mut found = vec![];
    for i in sigs.pending_impls() {
        let imp = &sigs.impls.unrecorded()[i];
        let Kind::Adt(id, _) = store.kind(imp.self_ty) else {
            continue;
        };
        if !matches!(imp.interface, Some((Def::Item(tr), _)) if tr == drop) || !waits(sigs, id) {
            continue;
        }
        let mut work = Derive {
            sigs,
            drop,
            merged,
            generics: &imp.generics,
            within: vec![],
        };
        let needs_mut = work.lists(&mut store, "NeedsMut", imp.self_ty);
        let sides = work.sides(&mut store, needs_mut);
        let needs = work.lists(&mut store, "Needs", imp.self_ty);
        // what a side has, the `drop` of a field finds there
        let needs: Vec<Ty> = (work.parts(&mut store, needs).into_iter())
            .filter(|t| !sides.iter().any(|side| side.contains(t)))
            .collect();
        let (needs, needs_mut) = (tuple(&mut store, &needs), work.merge(&mut store, &sides));
        let mut asked = vec![];
        work.asked(&mut store, imp.self_ty, &mut asked);
        let mut bounds = vec![];
        let mut fixed = vec![];
        for receiver in asked {
            bounds.push(TraitApplication {
                interface: drop,
                receiver,
                arguments: vec![],
            });
            if let Some(projection) = work.projected(&mut store, "Gives", receiver) {
                fixed.push(Equality {
                    projection,
                    value: store.unit(),
                    file: imp.file,
                    node: imp.node,
                });
            }
        }
        found.push((i, needs, needs_mut, bounds, fixed));
    }
    sigs.interner = store;
    for (i, needs, needs_mut, bounds, fixed) in found {
        let imp = &mut sigs.impls[i];
        let written = (imp.bounds.len(), imp.equalities.len());
        for (name, t) in [("Needs", needs), ("NeedsMut", needs_mut)] {
            imp.inherited.push((name.to_string(), t));
        }
        imp.bounds.extend(bounds.iter().cloned());
        imp.equalities.extend(fixed.iter().cloned());
        // a member has those of its implementation first in its own
        for m in imp.methods.clone() {
            if let Some(f) = sigs.fns.original_mut(m.0 as usize) {
                f.bounds
                    .splice(written.0..written.0, bounds.iter().cloned());
                let at = written.1.min(f.equalities.len());
                f.equalities.splice(at..at, fixed.iter().cloned());
            }
        }
    }
}

/// Whether the type derives `Drop` and what that implementation needs is not
/// worked out yet.
fn waits(sigs: &Sigs, id: ItemId) -> bool {
    sigs.adts.get(&id).is_some_and(|adt| adt.derives_drop)
        && (sigs.drop_impl(id)).is_some_and(|imp| imp.associated_value("NeedsMut").is_none())
}

/// What the implementations of `Drop` of a type's parts say, for one derive.
struct Derive<'a> {
    sigs: &'a Sigs,
    drop: ItemId,
    merged: ItemId,
    generics: &'a [Generic],
    /// The types that derive `Drop` whose fields are being read. What one of
    /// them needs is in the lists already.
    within: Vec<ItemId>,
}

impl Derive<'_> {
    /// Whether the type parameter is marked `?Discard`: only then it matters
    /// how a value of it ends.
    fn open(&self, p: u32) -> bool {
        (self.generics.get(p as usize)).is_some_and(|g| g.maybe_linear)
    }

    /// `<t as Drop>::name`, not worked out.
    fn projected(&self, store: &mut impl Store, name: &str, t: Ty) -> Option<Ty> {
        let tr = self.sigs.traits.get(&self.drop)?;
        let token = tr.associated.iter().find(|a| a.name == name)?.token;
        let args = store.mk_list(&[t]);
        let none = store.mk_list(&[]);
        Some(store.mk(Kind::Associated(self.drop, token, args, none)))
    }

    /// `<t as Drop>::name` for each value of a type `t` that ends when one of
    /// type `t` does, as one list of permissions: `Needs` as a tuple and
    /// `NeedsMut` as a `Merged`.
    fn lists(&mut self, store: &mut impl Store, name: &str, t: Ty) -> Ty {
        let parts = match store.kind(t) {
            Kind::Param(p) if self.open(p) => {
                return self.projected(store, name, t).unwrap_or(t);
            }
            Kind::Tuple(_) | Kind::Array(..) => parts(store, self.sigs, t),
            Kind::Adt(id, l) => {
                let Some(imp) = self.sigs.drop_impl(id) else {
                    return store.unit();
                };
                if !waits(self.sigs, id) {
                    let args = types(store, l);
                    return match imp.associated_value(name) {
                        Some(value) => store.subst(value, &args),
                        None => store.unit(),
                    };
                }
                if self.within.contains(&id) {
                    return store.unit();
                }
                self.within.push(id);
                let parts = parts(store, self.sigs, t);
                let all = self.each(store, name, parts);
                self.within.pop();
                return all;
            }
            _ => return store.unit(),
        };
        self.each(store, name, parts)
    }

    fn each(&mut self, store: &mut impl Store, name: &str, of: Vec<Ty>) -> Ty {
        let mut lists = vec![];
        for t in of {
            let t = self.lists(store, name, t);
            match name {
                "NeedsMut" => lists.extend(self.sides(store, t)),
                _ => lists.push(self.sides(store, t).concat()),
            }
        }
        if name == "NeedsMut" {
            return self.merge(store, &lists);
        }
        tuple(store, &once(lists.concat()))
    }

    /// The sides of a list that is borrowed `&mut`, each as its parts
    /// (`perm.merged`), and each once.
    fn sides(&mut self, store: &mut impl Store, t: Ty) -> Vec<Vec<Ty>> {
        let t = self.known(store, t);
        let mut out = vec![];
        match store.kind(t) {
            Kind::Adt(id, l) if id == self.merged => {
                for side in types(store, l) {
                    out.extend(self.sides(store, side));
                }
            }
            _ => out.push(self.parts(store, t)),
        }
        out.retain(|side| !side.is_empty());
        once(out)
    }

    /// The parts of a list of permissions (`perm.tuple.parts`), each once.
    fn parts(&mut self, store: &mut impl Store, t: Ty) -> Vec<Ty> {
        let t = self.known(store, t);
        match store.kind(t) {
            Kind::Tuple(l) => {
                let parts = types(store, l).into_iter();
                once(parts.flat_map(|t| self.parts(store, t)).collect())
            }
            _ => vec![t],
        }
    }

    /// `t`, or what it stands for where it is an associated type that an
    /// implementation fixes.
    fn known(&mut self, store: &mut impl Store, t: Ty) -> Ty {
        let Kind::Associated(id, token, l, _) = store.kind(t) else {
            return t;
        };
        let args = types(store, l);
        let [receiver] = args[..] else {
            return t;
        };
        let Some(tr) = self.sigs.traits.get(&id) else {
            return t;
        };
        let Some(a) = tr.associated.iter().find(|a| a.token == token) else {
            return t;
        };
        if id == self.drop {
            return match store.kind(receiver) {
                Kind::Param(_) | Kind::Associated(..) => t,
                _ => self.lists(store, &a.name, receiver),
            };
        }
        let Some((imp, args)) = implementation(store, self.sigs, id, receiver) else {
            return t;
        };
        match imp.associated_value(&a.name) {
            Some(value) => {
                let value = store.subst(value, &args);
                self.known(store, value)
            }
            None => t,
        }
    }

    /// The type of a list with these sides.
    fn merge(&self, store: &mut impl Store, sides: &[Vec<Ty>]) -> Ty {
        let sides: Vec<Ty> = sides.iter().map(|side| tuple(store, side)).collect();
        let mut sides = sides.into_iter().rev();
        let last = sides.next().unwrap_or_else(|| store.unit());
        sides.fold(last, |rest, side| {
            let l = store.mk_list(&[side, rest]);
            store.mk(Kind::Adt(self.merged, l))
        })
    }

    /// The parameters that have to be droppable for a value of type `t` to
    /// be.
    fn asked(&mut self, store: &mut impl Store, t: Ty, out: &mut Vec<Ty>) {
        let of = match store.kind(t) {
            Kind::Param(p) => {
                if self.open(p) && !out.contains(&t) {
                    out.push(t);
                }
                return;
            }
            Kind::Tuple(_) | Kind::Array(..) => parts(store, self.sigs, t),
            Kind::Adt(id, l) => {
                let Some(imp) = self.sigs.drop_impl(id) else {
                    return;
                };
                let args = types(store, l);
                let derived = waits(self.sigs, id);
                if derived && self.within.contains(&id) {
                    return;
                }
                self.within.push(id);
                let of: Vec<Ty> = match derived {
                    true => parts(store, self.sigs, t),
                    false => (imp.bounds.iter())
                        .filter(|b| b.interface == self.drop)
                        .map(|b| store.subst(b.receiver, &args))
                        .collect(),
                };
                of.into_iter().for_each(|t| self.asked(store, t, out));
                self.within.pop();
                return;
            }
            _ => return,
        };
        of.into_iter().for_each(|t| self.asked(store, t, out));
    }
}

/// Each of these once, in order.
fn once<T: PartialEq>(all: Vec<T>) -> Vec<T> {
    let mut out = vec![];
    for x in all {
        if !out.contains(&x) {
            out.push(x);
        }
    }
    out
}

/// The type of a list with these parts.
fn tuple(store: &mut impl Store, parts: &[Ty]) -> Ty {
    if let [one] = parts {
        return *one;
    }
    let l = store.mk_list(parts);
    store.mk(Kind::Tuple(l))
}

/// The implementation of the trait `id`, which has no parameters, for the
/// struct or enum `t`, and what its parameters are there.
fn implementation<'s>(
    store: &impl Store,
    sigs: &'s Sigs,
    id: ItemId,
    t: Ty,
) -> Option<(&'s ImplSig, Vec<Ty>)> {
    let Kind::Adt(head, l) = store.kind(t) else {
        return None;
    };
    let given = types(store, l);
    (sigs.impls_of.get(&head)?.iter()).find_map(|i| {
        let imp = &sigs.impls[i.0 as usize];
        if !matches!(imp.interface, Some((Def::Item(tr), _)) if tr == id) {
            return None;
        }
        let Kind::Adt(_, own) = store.kind(imp.self_ty) else {
            return None;
        };
        // each parameter is where the type is given it
        let mut args = vec![None; imp.generics.len()];
        for (own, given) in types(store, own).into_iter().zip(&given) {
            match store.kind(own) {
                Kind::Param(p) if args.get(p as usize)?.is_none() => {
                    args[p as usize] = Some(*given);
                }
                _ => return None,
            }
        }
        Some((imp, args.into_iter().collect::<Option<_>>()?))
    })
}

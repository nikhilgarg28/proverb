//! The evidence elaboration writes for each requirement the type checker
//! met (`elab.evidence`, RFC 0089): which implementation, at which type
//! arguments, or which bound in scope through which supertraits. Core
//! checks it by substitution and equality and selects nothing
//! (`core.check.evidence`).

use super::{MODEL, R, TraitBound, Types, unsupported};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::List;
use proverb_store::terms::Store;
use proverb_typed as t;

impl Types<'_> {
    /// The evidence for a requirement on `recv` the type checker met as
    /// `r`: an implementation by its path, at its type arguments and its
    /// indices, with the evidence of its own bounds; or a bound in scope.
    /// The checker names an implementation's opaque indices; the others are
    /// those of `recv` ([`super::IndexSlot`]).
    /// The compiler's implementation of `Scope` for a tuple has a name of
    /// its own in Core (`gen.scope.tuple`).
    pub(super) fn evidence(
        &self,
        st: &mut Store,
        node: t::NodeId,
        r: &t::ImplRef,
        recv: Option<&c::Ty>,
    ) -> R<c::Ev> {
        match r {
            t::ImplRef::Impl {
                path,
                args,
                indices,
                impls,
            } => {
                let name = self.d.path_of(*path).to_string();
                let types = self.tys(st, node, args)?;
                let indices = self.index_ids(st, node, indices)?;
                let Some(indices) = self.impl_indices(st, &name, indices, recv) else {
                    return unsupported(
                        node,
                        "an implementation whose logical parameters its type does not fix",
                    );
                };
                let reqs = self.evidence_for_bounds(st, node, &name, impls, &types)?;
                Ok(c::Ev::Impl {
                    name: name.into(),
                    types: types.into(),
                    indices: indices.into(),
                    reqs: reqs.into(),
                })
            }
            t::ImplRef::Bound(by, ty) => {
                let recv = self.ty(st, node, *ty)?;
                let Some((k, via)) = self.bound_path(st, node, *ty, by)? else {
                    return unsupported(node, "a requirement met by a bound not in scope here");
                };
                Ok(c::Ev::Bound {
                    recv,
                    k,
                    via: via.into(),
                })
            }
            t::ImplRef::Builtin { elems, impls, .. } => {
                let types = self.tys(st, node, elems)?;
                Ok(c::Ev::Impl {
                    name: c::kernel::tuple_scope_impl_name(elems.len()).into(),
                    reqs: (impls.iter().zip(&types))
                        .map(|(r, ty)| self.evidence(st, node, r, Some(ty)))
                        .collect::<R<Vec<_>>>()?
                        .into(),
                    types: types.into(),
                    indices: List::new(),
                })
            }
        }
    }

    /// What the logical parameters of the implementation at `path` are where
    /// it is for `recv`: the opaque ones as the type checker names them, in
    /// `opaque`, the others read from `recv` ([`super::IndexSlot`]).
    pub(super) fn impl_indices(
        &self,
        st: &mut Store,
        path: &str,
        opaque: Vec<c::Tm>,
        recv: Option<&c::Ty>,
    ) -> Option<Vec<c::Tm>> {
        let Some(slots) = self.env.index_slots.get(path) else {
            return Some(opaque);
        };
        let mut opaque = opaque.into_iter();
        let width = self.env.pointer_width;
        let read = slots.iter().map(|slot| match slot {
            Some(slot) => slot.read(st, width, recv?),
            None => opaque.next(),
        });
        read.collect()
    }

    /// The evidence for each bound Core sees of the type parameters of the
    /// function or implementation at `path`, from what the type checker met
    /// each of its bounds with, in order: a `Model` bound is the type's
    /// structure, and Core sees none. `types` are its type arguments.
    pub(super) fn evidence_for_bounds(
        &self,
        st: &mut Store,
        node: t::NodeId,
        path: &str,
        impls: &[t::ImplRef],
        types: &[c::Ty],
    ) -> R<Vec<c::Ev>> {
        let bounds = self.env.bound_traits.get(path);
        let mut met = impls.iter();
        let mut out = vec![];
        for (i, q) in bounds.into_iter().flatten().enumerate() {
            for tr in q {
                let Some(r) = met.next() else {
                    return unsupported(node, "a call that meets fewer bounds than its callee has");
                };
                if tr != MODEL {
                    out.push(self.evidence(st, node, r, types.get(i))?);
                }
            }
        }
        Ok(out)
    }

    /// The evidence of a call: for a trait member, the receiver's first,
    /// then that of each bound of the member's own type parameters, after
    /// the trait's (`Target.evidence`); for a function, each of its bounds'.
    /// `types` are the call's type arguments, the trait's first.
    pub(super) fn call_evidence(
        &self,
        st: &mut Store,
        node: t::NodeId,
        callee: &t::Callee,
        trait_arity: Option<usize>,
        types: &[c::Ty],
    ) -> R<Vec<c::Ev>> {
        let path = self.d.path_of(callee.item);
        let Some(arity) = trait_arity else {
            return self.evidence_for_bounds(st, node, path, &callee.impls, types);
        };
        let Some(bounds) = self.env.bound_traits.get(path) else {
            return unsupported(node, "a trait member call without its receiver's bound");
        };
        let mut met = callee.impls.iter();
        let mut out = vec![];
        for (i, q) in bounds.iter().enumerate() {
            for tr in q {
                let Some(r) = met.next() else {
                    return unsupported(node, "a call that meets fewer bounds than its callee has");
                };
                // the receiver's `Self: I` first; the trait's other
                // parameters have no bounds Core sees; then the member's own
                if (i == 0 || i >= arity) && tr != MODEL {
                    out.push(self.evidence(st, node, r, types.get(i))?);
                }
            }
        }
        Ok(out)
    }

    /// The evidence of a trait member call that goes straight to `f`, the
    /// function the implementation the receiver selects gives for the
    /// member: that of the bounds `f` itself has, the implementation's
    /// first. What only the default asks (of `Self`, or of a `$where`
    /// parameter) `f` does not. `types` are the call's type arguments.
    pub(super) fn override_evidence(
        &self,
        st: &mut Store,
        node: t::NodeId,
        callee: &t::Callee,
        arity: usize,
        f: &str,
        types: &[c::Ty],
    ) -> R<Vec<c::Ev>> {
        let member = self.env.bound_traits.get(self.d.path_of(callee.item));
        let own = self.env.bound_traits.get(f);
        let mut met = callee.impls.iter();
        let Some(t::ImplRef::Impl {
            path, args, impls, ..
        }) = callee.impls.first()
        else {
            return unsupported(node, "a call of a function no implementation gives");
        };
        let at = self.tys(st, node, args)?;
        let mut out = self.evidence_for_bounds(st, node, self.d.path_of(*path), impls, &at)?;
        for (i, q) in member.into_iter().flatten().enumerate() {
            let asked = i
                .checked_sub(arity)
                .and_then(|j| own?.get(args.len() + j))
                .is_some_and(|bs| !bs.is_empty());
            for tr in q {
                let Some(r) = met.next() else {
                    return unsupported(node, "a call that meets fewer bounds than its callee has");
                };
                if asked && tr != MODEL {
                    out.push(self.evidence(st, node, r, types.get(i))?);
                }
            }
        }
        Ok(out)
    }

    /// Which bound in scope meets `by` at `ty`, as Core numbers it: the
    /// position among the bounds Core sees of the type parameter `ty` (or
    /// of the associated type `ty` of one, among those its trait declares
    /// on it), and the supertraits from that bound's trait to `by`'s, each
    /// by its position among its trait's supertraits; the shortest path,
    /// the first bound with one. A trait can be reached at several argument
    /// lists: a path to `by`'s own is taken before one to others, which an
    /// argument the type checker worked out further can differ from.
    fn bound_path(
        &self,
        st: &mut Store,
        node: t::NodeId,
        ty: t::TyId,
        by: &t::TraitRef,
    ) -> R<Option<(usize, Vec<usize>)>> {
        let traits = &self.env.trait_bounds;
        // the types a trait's declaration names, where `me` meets it
        let sigma = |tr: &str, me: &c::Ty, args: &[c::Ty]| {
            let params = traits.get(tr).map_or(&[][..], |b| &b.params);
            let mut sigma = vec![(c::Name::new("Self"), me.clone())];
            sigma.extend(params.iter().map(c::Name::from).zip(args.iter().cloned()));
            sigma
        };
        let recv = self.ty(st, node, ty)?;
        // the bounds the receiver has, as Core lists them
        let declared: Vec<TraitBound> = match (self.d.ty(ty), &recv) {
            (t::Ty::Param(a), _) => {
                let Some(q) = self.scope_params().iter().find(|q| q.name == *a) else {
                    return Ok(None);
                };
                let mut bounds = vec![];
                for b in &q.bounds {
                    let tr = self.d.path_of(b.r#trait);
                    if tr != MODEL {
                        bounds.push(TraitBound {
                            r#trait: tr.to_string(),
                            args: self.tys(st, node, &b.args)?,
                        });
                    }
                }
                bounds
            }
            (t::Ty::Assoc { r#trait, name, .. }, c::Ty::Assoc { args, .. })
                if matches!(args.first(), Some(c::Ty::Param { .. })) =>
            {
                let tr = self.d.path_of(*r#trait);
                let Some(bounds) = traits.get(tr) else {
                    return Ok(None);
                };
                let sigma = sigma(tr, &args[0], &args[1..]);
                (bounds.assocs.iter())
                    .filter(|(n, _)| n == name)
                    .map(|(_, b)| b.at(&sigma))
                    .collect()
            }
            _ => return Ok(None),
        };
        let want = TraitBound {
            r#trait: self.d.path_of(by.r#trait).to_string(),
            args: self.tys(st, node, &by.args)?,
        };
        let mut todo: std::collections::VecDeque<_> = declared
            .into_iter()
            .enumerate()
            .map(|(k, b)| (k, b, vec![]))
            .collect();
        let mut seen: Vec<(usize, TraitBound)> = vec![];
        let mut at_others = None;
        while let Some((k, b, via)) = todo.pop_front() {
            if b == want {
                return Ok(Some((k, via)));
            }
            if b.r#trait == want.r#trait && at_others.is_none() {
                at_others = Some((k, via.clone()));
            }
            // a path longer than there are traits repeats one, at arguments
            // that may grow without end
            if via.len() > traits.len() || seen.iter().any(|(j, s)| (*j, s) == (k, &b)) {
                continue;
            }
            if let Some(bounds) = traits.get(&b.r#trait) {
                let sigma = sigma(&b.r#trait, &recv, &b.args);
                for (j, s) in bounds.supers.iter().enumerate() {
                    let mut next = via.clone();
                    next.push(j);
                    todo.push_back((k, s.at(&sigma), next));
                }
            }
            seen.push((k, b));
        }
        Ok(at_others)
    }
}

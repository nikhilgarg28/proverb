//! The evidence elaboration writes for each requirement the type checker
//! met (`elab.evidence`, RFC 0089): which implementation, at which type
//! arguments, or which bound in scope through which supertraits. Core
//! checks it by substitution and equality and selects nothing
//! (`core.check.evidence`).

use super::{MODEL, R, Types, unsupported};
use proverb_core::chapter13 as c;
use proverb_store::terms::Store;
use proverb_typed as t;

impl super::ImplIndex {
    /// The index where an implementation is at the types `at`, the
    /// receiver's first, and the trait's indices `given`.
    fn read(&self, at: &[c::Ty], given: &[c::Tm]) -> Option<c::Tm> {
        let placed = self.place.as_ref().and_then(|place| {
            let mut ty = at.get(place.of)?;
            for &k in &place.way {
                ty = match ty {
                    c::Ty::Named { args: parts, .. } | c::Ty::Tuple { elems: parts, .. } => {
                        parts.get(k)?
                    }
                    _ => return None,
                };
            }
            match ty {
                c::Ty::Named { indices, .. } => indices.get(place.at).copied(),
                _ => None,
            }
        });
        placed.or_else(|| given.get(self.of_trait?).copied())
    }
}

/// The type argument at `i`, alone: a bound's trait arguments are not
/// known where only the types of a call are.
fn at_param(types: &[c::Ty], i: usize) -> &[c::Ty] {
    types.get(i).map_or(&[], std::slice::from_ref)
}

impl Types<'_> {
    /// The evidence for a requirement the type checker met as `r`: an
    /// implementation by its path, at its type arguments and its indices,
    /// with the evidence of its own bounds; or a bound in scope. The
    /// checker names an implementation's opaque indices. The others are
    /// read ([`super::ImplIndex`]) in the types the requirement is at,
    /// `at`, the receiver's first and then as many of the trait's arguments
    /// as are known here, or are the trait's own indices, `given`.
    /// `Typed` holds of a type that is no parameter by its structure.
    /// The compiler's implementation of `Scope` for a tuple has a name of
    /// its own in Core (`gen.scope.tuple`).
    pub(super) fn evidence(
        &self,
        st: &mut Store,
        node: t::NodeId,
        r: &t::ImplRef,
        at: &[c::Ty],
        given: &[c::Tm],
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
                let mut indices = self.index_ids(st, node, indices)?;
                if let Some(declared) = self.env.impl_indices.get(&name)
                    && declared.len() != indices.len()
                {
                    let mut opaque = indices.into_iter();
                    let read = declared.iter().map(|x| match x.opaque {
                        true => opaque.next(),
                        false => x.read(at, given),
                    });
                    let Some(all) = read.collect::<Option<_>>() else {
                        return unsupported(
                            node,
                            "an implementation whose logical parameters its type does not fix",
                        );
                    };
                    indices = all;
                }
                let reqs = self.evidence_for_bounds(st, node, &name, impls, &types)?;
                Ok(c::Ev::Impl {
                    name,
                    types,
                    indices,
                    reqs,
                })
            }
            t::ImplRef::Bound(by, ty) => {
                let recv = self.ty(st, node, *ty)?;
                if self.path(by.r#trait) == c::typeid::TYPED
                    && !matches!(recv, c::Ty::Param { .. } | c::Ty::Assoc { .. })
                {
                    return Ok(c::typeid::structure(&recv));
                }
                let Some((k, via)) = self.bound_path(st, node, *ty, by)? else {
                    return unsupported(node, "a requirement met by a bound not in scope here");
                };
                Ok(c::Ev::Bound { recv, k, via })
            }
            t::ImplRef::Builtin { elems, impls, .. } => {
                let types = self.tys(st, node, elems)?;
                Ok(c::Ev::Impl {
                    name: c::kernel::tuple_scope_impl_name(elems.len()),
                    reqs: (impls.iter().zip(&types))
                        .map(|(r, ty)| self.evidence(st, node, r, std::slice::from_ref(ty), &[]))
                        .collect::<R<Vec<_>>>()?,
                    types,
                    indices: vec![],
                })
            }
        }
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
                    out.push(self.evidence(st, node, r, at_param(types, i), &[])?);
                }
            }
        }
        Ok(out)
    }

    /// What meets the bounds of the instance `id` of a struct or an enum, at
    /// its Core arguments `args` (`core.check.instance`, `elab.evidence`).
    pub(super) fn instance_evidence(
        &self,
        st: &mut Store,
        node: t::NodeId,
        id: t::TyId,
        args: &[c::Ty],
    ) -> R<c::Evidence> {
        let t::Ty::Adt { path, .. } = self.d.ty(id) else {
            return Ok(c::Evidence::default());
        };
        let Some((_, impls)) = self.d.type_impls.iter().find(|(t, _)| *t == id) else {
            return Ok(c::Evidence::default());
        };
        let path = self.d.path_of(*path);
        Ok(c::Evidence(
            self.evidence_for_bounds(st, node, path, impls, args)?,
        ))
    }

    /// The evidence of a call: for a trait member, the receiver's first,
    /// then that of each bound of the member's own type parameters, after
    /// the trait's (`Target.evidence`); for a function, each of its bounds'.
    /// `types` are the call's type arguments, the trait's first, and
    /// `given` the trait's indices.
    pub(super) fn call_evidence(
        &self,
        st: &mut Store,
        node: t::NodeId,
        callee: &t::Callee,
        trait_arity: Option<usize>,
        types: &[c::Ty],
        given: &[c::Tm],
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
                if tr == MODEL {
                    continue;
                }
                if i == 0 {
                    out.push(self.evidence(st, node, r, &types[..arity], given)?);
                } else if i >= arity {
                    out.push(self.evidence(st, node, r, at_param(types, i), &[])?);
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
                    out.push(self.evidence(st, node, r, at_param(types, i), &[])?);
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
    /// the first bound with one.
    fn bound_path(
        &self,
        st: &mut Store,
        node: t::NodeId,
        ty: t::TyId,
        by: &t::TraitRef,
    ) -> R<Option<(usize, Vec<usize>)>> {
        let want = self.d.path_of(by.r#trait);
        // the traits of the bounds the receiver has, as Core lists them
        let declared: Vec<(String, Option<&[t::TyId]>)> = match self.d.ty(ty) {
            t::Ty::Param(a) => {
                let Some(q) = self.scope_params().iter().find(|q| q.name == *a) else {
                    return Ok(None);
                };
                q.bounds
                    .iter()
                    .filter(|b| self.d.path_of(b.r#trait) != MODEL)
                    .map(|b| (self.d.path_of(b.r#trait).to_string(), Some(&b.args[..])))
                    .collect()
            }
            t::Ty::Assoc {
                r#trait,
                name,
                args,
                ..
            } if matches!(args.first().map(|a| self.d.ty(*a)), Some(t::Ty::Param(_))) => self
                .env
                .assoc_bounds
                .get(self.d.path_of(*r#trait))
                .into_iter()
                .flatten()
                .filter(|(n, _)| n == name)
                .map(|(_, tr)| (tr.clone(), None))
                .collect(),
            _ => return Ok(None),
        };
        // a declared bound of the trait at the same arguments first
        let wanted = self.tys(st, node, &by.args)?;
        for (k, (tr, args)) in declared.iter().enumerate() {
            if tr == want
                && let Some(args) = args
                && self.tys(st, node, args)? == wanted
            {
                return Ok(Some((k, vec![])));
            }
        }
        // else the shortest path through supertraits
        let mut todo: std::collections::VecDeque<(usize, String, Vec<usize>)> = declared
            .iter()
            .enumerate()
            .map(|(k, (tr, _))| (k, tr.clone(), vec![]))
            .collect();
        let mut seen: Vec<(usize, String)> = vec![];
        while let Some((k, tr, via)) = todo.pop_front() {
            if tr == want {
                return Ok(Some((k, via)));
            }
            if seen.contains(&(k, tr.clone())) {
                continue;
            }
            seen.push((k, tr.clone()));
            for (j, s) in self
                .env
                .supertraits
                .get(&tr)
                .into_iter()
                .flatten()
                .enumerate()
            {
                let mut next = via.clone();
                next.push(j);
                todo.push_back((k, s.clone(), next));
            }
        }
        Ok(None)
    }
}

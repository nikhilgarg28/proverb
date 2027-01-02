//! Every term and shape id a part of a program holds, each replaced as an
//! [`Ids`] says: for moving what was made in one store into another
//! ([`Moved`]), where each id names something else.

use super::fill::Map;
use super::{
    Bound, BoundDecl, EnumDecl, Ev, FnResult, FnSig, Impl, LogicalTy, NeedsParam, Program, Shape,
    StaticDecl, Stmt, StructDecl, Tm, TraitDecl, Ty, TyParam,
};
use crate::proof_kernel::Inductive;
use crate::shared::SharedTerm;
use proverb_store::terms::{Copying, Store};
use std::sync::Arc;

/// What [`Program::ids`] and the others do to each term and shape id.
pub trait Ids {
    fn tm(&mut self, t: Tm) -> Tm;
    fn shape(&mut self, s: Shape) -> Shape;
}

/// The ids of what was made in `from`, made in `into` (a store sharing the
/// layers under `from`): [`Store::copy`] on each.
pub struct Moved<'a> {
    pub from: &'a Store,
    pub into: &'a mut Store,
    pub copying: Copying,
}

impl<'a> Moved<'a> {
    pub fn new(from: &'a Store, into: &'a mut Store) -> Moved<'a> {
        let copying = Copying::new(from, into);
        Moved {
            from,
            into,
            copying,
        }
    }
}

impl Ids for Moved<'_> {
    fn tm(&mut self, t: Tm) -> Tm {
        super::terms::TmId(self.into.copy(self.from, t.0, &mut self.copying))
    }
    fn shape(&mut self, s: Shape) -> Shape {
        super::terms::ShapeId(self.into.copy(self.from, s.0, &mut self.copying))
    }
}

/// A body's map that replaces every id, types' included.
struct Every<'a>(&'a mut dyn Ids);

impl Map for Every<'_> {
    fn tm(&mut self, t: Tm) -> Tm {
        self.0.tm(t)
    }
    fn lty(&mut self, a: &LogicalTy) -> LogicalTy {
        let mut a = a.clone();
        a.ids(self.0);
        a
    }
    fn ty(&mut self, t: &mut Ty) {
        t.ids(self.0)
    }
    fn ev(&mut self, e: &mut Ev) {
        e.ids(self.0)
    }
}

fn terms(ts: &mut [Tm], m: &mut dyn Ids) {
    ts.iter_mut().for_each(|t| *t = m.tm(*t));
}

fn types(ts: &mut [Ty], m: &mut dyn Ids) {
    ts.iter_mut().for_each(|t| t.ids(m));
}

fn named<'a, N: 'a, T: 'a>(
    xs: impl IntoIterator<Item = &'a mut (N, T)>,
    m: &mut dyn Ids,
    f: fn(&mut T, &mut dyn Ids),
) {
    xs.into_iter().for_each(|(_, x)| f(x, m));
}

impl LogicalTy {
    pub fn ids(&mut self, m: &mut dyn Ids) {
        match self {
            LogicalTy::Ty { r#type } => *r#type = m.tm(*r#type),
            LogicalTy::Snap { s } => *s = m.shape(*s),
            LogicalTy::None => {}
            LogicalTy::Defined { r#type, value } => {
                let mut a = (**r#type).clone();
                a.ids(m);
                *r#type = Arc::new(a);
                *value = m.tm(*value);
            }
        }
    }
}

impl Ty {
    pub fn ids(&mut self, m: &mut dyn Ids) {
        match self {
            Ty::Int { .. }
            | Ty::Bool
            | Ty::Char
            | Ty::Float { .. }
            | Ty::Str
            | Ty::Never
            | Ty::Param { .. }
            | Ty::Const { .. } => {}
            Ty::Ptr { target: t }
            | Ty::Static { target: t }
            | Ty::Array { elem: t, .. }
            | Ty::Slice { elem: t } => t.ids(m),
            Ty::Tuple { elems, .. } => types(elems, m),
            Ty::Named {
                name: _,
                args,
                indices,
                evidence: es,
            }
            | Ty::Assoc {
                r#trait: _,
                name: _,
                args,
                indices,
                evidence: es,
            } => {
                types(args, m);
                terms(indices, m);
                evidence(&mut es.0, m);
            }
            Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => {
                types(params, m);
                ret.ids(m);
            }
            Ty::Logical { ty, form } => {
                ty.ids(m);
                form.each_mut(&mut |t| t.ids(m));
            }
            Ty::Any {
                binders,
                logicals,
                body,
            } => {
                for (bounds, _) in binders {
                    for b in bounds {
                        types(&mut b.1, m);
                        named(&mut b.2, m, Ty::ids);
                    }
                }
                logicals.iter_mut().for_each(|a| a.ids(m));
                body.ids(m);
            }
        }
    }
}

impl Ev {
    pub fn ids(&mut self, m: &mut dyn Ids) {
        match self {
            Ev::Impl {
                name: _,
                types: ts,
                indices,
                reqs,
            } => {
                types(ts, m);
                terms(indices, m);
                evidence(reqs, m);
            }
            Ev::Bound { recv, k: _, via: _ } => recv.ids(m),
        }
    }
}

fn evidence(es: &mut [Ev], m: &mut dyn Ids) {
    es.iter_mut().for_each(|e| e.ids(m));
}

impl Bound {
    pub fn ids(&mut self, m: &mut dyn Ids) {
        types(&mut self.args, m);
        terms(&mut self.indices, m);
        named(&mut self.bindings, m, Ty::ids);
    }
}

impl TyParam {
    pub fn ids(&mut self, m: &mut dyn Ids) {
        self.bounds.iter_mut().for_each(|b| b.ids(m));
    }
}

fn ty_params(ps: &mut [TyParam], m: &mut dyn Ids) {
    ps.iter_mut().for_each(|p| p.ids(m));
}

fn logical(xs: &mut [(String, LogicalTy)], m: &mut dyn Ids) {
    named(xs, m, LogicalTy::ids);
}

impl NeedsParam {
    pub fn ids(&mut self, m: &mut dyn Ids) {
        self.ty.ids(m);
    }
}

impl FnSig {
    pub fn ids(&mut self, m: &mut dyn Ids) {
        ty_params(&mut self.type_params, m);
        logical(&mut self.generic, m);
        named(&mut self.params, m, |(_, t), m| t.ids(m));
        self.needs.iter_mut().for_each(|n| n.ids(m));
        match &mut self.ret {
            FnResult::Owned { ty } => ty.ids(m),
            FnResult::Places { components } => components.iter_mut().for_each(|(_, t)| t.ids(m)),
        }
        logical(&mut self.gives, m);
    }
}

impl Stmt {
    /// Every id of the body, types' included.
    pub fn ids(&mut self, m: &mut dyn Ids) {
        self.map(&mut Every(m));
    }
}

// These name every field, so that a new one that holds an id is not left out.
impl StructDecl {
    pub fn ids(&mut self, m: &mut dyn Ids) {
        let StructDecl {
            root: _,
            fixed_layout: _,
            coerce_field: _,
            closed: _,
            c_abi: _,
            name: _,
            merged: _,
            derived_drop: _,
            type_params,
            indices,
            fields,
            proofs: _,
            conditions,
            proof_indices: _,
            plain: _,
            linear: _,
            copy: _,
            literal: _,
            drop: _,
            model,
            own,
            phantom: _,
            sealed: _,
            align: _,
            foreign: _,
            order: _,
            cell,
        } = self;
        ty_params(type_params, m);
        logical(indices, m);
        named(fields, m, Ty::ids);
        conditions.iter_mut().for_each(|k| k.proof = m.tm(k.proof));
        if let Some(t) = cell {
            t.ids(m);
        }
        if let Some(t) = model {
            *t = m.tm(*t);
        }
        if let Some(o) = own {
            o.ty = m.tm(o.ty);
        }
    }
}

impl super::snaps::SnapDecl {
    pub fn ids(&mut self, m: &mut dyn Ids) {
        logical(&mut self.params, m);
        for (_, s) in &mut self.variants {
            *s = m.shape(*s);
        }
    }
}

impl EnumDecl {
    pub fn ids(&mut self, m: &mut dyn Ids) {
        let EnumDecl {
            closed: _,
            linear: _,
            name: _,
            derived_drop: _,
            type_params,
            variants,
            plain: _,
            copy: _,
            literal: _,
            drop: _,
            model,
            storage,
            union: _,
            // an integer type, which has no ids
            tag: _,
            tag_values: _,
            fixed_layout: _,
            phantom: _,
        } = self;
        ty_params(type_params, m);
        if let Some(t) = storage {
            *t = m.tm(*t);
        }
        named(variants, m, |ts, m| types(ts, m));
        if let Some(t) = model {
            *t = m.tm(*t);
        }
    }
}

impl TraitDecl {
    pub fn ids(&mut self, m: &mut dyn Ids) {
        let TraitDecl {
            param_decls,
            marked_params: _,
            marked_assocs: _,
            name: _,
            interface,
            params: _,
            indices,
            assocs: _,
            maybe_linear_assocs: _,
            maybe_local: _,
            maybe_local_assocs: _,
            maybe_linear_params: _,
            maybe_local_params: _,
            copy_assocs: _,
            lent_assocs: _,
            assoc_bounds,
            supers,
            super_dicts,
            members,
            defaults: _,
            assoc_params,
        } = self;
        ty_params(param_decls, m);
        *interface = m.tm(*interface);
        logical(indices, m);
        named(assoc_bounds, m, Bound::ids);
        supers.iter_mut().for_each(|b| b.ids(m));
        super_dicts.iter_mut().for_each(|b| b.ids(m));
        named(members, m, FnSig::ids);
        named(assoc_params, m, |ps, m| named(ps, m, Ty::ids));
    }
}

impl Impl {
    pub fn ids(&mut self, m: &mut dyn Ids) {
        let Impl {
            closed: _,
            name: _,
            type_params,
            indices,
            ty,
            r#trait: _,
            witness,
            args,
            trait_indices,
            assoc_tys,
            assoc_binders: _,
            members: _,
            supers,
            argument_evidence,
            assoc_evidence,
            member_evidence,
        } = self;
        ty_params(type_params, m);
        logical(indices, m);
        ty.ids(m);
        *witness = m.tm(*witness);
        types(args, m);
        terms(trait_indices, m);
        named(assoc_tys, m, Ty::ids);
        evidence(supers, m);
        evidence(argument_evidence, m);
        named(assoc_evidence, m, |es, m| evidence(es, m));
        named(member_evidence, m, |es, m| named(es, m, Ev::ids));
    }
}

impl super::Datum {
    fn ids(&mut self, m: &mut dyn Ids) {
        use super::Datum::*;
        match self {
            Pointer { o } => o.map(&mut Every(m)),
            Proof { t } => *t = m.tm(*t),
            Fields { xs } | Variant { xs, .. } | Array { xs } => {
                xs.iter_mut().for_each(|x| x.ids(m))
            }
            Run { x, .. } | Repeated { x } | Within { x, .. } => x.ids(m),
            Const { .. } | Address { .. } | Absent | Unwritten | Null | Empty => {}
        }
    }
}

impl StaticDecl {
    pub fn ids(&mut self, m: &mut dyn Ids) {
        self.ty.ids(m);
        self.init.ids(m);
    }
}

impl Program {
    /// Every term and shape id of the program. Its kernel definitions and
    /// inductives have stores of their own, and hold none ([`Program::shared`]).
    pub fn ids(&mut self, m: &mut dyn Ids) {
        self.snaps.iter_mut().for_each(|d| d.ids(m));
        self.structs.iter_mut().for_each(|d| d.ids(m));
        self.enums.iter_mut().for_each(|d| d.ids(m));
        self.traits.iter_mut().for_each(|d| d.ids(m));
        self.impls.iter_mut().for_each(|d| d.ids(m));
        named(self.fns.make_mut(), m, FnSig::ids);
        named(&mut self.erased_fns, m, |(sig, body), m| {
            sig.ids(m);
            if let Some(b) = body {
                b.ids(m);
            }
        });
        self.bodies.ids(m);
        self.statics.iter_mut().for_each(|d| d.ids(m));
        named(&mut self.bound, m, BoundDecl::ids);
    }

    /// The kernel terms of the program's logical declarations, which a
    /// library's store keeps ([`crate::shared`]).
    pub fn shared(&self) -> impl Iterator<Item = &SharedTerm> {
        let bound = self.bound.iter().filter_map(|(_, d)| match d {
            BoundDecl::Inductive { d } => Some(d),
            BoundDecl::Trait { .. } => None,
        });
        let inductives = self.inductives.iter().chain(bound);
        let definitions = self.definitions.iter().flat_map(|d| [&d.r#type, &d.value]);
        inductives.flat_map(Inductive::terms).chain(definitions)
    }
}

impl BoundDecl {
    /// Every term and shape id of the library's declaration; an
    /// inductive has none ([`Program::ids`]).
    pub fn ids(&mut self, m: &mut dyn Ids) {
        match self {
            BoundDecl::Trait { d } => d.ids(m),
            BoundDecl::Inductive { .. } => {}
        }
    }
}

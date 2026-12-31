//! The exact types of the type arguments that logic passes along
//! (`core.type.exact`), by the kernel's own function
//! ([`c::exact::exact_terms`]). What it reads of a program comes from the
//! environment here. What is not known gives a term of an unknown value,
//! which is refused where it is used ([`known`]).

use super::logic::{shape_type, type_vars};
use super::{BTreeSet, R, Types, map_ty_terms, t, unsupported};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::kernel::{self as k, ExactAs};
use proverb_core::chapter13::lookup::declared;
use proverb_core::chapter13::tree;
use proverb_store::terms::Store;
use std::sync::Arc;

/// What an associated type of a type parameter is where the type is written.
enum Assoc {
    /// The type that a bound in scope fixes it to.
    Is(c::Ty),
    /// The type variable that Core has for it.
    Variable(String),
}

/// The declarations that the types of `node` name.
struct Declared<'a, 'e> {
    tys: &'a Types<'e>,
    node: t::NodeId,
    /// The associated types of type parameters in the type.
    assocs: Vec<(c::Ty, Assoc)>,
}

/// `t` if all of it is known.
pub(super) fn known(node: t::NodeId, t: c::TmTree) -> R<c::TmTree> {
    match unknown(&t) {
        true => unsupported(node, "the exact type of this type"),
        false => Ok(t),
    }
}

/// Whether some part of `t` is of an unknown value.
fn unknown(t: &c::TmTree) -> bool {
    use c::TmTree as T;
    match t {
        T::Unrepresented { .. } => true,
        T::App { f, a } => unknown(f) || unknown(a),
        T::Lam { domain, body } | T::Pi { domain, body } => unknown(domain) || unknown(body),
        _ => false,
    }
}

impl Types<'_> {
    /// The exact types that [`ExactAs::ALL`] lists, at the run-time type `a`.
    /// Each has unknown parts where it is not known ([`known`]).
    pub(super) fn exact_types(&self, node: t::NodeId, a: t::TyId) -> [c::TmTree; 4] {
        if let t::Ty::Param(name) = self.d.ty(a)
            && !self.logic_generic(name)
        {
            return ExactAs::ALL.map(|x| tree::var(&x.name(name)));
        }
        let mut st = Store::default();
        let mut assocs = vec![];
        let found = (self.assocs_in(&mut st, node, a, &mut assocs))
            .and_then(|()| self.ty(&mut st, node, a));
        match found {
            Ok(ty) => self.exact(&mut st, node, assocs, &ty),
            Err(_) => ExactAs::ALL.map(|_| c::TmTree::Unrepresented {
                what: "the exact type of this type".into(),
            }),
        }
    }

    /// Those at the type `a` of the logic.
    pub(super) fn exact_of_logic(&self, node: t::NodeId, a: &c::TmTree) -> [c::TmTree; 4] {
        let mut st = Store::default();
        let ty = c::Ty::logical(c::LogicalTy::Ty {
            r#type: tree::id(&mut st, a),
        });
        self.exact(&mut st, node, vec![], &ty)
    }

    /// Those of a field's Core type `u`, as the declaration of `owner` writes
    /// it, with `terms` for the variables of its type parameters; none for one
    /// that is not known.
    pub(super) fn exact_field(
        &self,
        node: t::NodeId,
        owner: &str,
        u: &c::Ty,
        terms: &[(String, c::TmTree)],
    ) -> [Option<c::TmTree>; 4] {
        let mut st = Store::default();
        let mut whole = true;
        let u = map_ty_terms(
            &mut st,
            u.clone(),
            0,
            &mut |st, t, _| match self.env.written(owner, t) {
                Some(t) => tree::id(st, t),
                None => {
                    whole = false;
                    c::terms::mk::unrepresented(st, "a term of this declaration")
                }
            },
        );
        if !whole {
            return [const { None }; 4];
        }
        let exact = self.exact(&mut st, node, vec![], &u);
        exact.map(|t| Some(t.subst(terms)).filter(|t| !unknown(t)))
    }

    fn exact(
        &self,
        st: &mut Store,
        node: t::NodeId,
        assocs: Vec<(c::Ty, Assoc)>,
        ty: &c::Ty,
    ) -> [c::TmTree; 4] {
        let declared = Declared {
            tys: self,
            node,
            assocs,
        };
        c::exact::exact_terms(&declared, st, ty).map(|t| tree::tree(st, t))
    }

    /// Adds the associated types of type parameters in `a`, each with what it
    /// is.
    fn assocs_in(
        &self,
        st: &mut Store,
        node: t::NodeId,
        a: t::TyId,
        out: &mut Vec<(c::Ty, Assoc)>,
    ) -> R<()> {
        let inside: Vec<t::TyId> = match self.d.ty(a) {
            t::Ty::Tuple(ts) | t::Ty::Dependent { parts: ts, .. } => ts.clone(),
            t::Ty::Array { elem: u, .. }
            | t::Ty::Slice(u)
            | t::Ty::Ptr(u)
            | t::Ty::Static(u)
            | t::Ty::Snap(u) => {
                vec![*u]
            }
            t::Ty::Arrow { param, ret } => vec![*param, *ret],
            t::Ty::Adt { args, .. } => args.clone(),
            t::Ty::FnPtr {
                params,
                ret,
                needs,
                gives,
                ..
            } => {
                let needs = needs.iter().map(|(_, u)| u);
                (params
                    .iter()
                    .chain([ret])
                    .chain(needs)
                    .chain(gives)
                    .copied())
                .collect()
            }
            t::Ty::Assoc {
                r#trait,
                name,
                args,
                ..
            } => {
                let tr = self.d.path_of(*r#trait);
                if let Some(t::Ty::Param(p)) = args.first().map(|u| self.d.ty(*u))
                    && tr != super::MODEL
                    && !self.logic_generic(p)
                {
                    let is = match self.assoc_binding(p, tr, &args[1..], name) {
                        Some(u) => {
                            self.assocs_in(st, node, u, out)?;
                            Assoc::Is(self.ty(st, node, u)?)
                        }
                        None => {
                            let slot =
                                k::slot_trait(tr, self.bound_index(node, p, tr, &args[1..])?);
                            Assoc::Variable(k::assoc_name(p, &slot, name))
                        }
                    };
                    let ty = self.ty(st, node, a)?;
                    if out.iter().all(|(u, _)| *u != ty) {
                        out.push((ty, is));
                    }
                }
                args.clone()
            }
            _ => vec![],
        };
        (inside.into_iter()).try_for_each(|u| self.assocs_in(st, node, u, out))
    }
}

impl Declared<'_, '_> {
    fn assoc(&self, t: &c::Ty) -> Option<&Assoc> {
        (self.assocs.iter()).find_map(|(u, is)| (u == t).then_some(is))
    }

    /// What the instance `types` of the parameters `params` gives the
    /// variables `wanted` of theirs; none where one is not a parameter's
    /// snapshot type or number, or a variable of another type parameter.
    fn types_at(
        &self,
        st: &mut Store,
        params: &[c::TyParam],
        types: &[c::Ty],
        wanted: &BTreeSet<String>,
    ) -> Option<Vec<(String, c::Tm)>> {
        let mut at = vec![];
        for (q, u) in params.iter().zip(types) {
            let of = |x: &&String| {
                (x.strip_prefix(q.name.as_str()))
                    .is_some_and(|rest| rest.is_empty() || rest.starts_with("::"))
            };
            for x in wanted.iter().filter(of) {
                let term = match u {
                    c::Ty::Param { name } if !self.tys.logic_generic(name) => {
                        let i = type_vars(&q.name).iter().position(|y| y == x)?;
                        c::terms::mk::var(st, &type_vars(name)[i])
                    }
                    c::Ty::Const { arg } if *x == q.name => {
                        c::exact::Declarations::number(self, st, arg)
                    }
                    _ if *x == q.name => self.snapshot(st, u)?,
                    _ => return None,
                };
                at.push((x.clone(), term));
            }
        }
        Some(at)
    }

    /// The snapshot type of `t`, where no term in it has to be read back.
    fn snapshot(&self, st: &mut Store, t: &c::Ty) -> Option<c::Tm> {
        if let c::Ty::Logical {
            ty: c::LogicalTy::Ty { r#type },
            ..
        } = t
        {
            return Some(*r#type);
        }
        let shape = self.tys.core_shape(self.node, "", t, &[], &[]).ok()?;
        Some(tree::id(st, &shape_type(shape)))
    }
}

impl c::form::Types for Declared<'_, '_> {
    fn normal(&self, st: &mut Store, t: &c::Ty, _: &[c::Ty]) -> c::Ty {
        c::exact::Declarations::normal(self, st, t)
    }

    fn own_form(&self, st: &mut Store, t: &c::Ty) -> Option<c::Form> {
        let c::Ty::Named { name, args, .. } = t else {
            return None;
        };
        let d = declared(&self.tys.env.adts.0, name)?;
        let own = &d.own.as_ref()?.form;
        let mut wanted = BTreeSet::new();
        let written = own.map(&mut |u| {
            map_ty_terms(st, u.clone(), 0, &mut |st, t, _| {
                let t = match self.tys.env.written(name, t) {
                    Some(t) => tree::id(st, t),
                    None => c::terms::mk::unrepresented(st, "a term of this declaration"),
                };
                c::terms::variables(st, t.0, &mut wanted);
                t
            })
        });
        let types: Vec<(c::Name, c::Ty)> = (d.type_params.iter().map(|q| q.name))
            .zip(args.iter().cloned())
            .collect();
        let at = self.types_at(st, &d.type_params, args, &wanted)?;
        Some(written.map(&mut |u| u.subst(st, &types, &at)))
    }
}

impl c::exact::Declarations for Declared<'_, '_> {
    fn number(&self, st: &mut Store, n: &c::Len) -> c::Tm {
        match n {
            c::Len::Lit { n } => c::terms::mk::nat(st, *n),
            c::Len::Param { name } => c::terms::mk::var(st, name),
            c::Len::Named { .. } => c::terms::mk::unrepresented(st, "the value of a constant"),
        }
    }

    fn argument(&self, st: &mut Store, _: &c::Ty, _: &Arc<c::ValueArg>) -> c::Tm {
        c::terms::mk::unrepresented(st, "the value of a const argument")
    }

    fn large_inductive(&self, name: &str) -> bool {
        self.tys.env.large_types.contains(name)
    }

    fn normal(&self, st: &mut Store, t: &c::Ty) -> c::Ty {
        match (t, self.assoc(t)) {
            (_, Some(Assoc::Is(u))) => self.normal(st, u),
            // a logic fn's own type parameter is a type of the logic
            (c::Ty::Param { name }, _) if self.tys.logic_generic(name) => {
                let r#type = c::terms::mk::var(st, name);
                c::Ty::logical(c::LogicalTy::Ty { r#type })
            }
            (c::Ty::Logical { ty, form }, _) => c::Ty::Logical {
                ty: ty.clone(),
                form: self.normal_form(st, form),
            },
            _ => t.clone(),
        }
    }

    fn normal_form(&self, st: &mut Store, f: &c::Form) -> c::Form {
        c::form::normal(self, st, f, &[])
    }

    fn assoc_var(&self, _: &mut Store, t: &c::Ty) -> Option<String> {
        match self.assoc(t)? {
            Assoc::Variable(name) => Some(name.clone()),
            Assoc::Is(_) => None,
        }
    }

    fn values(&self, name: &str) -> Vec<usize> {
        let d = declared(&self.tys.env.adts.0, name);
        d.map_or_else(Vec::new, c::StructDecl::values)
    }

    fn value_types(&self, st: &mut Store, t: &c::Ty) -> Option<Vec<c::Tm>> {
        let c::Ty::Named {
            name,
            args,
            indices,
            ..
        } = t
        else {
            return None;
        };
        let d = declared(&self.tys.env.adts.0, name)?;
        let types = (d.values().into_iter())
            .map(|i| {
                let c::LogicalTy::Ty { r#type } = &d.indices[i].1 else {
                    return None;
                };
                Some(tree::id(st, self.tys.env.written(name, *r#type)?))
            })
            .collect::<Option<Vec<_>>>()?;
        let mut wanted = BTreeSet::new();
        for a in &types {
            c::terms::variables(st, a.0, &mut wanted);
        }
        let mut at = self.types_at(st, &d.type_params, args, &wanted)?;
        at.extend(
            d.indices
                .iter()
                .map(|(x, _)| x.clone())
                .zip(indices.iter().copied()),
        );
        let at: Vec<_> = at.iter().map(|(x, t)| (st.sym(x), *t)).collect();
        Some(
            (types.into_iter())
                .map(|a| c::terms::subst(st, a, &at))
                .collect(),
        )
    }

    fn image(&self, st: &mut Store, t: &c::Ty) -> c::Tm {
        match self.snapshot(st, t) {
            Some(t) => t,
            None => c::terms::mk::unrepresented(st, "the snapshot type of this type"),
        }
    }
}

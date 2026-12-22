//! Replay a place law using only the Core program and its admitted logic.
use super::kernel::{Kernel, embed};
use super::place_frame::PlaceLayout;
use super::terms::{self, Terms, View, mk};
use super::{Impl, Intrinsic, LogicalTy, MemOp, Mode, Program, Tm, Ty};
use proverb_store::terms::Store;

pub struct Rules<'a> {
    layout: PlaceLayout<'a>,
    module: &'a str,
}

impl<'a> Rules<'a> {
    pub fn discover(p: &'a Program) -> Option<Self> {
        // Closed specializations have no carrier or issuer parameter.
        // Both generic operations must agree on the linear record.
        let generic = |op| {
            let mut candidates = p.fns.iter().filter(|(_, s)| {
                s.intrinsic == Some(Intrinsic::Mem { op }) && s.type_params.len() == 3
            });
            let (name, s) = candidates.next()?;
            if candidates.next().is_some() {
                return None;
            }
            let [cell, carrier, issuer] = s.type_params.as_slice() else {
                return None;
            };
            let [bound] = issuer.bounds.as_slice() else {
                return None;
            };
            let [(associated, Ty::Param { name: n })] = bound.bindings.as_slice() else {
                return None;
            };
            let [
                (_, (Mode::Val, Ty::Ptr { target })),
                middle @ ..,
                (
                    _,
                    (
                        Mode::Val,
                        Ty::Named {
                            name: record,
                            args,
                            indices,
                        },
                    ),
                ),
            ] = s.params.as_slice()
            else {
                return None;
            };
            let Ty::Param { name: t } = target.as_ref() else {
                return None;
            };
            match (op, middle) {
                (MemOp::Take, []) => {}
                (MemOp::Store, [(_, (Mode::Val, Ty::Param { name }))]) if name == t => {}
                _ => return None,
            }
            let [Ty::Param { name: x }, Ty::Param { name: y }] = args.as_slice() else {
                return None;
            };
            if t != &cell.name
                || n != &carrier.name
                || x != n
                || y != &issuer.name
                || indices.len() != 1
            {
                return None;
            }
            Some((
                name.rsplit_once("::")?.0,
                bound.r#trait.as_str(),
                associated.as_str(),
                record.as_str(),
            ))
        };
        let take = generic(MemOp::Take)?;
        if generic(MemOp::Store)? != take {
            return None;
        }
        let (module, interface, associated, record) = take;
        Some(Self {
            module,
            layout: PlaceLayout {
                interface,
                associated,
                record,
            },
        })
    }

    pub fn predicate(&self, write: bool) -> String {
        format!(
            "{}::{}",
            self.module,
            if write { "writes" } else { "reads" }
        )
    }

    /// Replay without access to the elaborator's choice of issuer.
    pub fn replay(&self, st: &mut Store, k: &Kernel<'_>, imp: &Impl) -> bool {
        let large = format!("$semantic.{}", self.layout.interface);
        k.program
            .impls
            .iter()
            .filter(|i| i.r#trait == self.layout.interface || i.r#trait == large)
            .any(|i| self.for_issuer(st, k, imp, &i.ty))
    }

    /// The source checker also requires agreement with the explicit
    /// type argument in the law statement.
    pub fn for_issuer(&self, st: &mut Store, k: &Kernel<'_>, imp: &Impl, ty: &Ty) -> bool {
        let k = k.scoped(imp.type_params.clone());
        let Some(issuer) = self.layout.issuer(st, &k, ty) else {
            return false;
        };
        self.at(st, &k, imp, issuer).is_some()
    }

    fn at(&self, st: &mut Store, k: &Kernel<'_>, imp: &Impl, issuer: &Impl) -> Option<()> {
        let write = match imp.r#trait.as_str() {
            "foundation::mem::Place" => false,
            "foundation::mem::PlaceMut" => true,
            _ => return None,
        };
        let [cell] = imp.args.as_slice() else {
            return None;
        };
        let Ty::Named { name, .. } = &imp.ty else {
            return None;
        };
        let mut locals = imp.indices.clone();
        let mut args = k
            .scope_context(st)
            .iter()
            .map(|(n, _)| mk::var(st, n))
            .collect::<Vec<_>>();
        args.extend(imp.indices.iter().map(|(n, _)| mk::var(st, n)));
        let mut bind = |st: &mut Store, n: &str, t: &Ty| {
            let ty = k.image(st, t);
            locals.push((n.into(), LogicalTy::Ty { r#type: ty }));
            mk::var(st, n)
        };
        let owner = bind(st, "$owner", &imp.ty);
        let incoming = write.then(|| bind(st, "$incoming", cell));
        let h = mk::var(st, "$ready");
        let a = self
            .layout
            .place_access(k, st, &issuer.ty, imp, [owner, h], incoming)?;
        locals.push(("$ready".into(), LogicalTy::Ty { r#type: a.ready }));
        if k.context_error(st, &locals).is_some() {
            return None;
        }
        let cell_ty = k.image(st, cell);
        let cp = mk::c(st, "foundation::typed::copyable", &[]);
        let cp_args = [cell_ty, k.model_image(st, cell), k.model_fn(st, cell)];
        let cp = mk::apps(st, cp, cp_args);
        let mut actual = vec![a.before, a.address, a.value];
        actual.extend(incoming);
        actual.push(cp);
        if let Some(w) = a.replacement {
            if !self.layout.place_frame_converts(
                k,
                st,
                &locals,
                &issuer.ty,
                &imp.ty,
                [owner, w.updated],
            ) {
                return None;
            }
            actual.push(w.after);
        }
        let (_, stake) = issuer
            .assoc_tys
            .iter()
            .find(|(n, _)| n == self.layout.associated)?;
        let typed = k.witness_of(
            st,
            &|st, t| k.image(st, t),
            true,
            &issuer.ty,
            super::typeid::TYPED,
            &[],
        )?;
        let prefix = [
            k.image(st, &issuer.ty),
            k.model_image(st, &issuer.ty),
            k.model_fn(st, &issuer.ty),
            cell_ty,
            k.image(st, stake),
            k.model_image(st, stake),
            k.model_fn(st, stake),
            issuer.witness,
            typed,
        ];
        let predicate = self.predicate(write);
        let def = k
            .program
            .definitions
            .iter()
            .find(|d| d.name == predicate && !d.opaque_body)?;
        let mut body = embed(st, &def.value);
        for arg in prefix {
            let View::Lam { body: b, .. } = st.tm_view(body) else {
                return None;
            };
            body = terms::instantiate(st, b, arg);
        }
        let body = reduce(st, body, self.layout.interface, 512).ok()?;
        let expected = mk::apps(st, body, actual);
        let goal = LogicalTy::Ty { r#type: expected };
        args.push(owner);
        args.extend(incoming);
        args.push(h);
        let law = format!("{name}::{}", if write { "store_ok" } else { "load_ok" });
        let f = mk::c(st, &law, &[]);
        let proof = mk::apps(st, f, args);
        (k.proof_type(st, &locals, &goal) && k.has_type(st, &locals, &proof, &goal)).then_some(())
    }
}

// Project concrete dictionaries before rechecking the instantiated body.
// The generic predicate's original universe may be too small for this
// issuer. Do not use an ill-typed intermediate as proof of anything.
fn reduce(st: &mut Store, t: Tm, interface: &str, fuel: u32) -> Result<Tm, ()> {
    let next = fuel.checked_sub(1).ok_or(())?;
    if matches!(st.tm_view(t), View::App { .. }) {
        let (head, args) = mk::spine(st, t);
        if let Some(base) = mk::as_const(st, head)
            .and_then(|n| n.strip_suffix(".interface.rec"))
            .map(str::to_owned)
        {
            let parameters = if base == "Charter" {
                1
            } else if base == interface {
                2
            } else {
                return Err(());
            };
            // Only a nonrecursive single-constructor projection. The
            // motive precedes the unique minor premise and the receiver.
            let mut body = *args.get(parameters + 1).ok_or(())?;
            let mut fields = 0;
            while let View::Lam { body: b, .. } = st.tm_view(body) {
                fields += 1;
                body = b;
            }
            let View::Bound { i: selected } = st.tm_view(body) else {
                return Err(());
            };
            if selected as usize >= fields {
                return Err(());
            }
            let dict = reduce(st, *args.get(parameters + 2).ok_or(())?, interface, next)?;
            let (ctor, params) = mk::spine(st, dict);
            let ctor = mk::as_const(st, ctor).ok_or(())?;
            if ctor.strip_prefix("$semantic.").unwrap_or(ctor) != format!("{base}.interface.mk")
                || params.len() != fields + parameters
            {
                return Err(());
            }
            let val = params[params.len() - 1 - selected as usize];
            let term = mk::apps(st, val, args[parameters + 3..].iter().copied());
            return reduce(st, term, interface, next);
        }
    }
    terms::map_children(st, t, &mut |st, x, _| reduce(st, x, interface, next))
}

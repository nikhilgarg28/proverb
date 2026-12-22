//! Replay a place law using only the Core program and its admitted logic.
use super::kernel::{Kernel, embed};
use super::place_frame::PlaceLayout;
use super::terms::{self, Terms, View, mk};
use super::{Impl, Intrinsic, LogicalTy, MemOp, Mode, Program, Tm, Ty};
use proverb_store::terms::Store;

enum Law {
    Access { cell: Tm, write: bool },
    Extent,
    Clean,
}

pub fn ptr_cast(k: &Kernel<'_>, st: &mut Store, sig: &super::FnSig) -> Option<()> {
    let rules = Rules::discover(k.program)?;
    let [t, u] = sig.type_params.as_slice() else {
        return None;
    };
    let [(p, _)] = sig.params.as_slice() else {
        return None;
    };
    let [(_, result)] = sig.gives.as_slice() else {
        return None;
    };
    if !sig.needs.is_empty() || !sig.generic.is_empty() || sig.results != 0 {
        return None;
    }
    let source = observation(st, &rules, k.program, &t.name, p)?;
    let dest = observation(st, &rules, k.program, &u.name, &sig.result)?;
    let loc = mk::c(st, "foundation::typed::Loc", &[]);
    (eq_rhs(st, result, loc, dest)? == source).then_some(())
}

pub fn offset_ok(st: &mut Store, k: &Kernel<'_>, sig: &super::FnSig) -> bool {
    Rules::discover(k.program).is_some_and(|r| r.offset(st, k, sig).is_some())
}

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
        let cp = copyable(st, k, cell);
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
        let goal = self.goal(
            st,
            k,
            issuer,
            Law::Access {
                cell: cell_ty,
                write,
            },
            actual,
        )?;
        args.push(owner);
        args.extend(incoming);
        args.push(h);
        let law = format!("{name}::{}", if write { "store_ok" } else { "load_ok" });
        let f = mk::c(st, &law, &[]);
        let proof = mk::apps(st, f, args);
        (k.proof_type(st, &locals, &goal) && k.has_type(st, &locals, &proof, &goal)).then_some(())
    }
    fn goal(
        &self,
        st: &mut Store,
        k: &Kernel<'_>,
        issuer: &Impl,
        law: Law,
        actual: Vec<Tm>,
    ) -> Option<LogicalTy> {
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
        let mut prefix = vec![
            k.image(st, &issuer.ty),
            k.model_image(st, &issuer.ty),
            k.model_fn(st, &issuer.ty),
        ];
        let predicate = match law {
            Law::Access { cell, write } => {
                prefix.push(cell);
                self.predicate(write)
            }
            Law::Clean => format!("{}::clean_on_return", self.module),
            Law::Extent => format!("{}::within", self.module),
        };
        prefix.extend([
            k.image(st, stake),
            k.model_image(st, stake),
            k.model_fn(st, stake),
            issuer.witness,
            typed,
        ]);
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
        Some(LogicalTy::Ty { r#type: expected })
    }
    /// Check offset against the actual permission. A valid target extent
    /// implies that the nonnegative byte displacement fits the same live
    /// block as the source, including when the stride is zero.
    fn offset(&self, st: &mut Store, k: &Kernel<'_>, sig: &super::FnSig) -> Option<()> {
        let [t] = sig.type_params.as_slice() else {
            return None;
        };
        let [(ptr, _), (g, (_, ty @ Ty::Named { name, .. })), (index, _)] = sig.params.as_slice()
        else {
            return None;
        };
        let [location, bound] = sig.needs.as_slice() else {
            return None;
        };
        let [(_, result)] = sig.gives.as_slice() else {
            return None;
        };
        if sig.results != 0 {
            return None;
        }
        let loc = mk::c(st, "foundation::typed::Loc", &[]);
        let source = observation(st, self, k.program, &t.name, ptr)?;
        let base = eq_rhs(st, &location.ty, loc, source)?;
        let target = observation(st, self, k.program, &t.name, &sig.result)?;
        let Ty::Int {
            width: w @ (8 | 16 | 32 | 64 | 128),
            signed: false,
            size: true,
        } = sig.params[2].1.1
        else {
            return None;
        };
        let i = super::kernel::int_model(st, w, false, index);
        let mut args = k
            .scope_context(st)
            .iter()
            .map(|(n, _)| mk::var(st, n))
            .collect::<Vec<_>>();
        if args.len() != 3 {
            return None;
        }
        let elem = mk::c(st, "foundation::typed::Loc::elem", &[]);
        let destination = mk::apps(st, elem, [args[0], args[1], args[2], base, i]);
        if eq_rhs(st, result, loc, target) != Some(destination) {
            return None;
        }
        let max = mk::nat(st, super::check::signed_max(w));
        let size = mk::c(st, "Layout.size", &[]);
        let size = mk::apps(st, size, [max, args[0]]);
        let owner = mk::var(st, g);
        let mut locals = sig.generic.clone();
        locals.push((
            g.clone(),
            LogicalTy::Ty {
                r#type: k.image(st, ty),
            },
        ));
        locals.push((
            index.clone(),
            LogicalTy::Ty {
                r#type: super::kernel::int_ty(st, w, false),
            },
        ));
        if !k.proof_type(st, &locals, &bound.ty) {
            return None;
        }
        locals.push((bound.name.clone(), bound.ty.clone()));
        args.extend(sig.generic.iter().map(|(n, _)| mk::var(st, n)));
        args.extend([owner, i, mk::var(st, &bound.name)]);
        let proof = mk::c(st, &format!("{name}::offset_ok"), &[]);
        let proof = mk::apps(st, proof, args);
        for candidate in &k.program.impls {
            if candidate.r#trait != self.layout.interface
                && candidate.r#trait != format!("$semantic.{}", self.layout.interface)
            {
                continue;
            }
            let Some(issuer) = self.layout.issuer(st, k, &candidate.ty) else {
                continue;
            };
            let Some(before) = self.layout.place_stakes(k, st, &issuer.ty, ty, owner) else {
                continue;
            };
            let Some(goal) = self.goal(st, k, issuer, Law::Extent, vec![before, destination, size])
            else {
                continue;
            };
            if k.proof_type(st, &locals, &goal) && k.has_type(st, &locals, &proof, &goal) {
                return Some(());
            }
        }
        None
    }

    /// The pointer has already been advanced by the caller. Check at the
    /// exact address required by the contract, with the same index for the
    /// receiver, load and replacement. No knowledge of the issuer is needed.
    fn indexed(
        &self,
        st: &mut Store,
        k: &Kernel<'_>,
        sig: &super::FnSig,
        write: bool,
    ) -> Option<()> {
        let [t] = sig.type_params.as_slice() else {
            return None;
        };
        let [
            (ptr, (_, Ty::Ptr { target })),
            (owner, (_, ty @ Ty::Named { name, .. })),
        ] = sig.params.as_slice()
        else {
            return None;
        };
        let [params @ .., (i, LogicalTy::Ty { r#type: nat })] = sig.generic.as_slice() else {
            return None;
        };
        let [address, ready] = sig.needs.as_slice() else {
            return None;
        };
        let [(_, result), post @ ..] = sig.gives.as_slice() else {
            return None;
        };
        if sig.results != 0
            || !(post.len() == usize::from(write) || write && post.len() == 2)
            || *nat != mk::c(st, "Nat", &[])
        {
            return None;
        }
        let cell = mk::var(st, &t.name);
        let observed = observation(st, self, k.program, &t.name, ptr)?;
        let loc = mk::c(st, "foundation::typed::Loc", &[]);
        let address = eq_rhs(st, &address.ty, loc, observed)?;
        let element = mk::var(st, &sig.result);
        let value = eq_rhs(st, result, cell, element)?;
        let mut locals = sig.generic.clone();
        let permission = k.image(st, ty);
        locals.push((owner.clone(), LogicalTy::Ty { r#type: permission }));
        locals.push((ready.name.clone(), ready.ty.clone()));
        if !k.has_type(st, &locals, &value, &LogicalTy::Ty { r#type: cell }) {
            return None;
        }
        let owner = mk::var(st, owner);
        let h = mk::var(st, &ready.name);
        let mut args = k
            .scope_context(st)
            .iter()
            .map(|(n, _)| mk::var(st, n))
            .collect::<Vec<_>>();
        args.extend(params.iter().map(|(n, _)| mk::var(st, n)));
        args.extend([owner, mk::var(st, i)]);
        let update = if let [(_, post), ..] = post {
            let final_owner = mk::var(st, &super::kernel::final_name(&sig.params[1].0));
            let updated = eq_rhs(st, post, permission, final_owner)?;
            let input = super::kernel::final_name(&sig.result);
            let incoming = mk::var(st, &input);
            locals.push((input, LogicalTy::Ty { r#type: cell }));
            args.push(incoming);
            Some((incoming, updated))
        } else {
            None
        };
        args.push(h);
        if k.context_error(st, &locals).is_some()
            || !k.proof_type(st, &locals[..sig.generic.len() + 1], &ready.ty)
        {
            return None;
        }
        // An indexed setter must restore the same ready predicate and
        // observe the incoming value through the same getter.
        if let Some((incoming, updated)) = update {
            let owner_subst = (sig.params[1].0.clone(), updated);
            let next = ready.ty.subst(st, std::slice::from_ref(&owner_subst));
            let restore = mk::c(st, &format!("{name}::set_ready_at"), &[]);
            let restored = mk::apps(st, restore, args.clone());
            if !k.has_type(st, &locals, &restored, &next) {
                return None;
            }
            let read_back = value.subst(st, &[owner_subst, (ready.name.clone(), restored)]);
            let eq = mk::c(st, "Eq", &[1]);
            let same = LogicalTy::Ty {
                r#type: mk::apps(st, eq, [cell, read_back, incoming]),
            };
            let get = mk::c(st, &format!("{name}::set_value_at"), &[]);
            let agreement = mk::apps(st, get, args.clone());
            if !k.proof_type(st, &locals, &same) || !k.has_type(st, &locals, &agreement, &same) {
                return None;
            }
            // A further projection of the setter may be exposed to the
            // caller only when a checked theorem proves that exact clause.
            if let [_, (_, clause)] = post {
                let mut context = locals.clone();
                context.push((
                    super::kernel::final_name(&sig.params[1].0),
                    LogicalTy::Defined {
                        r#type: std::sync::Arc::new(LogicalTy::Ty { r#type: permission }),
                        value: updated,
                    },
                ));
                let f = mk::c(st, &format!("{name}::writeback_at"), &[]);
                let proof = mk::apps(st, f, args.clone());
                if !k.proof_type(st, &context, clause) || !k.has_type(st, &context, &proof, clause)
                {
                    return None;
                }
            }
        }
        let law = format!(
            "{name}::{}",
            if write { "store_at_ok" } else { "load_at_ok" }
        );
        let f = mk::c(st, &law, &[]);
        let proof = mk::apps(st, f, args);
        let cp = copyable(st, k, target);
        for candidate in &k.program.impls {
            if candidate.r#trait != self.layout.interface
                && candidate.r#trait != format!("$semantic.{}", self.layout.interface)
            {
                continue;
            }
            let Some(issuer) = self.layout.issuer(st, k, &candidate.ty) else {
                continue;
            };
            let Some(before) = self.layout.place_stakes(k, st, &issuer.ty, ty, owner) else {
                continue;
            };
            let mut actual = vec![before, address, value];
            if let Some((incoming, updated)) = update {
                let Some(after) = self.layout.place_stakes(k, st, &issuer.ty, ty, updated) else {
                    continue;
                };
                if !self.layout.place_frame_converts(
                    k,
                    st,
                    &locals,
                    &issuer.ty,
                    ty,
                    [owner, updated],
                ) {
                    continue;
                }
                actual.extend([incoming, cp, after]);
            } else {
                actual.push(cp)
            }
            let Some(goal) = self.goal(st, k, issuer, Law::Access { cell, write }, actual) else {
                continue;
            };
            if k.proof_type(st, &locals, &goal) && k.has_type(st, &locals, &proof, &goal) {
                return Some(());
            }
        }
        None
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
// The raw machine interpreter also has programs without foundation
// (MemRunLitmus). When checking a library with Place, require the
// generic methods to carry the indexed bound and both sides of the
// contract. A correctly shaped pointer alone is insufficient.
pub fn via_ok(st: &mut Store, k: &Kernel<'_>, sig: &super::FnSig, write: bool) -> bool {
    let p = k.program;
    if sig.type_params.len() == 1 {
        return Rules::discover(p).is_some_and(|r| {
            r.indexed(st, &k.scoped(sig.type_params.clone()), sig, write)
                .is_some()
        });
    }
    const READ: &str = "foundation::mem::Place";
    const WRITE: &str = "foundation::mem::PlaceMut";
    if !p
        .traits
        .iter()
        .any(|t| matches!(t.name.as_str(), READ | WRITE))
    {
        return true;
    }
    let Some(rules) = Rules::discover(p) else {
        return false;
    };
    let [t, perm] = sig.type_params.as_slice() else {
        return false;
    };
    let [(index, LogicalTy::Ty { r#type: loc })] = sig.generic.as_slice() else {
        return false;
    };
    let [(ptr, _), (owner, _)] = sig.params.as_slice() else {
        return false;
    };
    let [bound] = perm.bounds.as_slice() else {
        return false;
    };
    let [addr, ready] = sig.needs.as_slice() else {
        return false;
    };
    let [(_, result), rest @ ..] = sig.gives.as_slice() else {
        return false;
    };
    let a = mk::var(st, index);
    let cell = mk::var(st, &t.name);
    let permission = mk::var(st, &perm.name);
    let logical = |r#type| Ty::Logical {
        ty: LogicalTy::Ty { r#type },
    };
    if bound.r#trait != if write { WRITE } else { READ }
        || !matches!(bound.args.as_slice(),[Ty::Param{name}] if *name==t.name)
        || bound.indices != [a]
        || bound.bindings
            != [
                ("$receiver_snapshot".into(), logical(permission)),
                ("$argument_snapshot:0".into(), logical(cell)),
            ]
        || sig.results != 0
        || *loc != mk::c(st, "foundation::typed::Loc", &[])
        || rest.len() != usize::from(write)
    {
        return false;
    }
    let Some(observed) = observation(st, &rules, p, &t.name, ptr) else {
        return false;
    };
    let ptr_model = mk::var(st, &format!("{}::model", t.name));
    if eq_rhs(st, &addr.ty, *loc, observed) != Some(a) {
        return false;
    }
    let LogicalTy::Ty { r#type: pre } = ready.ty else {
        return false;
    };
    let e = mk::var(st, &sig.result);
    let Some(value) = eq_rhs(st, result, cell, e) else {
        return false;
    };
    let c = mk::var(st, owner);
    let h = mk::var(st, &ready.name);
    let read_dict = mk::var(st, &format!("{}::{READ}", perm.name));
    let method = |st: &mut Store, term, interface: &str, selected, extra: &[Tm]| {
        let (head, args) = mk::spine(st, term);
        let mut params = vec![
            mk::var(st, &format!("{}::model", perm.name)),
            ptr_model,
            mk::var(
                st,
                &format!("{}::{interface}::$receiver_snapshot::model", perm.name),
            ),
            cell,
        ];
        if interface == WRITE {
            params.push(read_dict);
        }
        let n = params.len();
        let dict = mk::var(st, &format!("{}::{interface}", perm.name));
        if head != mk::c(st, &format!("{interface}.interface.rec"), &[1])
            || args.len() != n + 5 + extra.len()
            || args[..n] != params
            || args[n + 2..n + 5] != [dict, a, c]
            || args[n + 5..] != *extra
        {
            return false;
        }
        let mut arm = args[n + 1];
        for _ in 0..if interface == WRITE { 3 } else { 2 } {
            let View::Lam { body, .. } = st.tm_view(arm) else {
                return false;
            };
            arm = body;
        }
        arm == mk::bound(st, selected)
    };
    if !method(st, pre, READ, 1, &[]) || !method(st, value, READ, 0, &[h]) {
        return false;
    }
    if let [(_, post)] = rest {
        let final_owner = mk::var(st, &super::kernel::final_name(owner));
        let final_element = mk::var(st, &super::kernel::final_name(&sig.result));
        let Some(update) = eq_rhs(st, post, permission, final_owner) else {
            return false;
        };
        return method(st, update, WRITE, 2, &[final_element]);
    }
    true
}

fn eq_rhs(st: &mut Store, ty: &LogicalTy, domain: Tm, x: Tm) -> Option<Tm> {
    let LogicalTy::Ty { r#type: v } = ty else {
        return None;
    };
    let (head, args) = mk::spine(st, *v);
    let [d, lhs, rhs] = args.as_slice() else {
        return None;
    };
    (head == mk::c(st, "Eq", &[1]) && *d == domain && *lhs == x).then_some(*rhs)
}
fn observation(st: &mut Store, rules: &Rules, p: &Program, t: &str, ptr: &str) -> Option<Tm> {
    let cell = mk::var(st, t);
    // Use the same pointer observation as the generic take contract.
    let (_, take) = p.fns.iter().find(|(_, s)| {
        s.type_params.len() == 3 && s.intrinsic == Some(Intrinsic::Mem { op: MemOp::Take })
    })?;
    let [
        super::NeedsParam {
            ty: LogicalTy::Ty { r#type: takes },
            ..
        },
    ] = take.needs.as_slice()
    else {
        return None;
    };
    let (pred, args) = mk::spine(st, *takes);
    if args.len() != 14 || pred != mk::c(st, &format!("{}::takes", rules.module), &[]) {
        return None;
    }
    let (loc_fn, _) = mk::spine(st, args[10]);
    let ptr_args = [
        cell,
        mk::var(st, &format!("{}::model", t)),
        mk::var(st, &format!("{}::model_of", t)),
        mk::var(st, ptr),
    ];
    Some(mk::apps(st, loc_fn, ptr_args))
}

fn copyable(st: &mut Store, k: &Kernel<'_>, cell: &Ty) -> Tm {
    let cell_ty = k.image(st, cell);
    let cp = mk::c(st, "foundation::typed::copyable", &[]);
    let cp_args = [cell_ty, k.model_image(st, cell), k.model_fn(st, cell)];
    mk::apps(st, cp, cp_args)
}

/// Synthetic allocations have no backing bytes. Check the issuer and
/// the exact born stake on both operations before erasing the permission.
pub fn synthetic_ok(st: &mut Store, k: &Kernel<'_>, sig: &super::FnSig, birth: bool) -> bool {
    Rules::discover(k.program).is_some_and(|r| r.synthetic(st, k, sig, birth).is_some())
}

fn block_id(st: &mut Store, loc: Tm) -> Tm {
    let addr = mk::c(st, "foundation::typed::Loc::addr", &[]);
    let addr = mk::app(st, addr, loc);
    let nat = mk::c(st, "Nat", &[]);
    let address = mk::c(st, "foundation::bytes::Addr", &[]);
    let motive = mk::lam(st, address, nat);
    let first = mk::bound(st, 1);
    let first = mk::lam(st, nat, first);
    let first = mk::lam(st, nat, first);
    let rec = mk::c(st, "foundation::bytes::Addr.rec", &[1]);
    mk::apps(st, rec, [motive, first, addr])
}

impl Rules<'_> {
    fn synthetic(
        &self,
        st: &mut Store,
        k: &Kernel<'_>,
        sig: &super::FnSig,
        birth: bool,
    ) -> Option<()> {
        use super::FnResult;
        let FnResult::Owned { ty: result } = &sig.ret else {
            return None;
        };
        let nat = mk::c(st, "Nat", &[]);
        let zero = mk::nat(st, 0);
        if !sig.type_params.is_empty()
            || sig.results != 0
            || sig
                .generic
                .iter()
                .any(|(_, t)| *t != (LogicalTy::Ty { r#type: nat }))
        {
            return None;
        }
        let (token, token_id, claim, i, n, al) = if birth {
            let [(alignment, _)] = sig.generic.as_slice() else {
                return None;
            };
            let al = mk::var(st, alignment);
            let [pow] = sig.needs.as_slice() else {
                return None;
            };
            let pow2 = mk::c(st, "foundation::mem::is_pow2", &[]);
            if !sig.params.is_empty()
                || pow.ty
                    != (LogicalTy::Ty {
                        r#type: mk::app(st, pow2, al),
                    })
            {
                return None;
            }
            let Ty::Tuple { elems, proofs } = result else {
                return None;
            };
            let [Ty::Logical { ty }, Ty::Ptr { target }, token, claim] = elems.as_slice() else {
                return None;
            };
            let loc = mk::c(st, "foundation::typed::Loc", &[]);
            if !proofs.is_empty()
                || *ty != (LogicalTy::Ty { r#type: loc })
                || !matches!(
                    target.as_ref(),
                    Ty::Int {
                        width: 8,
                        signed: false,
                        size: false
                    }
                )
            {
                return None;
            }
            let [(_, observed), (_, start)] = sig.gives.as_slice() else {
                return None;
            };
            let out = mk::var(st, &sig.result);
            let a = mk::field(st, out, "0");
            let ptr = mk::field(st, out, "1");
            let generic = observation(st, self, k.program, "$cell", "$ptr")?;
            let (observe, _) = mk::spine(st, generic);
            let args = [
                k.image(st, target),
                k.model_image(st, target),
                k.model_fn(st, target),
                ptr,
            ];
            let p = mk::apps(st, observe, args);
            let mut locals = sig.generic.clone();
            locals.push((sig.result.clone(), k.snap(st, result)));
            let goal = LogicalTy::Ty {
                r#type: super::kernel::eq(st, loc, p, a),
            };
            if !k.conv(st, &locals, observed, &goal) {
                return None;
            }
            let id = block_id(st, a);
            let at = mk::c(st, "foundation::typed::cell_at", &[]);
            let base = mk::apps(st, at, [id, zero, zero]);
            let same = mk::c(st, "foundation::typed::same", &[]);
            let test = mk::apps(st, same, [base, a]);
            let boolean = mk::c(st, "Bool", &[]);
            if eq_rhs(st, start, boolean, test)? != mk::c(st, "Bool.true", &[]) {
                return None;
            }
            // The address is two binders back in the third component
            // and three back in the fourth.
            let a = mk::bound(st, 1);
            let b = mk::bound(st, 2);
            (token, block_id(st, a), claim, block_id(st, b), zero, al)
        } else {
            let [(id, _), (size, _), (alignment, _)] = sig.generic.as_slice() else {
                return None;
            };
            let [(_, (Mode::Val, token)), (_, (Mode::Val, claim))] = sig.params.as_slice() else {
                return None;
            };
            let n = mk::var(st, size);
            if !sig.gives.is_empty()
                || *result != Ty::unit()
                || sig.needs.len() != 2
                || eq_rhs(st, &sig.needs[0].ty, nat, n)? != zero
            {
                return None;
            }
            (
                token,
                mk::var(st, id),
                claim,
                mk::var(st, id),
                n,
                mk::var(st, alignment),
            )
        };
        let clean = if birth { None } else { Some(&sig.needs[1].ty) };
        self.check_born(
            st,
            k,
            sig,
            Birth {
                token,
                token_id,
                claim,
                i,
                n,
                al,
                clean,
            },
        )
    }

    fn check_born(
        &self,
        st: &mut Store,
        k: &Kernel<'_>,
        sig: &super::FnSig,
        parts: Birth<'_>,
    ) -> Option<()> {
        let Birth {
            token,
            token_id,
            claim,
            i,
            n,
            al,
            clean,
        } = parts;
        let nat = mk::c(st, "Nat", &[]);
        let zero = mk::nat(st, 0);
        let Ty::Named {
            name,
            args,
            indices,
        } = claim
        else {
            return None;
        };
        let (
            [
                carrier,
                owner @ Ty::Named {
                    name: kind,
                    args: params,
                    indices: ids,
                },
            ],
            [x],
        ) = (args.as_slice(), indices.as_slice())
        else {
            return None;
        };
        let issuer = self.layout.issuer(st, k, owner)?;
        let large = issuer.r#trait != self.layout.interface;
        let prefix = if large { "$semantic." } else { "" };
        if *name != format!("{prefix}{}", self.layout.record)
            || !params.is_empty()
            || !ids.is_empty()
            || issuer
                .assoc_tys
                .iter()
                .find(|(key, _)| key == self.layout.associated)?
                .1
                != *carrier
            || sig.module.as_deref()? != kind.rsplit_once("::")?.0
        {
            return None;
        }
        if !matches!(token, Ty::Named {name, args, indices}
            if *name == format!("{}::Born", self.module)
                && args.as_slice() == std::slice::from_ref(owner)
                && indices.as_slice() == [token_id, n, al])
        {
            return None;
        }
        let (raw, actual) = mk::spine(st, *x);
        if actual != [i, n, al] || mk::as_const(st, raw).is_none() {
            return None;
        }
        // Check the issuer's equation at arbitrary inputs, never at
        // variables supplied by the caller or an assumed proof.
        let (ctor, fields) = mk::spine(st, issuer.witness);
        if mk::as_const(st, ctor)? != format!("{}.interface.mk", issuer.r#trait) {
            return None;
        }
        let [_, _, _, _, born, _, _, _, _, _, _] = fields.as_slice() else {
            return None;
        };
        let locals = ["$block", "$bytes", "$alignment"]
            .map(|name| (name.to_owned(), LogicalTy::Ty { r#type: nat }));
        let vars = locals.each_ref().map(|(name, _)| mk::var(st, name));
        let addr = mk::c(st, "foundation::bytes::Addr.mk", &[]);
        let addr = mk::apps(st, addr, [vars[0], zero]);
        let stake = mk::apps(st, raw, vars);
        let expected = mk::apps(st, *born, [addr, vars[1], vars[2]]);
        let eq = mk::c(st, "Eq", &[if large { 2 } else { 1 }]);
        let model = k.image(st, carrier);
        let goal = LogicalTy::Ty {
            r#type: mk::apps(st, eq, [model, stake, expected]),
        };
        let proof = mk::c(st, &format!("{kind}::raw_is_born"), &[]);
        let proof = mk::apps(st, proof, vars);
        if !k.proof_type(st, &locals, &goal) || !k.has_type(st, &locals, &proof, &goal) {
            return None;
        }
        if let Some(provided) = clean {
            let clean = self.goal(st, k, issuer, Law::Clean, vec![i, *x])?;
            if !k.proof_type(st, &sig.generic, &clean)
                || !k.conv(st, &sig.generic, provided, &clean)
            {
                return None;
            }
        }
        Some(())
    }
}

struct Birth<'a> {
    token: &'a Ty,
    token_id: Tm,
    claim: &'a Ty,
    i: Tm,
    n: Tm,
    al: Tm,
    clean: Option<&'a LogicalTy>,
}

/// The only source of a positive-size Born today is System. A new
/// backing allocator must distinguish its origin in the linear token
/// before it can participate in this protocol.
pub fn system_ok(st: &mut Store, k: &Kernel<'_>, sig: &super::FnSig, op: MemOp) -> bool {
    Rules::discover(k.program).is_some_and(|r| r.system(st, k, sig, op).is_some())
}

fn positive(st: &mut Store, n: Tm) -> Tm {
    let le = mk::c(st, "Nat.le", &[]);
    let succ = mk::c(st, "Nat.succ", &[]);
    let zero = mk::nat(st, 0);
    let one = mk::app(st, succ, zero);
    mk::apps(st, le, [one, n])
}

fn at_base(st: &mut Store, a: Tm, n: Tm) -> Tm {
    let i = block_id(st, a);
    let zero = mk::nat(st, 0);
    let at = mk::c(st, "foundation::typed::cell_at", &[]);
    let base = mk::apps(st, at, [i, n, zero]);
    let same = mk::c(st, "foundation::typed::same", &[]);
    let test = mk::apps(st, same, [base, a]);
    let boolean = mk::c(st, "Bool", &[]);
    let yes = mk::c(st, "Bool.true", &[]);
    super::kernel::eq(st, boolean, test, yes)
}

impl Rules<'_> {
    fn fresh(&self, t: &Ty, a: Tm, n: Tm, al: Tm) -> bool {
        matches!(t, Ty::Named {name, args, indices} if *name == format!("{}::SystemFresh", self.module)
            && args.is_empty() && indices.as_slice() == [a, n, al])
    }

    fn byte_location(&self, st: &mut Store, k: &Kernel<'_>, t: &Ty, ptr: Tm) -> Option<Tm> {
        let Ty::Ptr { target } = t else { return None };
        if !matches!(
            target.as_ref(),
            Ty::Int {
                width: 8,
                signed: false,
                size: false
            }
        ) {
            return None;
        }
        let generic = observation(st, self, k.program, "$cell", "$ptr")?;
        let (observe, _) = mk::spine(st, generic);
        // The result proof is under tuple binders. Use the source
        // integer projection here, without installing free locals for
        // those binders or relying on reduction in an empty context.
        let byte = super::kernel::int_ty(st, 8, false);
        let b = mk::bound(st, 0);
        let value = super::kernel::int_model_of(st, 8, false, b);
        let model = mk::lam(st, byte, value);
        let args = [byte, mk::c(st, "Nat", &[]), model, ptr];
        Some(mk::apps(st, observe, args))
    }

    fn system(&self, st: &mut Store, k: &Kernel<'_>, sig: &super::FnSig, op: MemOp) -> Option<()> {
        use super::kernel::{eq, int_model};
        let super::FnResult::Owned { ty: result } = &sig.ret else {
            return None;
        };
        if !sig.type_params.is_empty() || sig.results != 0 || !sig.gives.is_empty() {
            return None;
        }
        let nat = mk::c(st, "Nat", &[]);
        let loc = mk::c(st, "foundation::typed::Loc", &[]);
        let ty = |r#type| LogicalTy::Ty { r#type };
        if op == MemOp::ReserveSystem {
            let [
                (
                    size,
                    (
                        Mode::Val,
                        word @ Ty::Int {
                            width: w @ (32 | 64),
                            size: true,
                            signed: false,
                        },
                    ),
                ),
                (align, (Mode::Val, other)),
            ] = sig.params.as_slice()
            else {
                return None;
            };
            let [pre] = sig.needs.as_slice() else {
                return None;
            };
            let Ty::Named {
                name,
                args,
                indices,
            } = result
            else {
                return None;
            };
            let [Ty::Tuple { elems, proofs }] = args.as_slice() else {
                return None;
            };
            let [
                Ty::Logical { ty: a },
                Ty::Logical { ty: n },
                Ty::Logical { ty: al },
                ptr,
                fresh,
                Ty::Logical { ty: post },
            ] = elems.as_slice()
            else {
                return None;
            };
            // Runtime and erasure agree on the success tag and its
            // sole payload. The enum name alone cannot establish this.
            let variants = k.variants(st, result)?;
            let [(some, payload), (none, empty)] = variants.as_slice() else {
                return None;
            };
            if some != "Some"
                || payload != args
                || none != "None"
                || !empty.is_empty()
                || *w != k.usize()
                || word != other
                || !sig.generic.is_empty()
                || name != "foundation::option::Option"
                || !indices.is_empty()
                || proofs.as_slice() != [5]
                || *a != ty(loc)
                || *n != ty(nat)
                || *al != ty(nat)
            {
                return None;
            }
            let size = int_model(st, *w, false, size);
            let align = int_model(st, *w, false, align);
            let and = mk::c(st, "And", &[]);
            let pow2 = mk::c(st, "foundation::mem::is_pow2", &[]);
            let needs = [positive(st, size), mk::app(st, pow2, align)];
            if pre.ty != ty(mk::apps(st, and, needs)) {
                return None;
            }
            // Each field sees only the preceding components. The proof
            // additionally sees the erased, non-discardable Fresh.
            let [a, n, al] = [3, 2, 1].map(|i| mk::bound(st, i));
            if !self.fresh(fresh, a, n, al) {
                return None;
            }
            let [a, n, al, p] = [4, 3, 2, 1].map(|i| mk::bound(st, i));
            let observed = self.byte_location(st, k, ptr, p)?;
            let aligned = mk::c(st, "foundation::mem::aligned", &[]);
            let layout = [eq(st, nat, n, size), eq(st, nat, al, align)];
            let location = [eq(st, loc, observed, a), mk::apps(st, aligned, [a, align])];
            let facts = [mk::apps(st, and, layout), mk::apps(st, and, location)];
            let facts = mk::apps(st, and, facts);
            let base = at_base(st, a, n);
            let goal = mk::apps(st, and, [facts, base]);
            return (*post == ty(goal)).then_some(());
        }
        let [(a, l), (n, s), (al, t)] = sig.generic.as_slice() else {
            return None;
        };
        if *l != ty(loc) || *s != ty(nat) || *t != ty(nat) {
            return None;
        }
        let (a, n, al) = (mk::var(st, a), mk::var(st, n), mk::var(st, al));
        let i = block_id(st, a);
        let (token, claim, clean) = match op {
            MemOp::ReturnSystem => {
                let [(p, (Mode::Val, ptr)), (_, (Mode::Val, f))] = sig.params.as_slice() else {
                    return None;
                };
                let [base] = sig.needs.as_slice() else {
                    return None;
                };
                let p = mk::var(st, p);
                let observed = self.byte_location(st, k, ptr, p)?;
                return (*result == Ty::unit()
                    && self.fresh(f, a, n, al)
                    && base.ty == ty(eq(st, loc, observed, a)))
                .then_some(());
            }
            MemOp::AdoptSystem => {
                let [(_, (Mode::Val, f))] = sig.params.as_slice() else {
                    return None;
                };
                let Ty::Tuple { elems, proofs } = result else {
                    return None;
                };
                let [token, claim] = elems.as_slice() else {
                    return None;
                };
                if !self.fresh(f, a, n, al) || !proofs.is_empty() || !sig.needs.is_empty() {
                    return None;
                }
                (token, claim, None)
            }
            MemOp::ReleaseSystem => {
                let [(_, (Mode::Val, token)), (_, (Mode::Val, claim))] = sig.params.as_slice()
                else {
                    return None;
                };
                let [pos, base, clean] = sig.needs.as_slice() else {
                    return None;
                };
                if !self.fresh(result, a, n, al)
                    || pos.ty != ty(positive(st, n))
                    || base.ty != ty(at_base(st, a, n))
                {
                    return None;
                }
                (token, claim, Some(&clean.ty))
            }
            _ => return None,
        };
        self.check_born(
            st,
            k,
            sig,
            Birth {
                token,
                token_id: i,
                claim,
                i,
                n,
                al,
                clean,
            },
        )
    }
}

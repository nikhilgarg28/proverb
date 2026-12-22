//! Replay a place law using only the Core program and its admitted logic.
use super::kernel::{Kernel, embed};
use super::place_frame::PlaceLayout;
use super::terms::{self, Terms, View, mk};
use super::{Impl, Intrinsic, LogicalTy, MemOp, Mode, Program, Tm, Ty};
use proverb_store::terms::Store;

enum Law {
    Access { cell: Tm, write: bool },
    Extent,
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

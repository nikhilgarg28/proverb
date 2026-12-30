//! Functions behind pointers whose type has proofs in its contract
//! (`fn.pointer`). Core takes the address of a function that has neither
//! `needs` nor `gives` (`core.check.fn-address`), so the pointer goes to a
//! function made here: its proofs are its last parameters and the last parts
//! of its result, and it only calls the one the program names.

use super::*;

/// The name of the function that a pointer to `path` calls.
fn name(path: &str) -> String {
    format!("$pointer {path}")
}

/// A function whose address a body takes, at a pointer type with proofs.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(super) struct Wanted {
    node: t::NodeId,
    /// whether it gives permissions beside its result
    permissions: bool,
}

/// Add to `p` the function behind each pointer to a function in `wanted`.
pub(super) fn declare(
    st: &mut Store,
    env: &Env,
    base: &c::Program,
    p: &mut c::Program,
    wanted: BTreeMap<String, Wanted>,
) -> R<()> {
    for (path, Wanted { node, permissions }) in wanted {
        let of = name(&path);
        if base.fns.iter().any(|(x, _)| *x == of) {
            continue;
        }
        let Some((_, sig)) = (p.fns.iter().chain(base.fns.iter())).find(|(x, _)| *x == path) else {
            return bug(node, "a pointer to a function without a signature");
        };
        let (sig, body) = forward(st, env, node, &path, &sig.clone(), permissions)?;
        p.fns.push((of.clone(), sig));
        p.bodies.push((of, body));
    }
    Ok(())
}

/// `t` with the first part of the variable `x` read as a variable of its
/// own, and that variable.
fn first_part(st: &mut Store, t: c::Tm, x: &str) -> (c::Tm, proverb_store::terms::Sym) {
    use c::terms::mk;
    let whole = mk::var(st, x);
    let first = mk::field(st, whole, "0");
    let name = "$first";
    let part = mk::var(st, name);
    let t = c::Tm::from(st.rewrite(
        t.0,
        &|i| !i.has_var(),
        &mut |_, n| (n == first.0).then_some(part.0),
        &mut Default::default(),
    ));
    (t, st.sym(name))
}

/// The signature without a contract and the body that calls `path`. Whether
/// `path` gives `permissions` beside its result, the caller knows.
fn forward(
    st: &mut Store,
    env: &Env,
    node: t::NodeId,
    path: &str,
    sig: &c::FnSig,
    permissions: bool,
) -> R<(c::FnSig, c::Stmt)> {
    use c::TmTree as Term;
    let c::FnResult::Owned { ty: ret } = &sig.ret else {
        return unsupported(node, "a pointer to a function that returns places");
    };
    if sig.results > 0 {
        return unsupported(node, "a pointer to a function with a logical result");
    }
    let read = |p: c::Place, ty: &c::Ty| match env.copy(&sig.type_params, ty) {
        true => c::Operand::Copy { p },
        false => c::Operand::Move { p },
    };
    let local = |x: &str| c::Place::Loc { x: x.to_owned() };
    let args = (sig.params.iter())
        .map(|(x, (mode, ty))| match mode {
            c::Mode::Val => c::Arg::Val {
                o: read(local(x), ty),
            },
            c::Mode::Shr => c::Arg::Shr { p: local(x) },
            c::Mode::Mut => c::Arg::Mut { p: local(x) },
        })
        .collect();
    let mut params = sig.params.clone();
    let mut largs = vec![];
    for (i, q) in sig.needs.iter().enumerate() {
        params.push((
            q.name.clone(),
            (
                c::Mode::Val,
                c::Ty::Logical {
                    ty: q.ty.clone(),
                    form: c::Form::Plain,
                },
            ),
        ));
        largs.push(c::LArg::Term {
            t: c::tree::id(
                st,
                &Term::Now {
                    id: i as u32,
                    x: q.name.clone(),
                },
            ),
        });
    }

    // the permissions of `gives` are parts of the result already
    let parts = match ret {
        c::Ty::Tuple { elems, .. } if permissions => elems.clone(),
        _ => vec![ret.clone()].into(),
    };
    let result = "$returned";
    let part = |i: usize| match permissions {
        true => c::Place::Field {
            p: Box::new(local(result)),
            f: i.to_string(),
        },
        false => local(result),
    };
    let mut elems = parts.to_vec();
    let mut binds = vec![];
    let mut logical = vec![];
    for (_, entry) in &sig.gives {
        let c::LogicalTy::Ty { r#type } = entry else {
            return unsupported(node, "a pointer to a function that gives this entry");
        };
        // a part mentions the ones before it as bound variables
        // (`types.tuple.dependent`); here that is the result alone
        let depth = elems.len() as u32 - 1;
        let (prop, of) = match permissions {
            true => first_part(st, *r#type, &sig.result),
            false => (*r#type, st.sym(&sig.result)),
        };
        elems.push(c::Ty::Logical {
            ty: c::LogicalTy::Ty {
                r#type: c::terms::bind_names(st, prop, &[(of, depth)], 0),
            },
            form: c::Form::Plain,
        });
        let given = format!("$given {}", binds.len());
        logical.push(c::tree::id(st, &Term::Var { x: given.clone() }));
        binds.push(given);
    }

    let call = c::RVal::Call {
        f: restate::own_call(st, path, sig),
        args,
        binds,
        apart: vec![],
        largs,
    };
    let var = |x: &str, ty: &c::Ty, r: c::RVal, rest: c::Stmt| c::Stmt::Var {
        x: x.into(),
        ty: ty.clone(),
        rest: Box::new(c::Stmt::Assign {
            p: local(x),
            r,
            rest: Box::new(rest),
        }),
    };
    let done = |x: &str, ty: &c::Ty| c::Stmt::Ret {
        o: read(local(x), ty),
        gives: vec![],
    };
    let (ty, rest) = if logical.is_empty() {
        (ret.clone(), done(result, ret))
    } else {
        let proofs = (parts.len()..elems.len()).collect::<Vec<_>>().into();
        let whole = c::Ty::Tuple {
            elems: elems.into(),
            proofs,
        };
        let operands = (parts.iter().enumerate())
            .map(|(i, ty)| read(part(i), ty))
            .collect();
        let tuple = c::RVal::Tuple {
            elems: operands,
            ty: Some(whole.clone()),
            logical,
        };
        let rest = var("$whole", &whole, tuple, done("$whole", &whole));
        // its parts are moved one by one
        let rest = match permissions {
            true => c::Stmt::Unpack {
                p: local(result),
                rest: Box::new(rest),
            },
            false => rest,
        };
        (whole, rest)
    };
    let body = var(result, ret, call, rest);
    let sig = c::FnSig {
        params,
        needs: vec![],
        gives: vec![],
        ret: c::FnResult::Owned { ty },
        ..sig.clone()
    };
    Ok((sig, body))
}

impl Body<'_> {
    /// Whether a value of the pointer type `ty` goes through the function
    /// that [`declare`] makes.
    pub(super) fn proof_pointer(&self, ty: t::TyId) -> bool {
        matches!(self.tys.d.ty(ty), t::Ty::FnPtr { .. }) && self.tys.has_proof(ty)
    }

    /// The function whose address a pointer to `g` has.
    pub(super) fn behind_pointer(&mut self, e: &t::Expr, g: String) -> String {
        let made = name(&g);
        let permissions = matches!(self.tys.d.ty(e.ty), t::Ty::FnPtr { gives, .. }
            if gives.iter().any(|&ty| !self.tys.has_proof(ty)));
        self.pointers.entry(g).or_insert(Wanted {
            node: e.node,
            permissions,
        });
        made
    }

    /// Whether `ty` is a pointer type with a proof that no written type states
    /// here: the value it is of has the whole type.
    pub(super) fn unwritten_pointer(&self, ty: t::TyId) -> bool {
        let d = self.tys.d;
        let hole = |ty: t::TyId| matches!(d.ty(ty), t::Ty::Proof(p) if matches!(d.term(*p).kind, t::ExprKind::Hole));
        matches!(d.ty(ty), t::Ty::FnPtr { needs, gives, .. }
            if (needs.iter().map(|(_, ty)| ty).chain(gives)).any(|&ty| hole(ty)))
    }

    /// The Core parameters and result of the pointer `f`, whose type states
    /// the proofs that a call takes and gives.
    fn pointer_parts(&mut self, f: &t::Expr) -> R<(Vec<c::Ty>, c::Ty)> {
        match self.ty(f)? {
            c::Ty::FnPtr { params, ret, .. } => Ok((params.to_vec(), *ret)),
            _ => bug(f.node, "a call through what is not a pointer"),
        }
    }

    /// The proofs a call through the pointer `f` passes, after its other
    /// arguments.
    pub(super) fn pointer_proofs(&mut self, f: &t::Expr, needs: &[t::Entry]) -> R<Vec<c::Arg>> {
        let proofs: Vec<t::Entry> = (needs.iter())
            .filter(|e| matches!(e, t::Entry::Given(_) | t::Entry::Hole))
            .cloned()
            .collect();
        if proofs.is_empty() {
            return Ok(vec![]);
        }
        let (params, _) = self.pointer_parts(f)?;
        let terms = self.entries(f.node, &proofs, false)?;
        let mut out = vec![];
        for (c::LArg::Term { t }, ty) in terms.iter().zip(&params[params.len() - proofs.len()..]) {
            // a proof is no operand by itself, but a part of a tuple is
            let one = c::Ty::Tuple {
                elems: vec![ty.clone()].into(),
                proofs: vec![0].into(),
            };
            let x = self.temp(one.clone());
            let whole = c::Place::Loc { x };
            let tuple = c::RVal::Tuple {
                elems: vec![],
                ty: Some(one),
                logical: vec![*t],
            };
            self.write_at(f.node, whole.clone(), tuple);
            out.push(c::Arg::Val {
                o: c::Operand::Copy {
                    p: c::Place::Field {
                        p: Box::new(whole),
                        f: "0".into(),
                    },
                },
            });
        }
        Ok(out)
    }

    /// What a call through the pointer `f` gives, bound to `outputs`, and
    /// its result ([`Self::split_value_gives`]).
    pub(super) fn pointer_outputs(
        &mut self,
        e: &t::Expr,
        f: &t::Expr,
        call: c::RVal,
        outputs: &[&t::Give],
    ) -> R<c::RVal> {
        let (proofs, values): (Vec<&t::Give>, Vec<&t::Give>) =
            (outputs.iter()).partition(|g| self.tys.has_proof(g.ty));
        if proofs.is_empty() {
            return self.split_value_gives(e, call, &values);
        }
        let (_, ret) = self.pointer_parts(f)?;
        self.split_gives(e, call, ret, &values, &proofs)
    }
}

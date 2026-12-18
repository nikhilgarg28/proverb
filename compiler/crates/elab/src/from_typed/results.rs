//! The source result has one checked output, on its own or paired with
//! one runtime value. Core returns the runtime component directly and
//! binds the checked output after the written gives. Keep source positions
//! until both the expression and the receiving pattern have been read.

use super::*;

/// What a call's checked result is bound to: a local of the source, or
/// a name of its own for a call returned as the caller's checked result.
pub(super) enum Output {
    Local(t::LocalId),
    Fresh(String),
}

#[derive(Clone, Copy)]
pub(super) struct Split {
    pub output: t::TyId,
    pub data: Option<(usize, t::TyId)>,
}

impl Split {
    pub(super) fn runtime_type(
        &self,
        tys: &Types<'_>,
        st: &mut Store,
        node: t::NodeId,
    ) -> R<c::Ty> {
        match self.data {
            Some((_, ty)) => tys.ty(st, node, ty),
            None => Ok(c::Ty::Tuple { elems: vec![] }),
        }
    }

    fn parts<'a, T>(&self, node: t::NodeId, parts: &'a [T]) -> R<(&'a T, &'a T)> {
        match (parts, self.data) {
            ([runtime, output], Some((0, _))) | ([output, runtime], Some((1, _))) => {
                Ok((runtime, output))
            }
            _ => unsupported(node, "a checked result with a different shape"),
        }
    }
}

impl Types<'_> {
    /// How many logical results the function `e` calls begins its result
    /// with (`types.tuple.dependent`).
    pub(super) fn call_results(&self, e: &t::Expr) -> usize {
        match &e.kind {
            t::ExprKind::Call { callee, .. } => self.gives_count(&self.path(callee.item)).results,
            _ => 0,
        }
    }

    pub(super) fn split_result(&self, f: &t::FnDecl) -> Option<Split> {
        if f.attrs.erased || f.ret_mode != t::Mode::Val {
            return None;
        }
        // a proof alone (`-> @(C::valid(old))`): nothing at run time
        if contracts::indexed(self.env, self.d, f.ret) || t::is_evidence(&self.d.tys, f.ret) {
            return Some(Split {
                output: f.ret,
                data: None,
            });
        }
        self.split_pair(f.ret)
    }

    pub(super) fn split_pair(&self, ty: t::TyId) -> Option<Split> {
        let t::Ty::Tuple(parts) = self.d.ty(ty) else {
            return None;
        };
        let &[a, b] = parts.as_slice() else {
            return None;
        };
        let erased = |ty| t::is_evidence(&self.d.tys, ty) || self.is_permission(ty);
        match (erased(a), erased(b)) {
            (true, false) => Some(Split {
                output: a,
                data: Some((1, b)),
            }),
            (false, true) => Some(Split {
                output: b,
                data: Some((0, a)),
            }),
            _ => None,
        }
    }
}

impl Body<'_> {
    /// The run-time component's type of a split result, in the body.
    fn split_type(&mut self, layout: Split, node: t::NodeId) -> R<c::Ty> {
        match layout.data {
            Some((_, ty)) => self.body_ty(node, ty),
            None => Ok(c::Ty::Tuple { elems: vec![] }),
        }
    }

    pub(super) fn return_split(&mut self, layout: Split, e: &t::Expr) -> R<()> {
        let (runtime, checked) = match &e.kind {
            t::ExprKind::Tuple(parts) => {
                let (data, checked) = layout.parts(e.node, parts)?;
                if matches!(layout.data, Some((1, _))) && data.may_emit() {
                    return unsupported(data.node, "an effectful value following a checked result");
                }
                (Some(data), checked)
            }
            _ if layout.data.is_none() => (None, e),
            _ => return unsupported(e.node, "a checked result returned without destructuring"),
        };
        let operand = match runtime {
            Some(data) => self.operand(data)?,
            None => c::Operand::Const { c: c::Const::Unit },
        };
        if self.ended() {
            return Ok(());
        }
        // Reserve the explicit output before matching any implicit gives.
        let output = if self.tys.is_step_call(checked) {
            let mut outputs = self.emit_step(checked, vec![None])?;
            let Some(output @ c::LArg::Perm { .. }) = outputs.pop() else {
                return unsupported(checked.node, "a permission step without an owned result");
            };
            output
        } else if t::is_evidence(&self.tys.d.tys, layout.output)
            && matches!(checked.kind, t::ExprKind::Call { .. })
            && checked.role == t::Role::Runtime
        {
            // a call's proof returned as the caller's: bound by the call
            let name = self.fresh("result");
            let r = self.rval_with_result(checked, Some(Output::Fresh(name.clone())))?;
            if self.ended() {
                return Ok(());
            }
            let x = self.temp(c::Ty::Tuple { elems: vec![] });
            self.write_at(checked.node, c::Place::Loc { x }, r);
            c::LArg::Term {
                t: self.id(&c::TmTree::Var { x: name }),
            }
        } else if t::is_evidence(&self.tys.d.tys, layout.output) {
            c::LArg::Term {
                t: self.logic_id(checked)?,
            }
        } else {
            let Some(local) = steps::read_local(checked) else {
                return unsupported(checked.node, "a computed permission result");
            };
            let entry = t::Entry::Perm {
                ty: layout.output,
                explicit: Some(local),
                mode: t::Mode::Val,
            };
            // The result is checked at the signature's type: an index
            // naming a parameter, as `stake` in `Deed<R>(place, stake)`,
            // is the parameter's model at entry there.
            let exact: Vec<_> = self.returned.clone().map(|a| (0, a)).into_iter().collect();
            self.entries(checked.node, &[entry], &exact)?.remove(0)
        };
        let ty = self.split_type(layout, e.node)?;
        self.ret(operand, Some(ty), Some(output))
    }

    pub(super) fn bind_split(&mut self, layout: Split, pat: &t::Pat, e: &t::Expr) -> R<()> {
        let t::PatKind::Tuple(parts) = &pat.kind else {
            return unsupported(pat.node, "a checked pair bound as one value");
        };
        let (data, checked) = layout.parts(pat.node, parts)?;
        let binding = |p: &t::Pat| match p.kind {
            t::PatKind::Bind {
                local,
                mode: t::BindMode::ByValue,
                sub: None,
            } => Ok(local),
            _ => unsupported(p.node, "a checked pair without two bindings"),
        };
        let x = self.local(binding(data)?);
        let ty = self.split_type(layout, pat.node)?;
        let output = binding(checked)?;
        let r = self.rval_with_result(e, Some(Output::Local(output)))?;
        if !self.ended() {
            self.declare(x.clone(), ty);
            self.write_at(e.node, c::Place::Loc { x }, r);
            self.check_proof_binding(output)?;
        }
        Ok(())
    }

    /// `let (a, .., r) = f(..)` where `f`'s result begins with logical
    /// results that later parts name (`types.tuple.dependent`): the call
    /// binds those to the pattern's first names, as logical locals, and
    /// the rest of the pattern receives its run-time result.
    pub(super) fn bind_results(&mut self, pat: &t::Pat, e: &t::Expr) -> R<()> {
        let k = self.tys.call_results(e);
        let t::PatKind::Tuple(parts) = &pat.kind else {
            return unsupported(pat.node, "a dependent result bound as one value");
        };
        if parts.len() <= k {
            return unsupported(pat.node, "a dependent result without its run-time part");
        }
        let binding = |p: &t::Pat| match p.kind {
            t::PatKind::Bind {
                local,
                mode: t::BindMode::ByValue,
                sub: None,
            } => Ok(local),
            _ => unsupported(p.node, "a logical result bound to a pattern"),
        };
        self.call_results = parts[..k].iter().map(binding).collect::<R<_>>()?;
        let rest = &parts[k..];
        let [part] = rest else {
            return unsupported(pat.node, "a dependent result with several run-time parts");
        };
        let local = match part.kind {
            t::PatKind::Bind {
                local,
                mode: t::BindMode::ByValue,
                sub: None,
            } => local,
            _ => {
                return unsupported(
                    part.node,
                    "a dependent result's run-time part bound to a pattern",
                );
            }
        };
        if t::is_evidence(&self.tys.d.tys, part.ty) {
            return self.bind_output(local, e);
        }
        let x = self.local(local);
        let ty = self.body_ty(part.node, part.ty)?;
        let r = self.rval_with_result(e, None)?;
        if !self.ended() {
            self.declare(x.clone(), ty);
            self.write_at(e.node, c::Place::Loc { x }, r);
        }
        Ok(())
    }

    /// Return `e`, a tuple whose first parts are this function's logical
    /// results (`types.tuple.dependent`): their terms are given first, and
    /// the rest is the returned value (`core.check.logical-results`).
    pub(super) fn return_results(&mut self, e: &t::Expr) -> R<()> {
        let k = self.leading_results;
        let t::ExprKind::Tuple(parts) = &e.kind else {
            return unsupported(e.node, "a dependent result returned without its parts");
        };
        let [rest] = &parts[k.min(parts.len())..] else {
            return unsupported(e.node, "a dependent result with several run-time parts");
        };
        let mut terms = Vec::with_capacity(k);
        for p in &parts[..k] {
            terms.push(c::LArg::Term {
                t: self.logic_id(p)?,
            });
        }
        let o = self.operand(rest)?;
        if self.ended() {
            return Ok(());
        }
        let ty = self.ty(rest)?;
        self.result_terms = terms;
        self.ret(o, Some(ty), None)
    }

    /// `let h = f(..)` where `f` returns a proof alone: the call's
    /// checked output is `h`, and its run-time result is `()`.
    pub(super) fn bind_output(&mut self, local: t::LocalId, e: &t::Expr) -> R<()> {
        let r = self.rval_with_result(e, Some(Output::Local(local)))?;
        if !self.ended() {
            let x = self.temp(c::Ty::Tuple { elems: vec![] });
            self.write_at(e.node, c::Place::Loc { x }, r);
            self.check_proof_binding(local)?;
        }
        Ok(())
    }

    // A call binds the proof at its instantiated type. A written
    // proposition is a further obligation, never an assumption.
    pub(super) fn check_proof_binding(&mut self, local: t::LocalId) -> R<()> {
        if let t::Ty::Proof(p) = self.tys.d.ty(self.f_local_ty(local))
            && !matches!(self.tys.d.term(*p).kind, t::ExprKind::Hole)
        {
            let prop = self.declared_prop(local)?;
            let proof = c::TmTree::Var {
                x: self.local(local),
            };
            let x = self.fresh("annotation");
            self.let_fact(x, &prop, &proof);
        }
        Ok(())
    }

    pub(super) fn bind_checked_output(
        &mut self,
        node: t::NodeId,
        result: Option<Output>,
        entry: Option<c::LogicalTy>,
        binds: &mut Vec<String>,
    ) -> R<()> {
        let local = match result {
            None if entry.is_some() => return unsupported(node, "an unbound permission result"),
            None => return Ok(()),
            Some(Output::Fresh(_)) if entry.is_some() => {
                return unsupported(node, "a returned permission result");
            }
            Some(Output::Fresh(name)) => {
                binds.push(name);
                return Ok(());
            }
            Some(Output::Local(local)) => local,
        };
        let name = self.local(local);
        let binding = &self.locals[local.0 as usize];
        if t::is_evidence(&self.tys.d.tys, binding.ty) && entry.is_none() {
            self.contract.push(local);
        } else {
            let Some(entry) = entry else {
                return unsupported(node, "a call with no known permission result");
            };
            self.tys.check_permission_binding(
                self.st,
                binding,
                &entry,
                &mut logic::Scope::new(&self.contract, &[], &self.names),
            )?;
            self.seg.flow.perms.push(PermissionInput::owned(
                local,
                name.clone(),
                binding.ty,
                entry,
                self.level,
            ));
        }
        binds.push(name);
        Ok(())
    }
}

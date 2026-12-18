//! The source result has one checked output, on its own or in a tuple
//! with run-time values. Core returns the run-time component, one value or
//! the tuple of several, directly and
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
    /// The checked part's type.
    pub output: t::TyId,
    /// For a tuple result, the tuple's type and the checked part's
    /// position in it. None for a proof alone.
    pub tuple: Option<(t::TyId, usize)>,
}

impl Split {
    /// The run-time parts, each with its position in the tuple.
    fn data(&self, tys: &[t::Ty]) -> Vec<(usize, t::TyId)> {
        let Some((tuple, at)) = self.tuple else {
            return vec![];
        };
        let t::Ty::Tuple(parts) = &tys[tuple.0 as usize] else {
            return vec![];
        };
        parts
            .iter()
            .copied()
            .enumerate()
            .filter(|(i, _)| *i != at)
            .collect()
    }

    /// The position of a run-time part among the run-time parts, and
    /// whether it is the only one, for the tuple part `i`; None for the
    /// checked part.
    pub(super) fn data_slot(&self, tys: &[t::Ty], i: usize) -> Option<(usize, bool)> {
        let data = self.data(tys);
        let slot = data.iter().position(|(j, _)| *j == i)?;
        Some((slot, data.len() == 1))
    }

    pub(super) fn runtime_type(
        &self,
        tys: &Types<'_>,
        st: &mut Store,
        node: t::NodeId,
    ) -> R<c::Ty> {
        let data = self.data(&tys.d.tys);
        Ok(match data.as_slice() {
            [] => c::Ty::unit(),
            [(_, ty)] => tys.ty(st, node, *ty)?,
            _ => c::Ty::tuple(
                data.iter()
                    .map(|(_, ty)| tys.ty(st, node, *ty))
                    .collect::<R<_>>()?,
            ),
        })
    }

    /// The run-time parts of a written tuple, each with its position, and
    /// its checked part.
    #[allow(clippy::type_complexity)]
    fn parts<'a, T>(&self, node: t::NodeId, parts: &'a [T]) -> R<(Vec<(usize, &'a T)>, &'a T)> {
        match self.tuple {
            Some((_, at)) if at < parts.len() => Ok((
                parts.iter().enumerate().filter(|(i, _)| *i != at).collect(),
                &parts[at],
            )),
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
        if t::is_evidence(&self.d.tys, f.ret) {
            return Some(Split {
                output: f.ret,
                tuple: None,
            });
        }
        self.split_tuple(f.ret)
    }

    /// A tuple with one checked part, a proof, among
    /// run-time parts.
    pub(super) fn split_tuple(&self, ty: t::TyId) -> Option<Split> {
        let t::Ty::Tuple(parts) = self.d.ty(ty) else {
            return None;
        };
        let erased = |ty| t::is_evidence(&self.d.tys, ty);
        let mut checked = parts.iter().enumerate().filter(|(_, p)| erased(**p));
        let (at, &output) = checked.next()?;
        if checked.next().is_some() || parts.len() < 2 {
            return None;
        }
        Some(Split {
            output,
            tuple: Some((ty, at)),
        })
    }
}

impl Body<'_> {
    /// The run-time component's type of a split result, in the body.
    fn split_type(&mut self, layout: Split, node: t::NodeId) -> R<c::Ty> {
        let data = layout.data(&self.tys.d.tys);
        Ok(match data.as_slice() {
            [] => c::Ty::unit(),
            [(_, ty)] => self.body_ty(node, *ty)?,
            _ => c::Ty::tuple(
                data.iter()
                    .map(|(_, ty)| self.body_ty(node, *ty))
                    .collect::<R<_>>()?,
            ),
        })
    }

    pub(super) fn return_split(&mut self, layout: Split, e: &t::Expr) -> R<()> {
        // the function's logical results come first (`types.tuple.dependent`)
        let k = self.leading_results;
        // a call with the same result: its parts, as the call binds them
        if (k > 0 || layout.tuple.is_some())
            && matches!(e.kind, t::ExprKind::Call { .. })
            && t::is_evidence(&self.tys.d.tys, layout.output)
        {
            let name = self.fresh("result");
            let r = self.rval_with_result(e, Some(Output::Fresh(name.clone())))?;
            if self.ended() {
                return Ok(());
            }
            let results = mem::take(&mut self.fresh_results);
            if results.len() != k {
                return unsupported(e.node, "a call returned with other logical results");
            }
            // the result's type names this function's logical results:
            // here, the call's
            let own: Vec<String> = match &self.tys.d.kind {
                t::DeclKind::Fn(f) => f.logical_results.iter().map(|l| self.local(*l)).collect(),
                _ => vec![],
            };
            let mut named = vec![];
            for (a, b) in own.into_iter().zip(&results) {
                named.push((a, self.id(&c::TmTree::Var { x: b.clone() })));
            }
            self.result_terms = results
                .into_iter()
                .map(|x| c::LArg::Term {
                    t: self.id(&c::TmTree::Var { x }),
                })
                .collect();
            let ty = self.split_type(layout, e.node)?.subst(self.st, &[], &named);
            let x = self.temp(ty.clone());
            self.write_at(e.node, c::Place::Loc { x: x.clone() }, r);
            let output = c::LArg::Term {
                t: self.id(&c::TmTree::Var { x: name }),
            };
            let o = c::Operand::Move {
                p: c::Place::Loc { x },
            };
            return self.ret(o, Some(ty), Some(output));
        }
        let rest = match &e.kind {
            t::ExprKind::Tuple(parts) if k > 0 && parts.len() > k => {
                let mut terms = Vec::with_capacity(k);
                for p in &parts[..k] {
                    terms.push(c::LArg::Term {
                        t: self.logic_id(p)?,
                    });
                }
                self.result_terms = terms;
                Some(&parts[k..])
            }
            _ if k > 0 => {
                return unsupported(e.node, "a dependent result returned without its parts");
            }
            t::ExprKind::Tuple(parts) => Some(&parts[..]),
            _ => None,
        };
        let (runtime, checked) = match rest {
            Some([only]) if layout.tuple.is_none() => (vec![], only),
            Some(parts) => {
                let (data, checked) = layout.parts(e.node, parts)?;
                let at = layout.tuple.map_or(0, |(_, at)| at);
                if let Some((_, late)) = data.iter().find(|(i, d)| *i > at && d.may_emit()) {
                    return unsupported(late.node, "an effectful value following a checked result");
                }
                (data, checked)
            }
            _ if layout.tuple.is_none() => (vec![], e),
            _ => return unsupported(e.node, "a checked result returned without destructuring"),
        };
        let operand = match runtime.as_slice() {
            [] => c::Operand::Const { c: c::Const::Unit },
            [(_, data)] => self.operand(data)?,
            _ => {
                let mut elems = vec![];
                for (_, d) in &runtime {
                    elems.push(self.operand(d)?);
                }
                if self.ended() {
                    return Ok(());
                }
                let ty = self.split_type(layout, e.node)?;
                let ty = self.at_given_results(ty);
                let x = self.temp(ty);
                self.write_at(
                    e.node,
                    c::Place::Loc { x: x.clone() },
                    c::RVal::Tuple {
                        elems,
                        ty: None,
                        logical: vec![],
                    },
                );
                self.seg.flow.whole.remove(&x);
                c::Operand::Move {
                    p: c::Place::Loc { x },
                }
            }
        };
        if self.ended() {
            return Ok(());
        }
        // Reserve the explicit output before matching any implicit gives.
        let output = if t::is_evidence(&self.tys.d.tys, layout.output)
            && matches!(checked.kind, t::ExprKind::Call { .. })
            && checked.role == t::Role::Runtime
        {
            // a call's proof returned as the caller's: bound by the call
            let name = self.fresh("result");
            let r = self.rval_with_result(checked, Some(Output::Fresh(name.clone())))?;
            if self.ended() {
                return Ok(());
            }
            let x = self.temp(c::Ty::unit());
            self.write_at(checked.node, c::Place::Loc { x }, r);
            c::LArg::Term {
                t: self.id(&c::TmTree::Var { x: name }),
            }
        } else {
            c::LArg::Term {
                t: self.logic_id(checked)?,
            }
        };
        let ty = self.split_type(layout, e.node)?;
        let ty = self.at_given_results(ty);
        self.ret(operand, Some(ty), Some(output))
    }

    /// `ty`, a type of the function's result that names its logical
    /// results, at the terms the return gives for them
    /// (`types.tuple.dependent`, `core.check.call`).
    fn at_given_results(&mut self, ty: c::Ty) -> c::Ty {
        let given: Vec<(String, c::Tm)> = self
            .logical_results
            .clone()
            .into_iter()
            .zip(self.result_terms.clone())
            .map(|(x, c::LArg::Term { t })| (self.local(x), t))
            .collect();
        ty.subst(self.st, &[], &given)
    }

    pub(super) fn bind_split(&mut self, layout: Split, pat: &t::Pat, e: &t::Expr) -> R<()> {
        let t::PatKind::Tuple(parts) = &pat.kind else {
            return unsupported(pat.node, "a checked pair bound as one value");
        };
        let (data, checked) = layout.parts(pat.node, parts)?;
        let data: Vec<&t::Pat> = data.into_iter().map(|(_, p)| p).collect();
        self.bind_parts(pat.node, &data, checked, e)
    }

    /// Bind a call's result: its run-time parts to `data`, as one value or
    /// as the parts of the tuple Core returns, and its checked part to
    /// `checked`.
    fn bind_parts(
        &mut self,
        node: t::NodeId,
        data: &[&t::Pat],
        checked: &t::Pat,
        e: &t::Expr,
    ) -> R<()> {
        let binding = |p: &t::Pat| match p.kind {
            t::PatKind::Bind {
                local,
                mode: t::BindMode::ByValue,
                sub: None,
            } => Ok(local),
            _ => unsupported(p.node, "a checked result part bound to a pattern"),
        };
        let locals = data.iter().map(|p| binding(p)).collect::<R<Vec<_>>>()?;
        let mut tys = vec![];
        for p in data {
            tys.push(self.body_ty(p.node, p.ty)?);
        }
        let output = binding(checked)?;
        let r = self.rval_with_result(e, Some(Output::Local(output)))?;
        if self.ended() {
            return Ok(());
        }
        match (&locals[..], &tys[..]) {
            ([], _) => {
                let x = self.temp(c::Ty::unit());
                self.write_at(e.node, c::Place::Loc { x }, r);
            }
            ([local], [ty]) => {
                let x = self.local(*local);
                self.declare(x.clone(), ty.clone());
                self.write_at(e.node, c::Place::Loc { x }, r);
            }
            _ => {
                // several run-time parts: the call's tuple, then each part
                let whole = self.temp(c::Ty::tuple(tys.clone()));
                self.write_at(e.node, c::Place::Loc { x: whole.clone() }, r);
                for (j, (local, ty)) in locals.iter().zip(tys).enumerate() {
                    let x = self.local(*local);
                    let p = c::Place::Field {
                        p: Box::new(c::Place::Loc { x: whole.clone() }),
                        f: j.to_string(),
                    };
                    let o = self.take_part(node, p, &ty)?;
                    self.declare(x.clone(), ty);
                    self.write_at(e.node, c::Place::Loc { x }, c::RVal::Use { o });
                }
            }
        }
        self.check_proof_binding(output)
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
            // run-time parts and one proof about them
            let mut proofs = rest
                .iter()
                .filter(|p| t::is_evidence(&self.tys.d.tys, p.ty));
            let (Some(checked), None) = (proofs.next(), proofs.next()) else {
                return unsupported(pat.node, "a dependent result with several run-time parts");
            };
            let data: Vec<&t::Pat> = rest.iter().filter(|p| !std::ptr::eq(*p, checked)).collect();
            return self.bind_parts(pat.node, &data, checked, e);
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
        // a call with the same result: its logical results are this
        // function's, as the call binds them
        if let t::ExprKind::Call { .. } = &e.kind
            && let Some(ret) = self.ret_ty.clone()
        {
            let r = self.rval(e)?;
            if self.ended() {
                return Ok(());
            }
            let results = mem::take(&mut self.fresh_results);
            if results.len() != k {
                return unsupported(e.node, "a call returned with other logical results");
            }
            self.result_terms = results
                .into_iter()
                .map(|x| c::LArg::Term {
                    t: self.id(&c::TmTree::Var { x }),
                })
                .collect();
            let ty = self.at_given_results(ret);
            let x = self.temp(ty.clone());
            self.write_at(e.node, c::Place::Loc { x: x.clone() }, r);
            let o = if self.copy(&ty) {
                c::Operand::Copy {
                    p: c::Place::Loc { x },
                }
            } else {
                self.seg.flow.whole.remove(&x);
                c::Operand::Move {
                    p: c::Place::Loc { x },
                }
            };
            return self.ret(o, Some(ty), None);
        }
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
        // the run-time part's type names the logical results, which are
        // the terms given for them here
        self.result_terms = terms;
        let ty = self.ty(rest)?;
        let ty = self.at_given_results(ty);
        let outer = std::mem::replace(&mut self.placed, Some((rest.node, ty.clone())));
        let o = self.operand(rest);
        self.placed = outer;
        let o = o?;
        if self.ended() {
            return Ok(());
        }
        self.ret(o, Some(ty), None)
    }

    /// `let h = f(..)` where `f` returns a proof alone: the call's
    /// checked output is `h`, and its run-time result is `()`.
    pub(super) fn bind_output(&mut self, local: t::LocalId, e: &t::Expr) -> R<()> {
        let r = self.rval_with_result(e, Some(Output::Local(local)))?;
        if !self.ended() {
            let x = self.temp(c::Ty::unit());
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
        binds: &mut Vec<String>,
    ) -> R<()> {
        let local = match result {
            None => return Ok(()),
            Some(Output::Fresh(name)) => {
                binds.push(name);
                return Ok(());
            }
            Some(Output::Local(local)) => local,
        };
        if !t::is_evidence(&self.tys.d.tys, self.locals[local.0 as usize].ty) {
            return unsupported(node, "a call's checked result bound to a value");
        }
        binds.push(self.local(local));
        self.contract.push(local);
        Ok(())
    }
}

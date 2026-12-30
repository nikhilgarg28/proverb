//! The source result has one checked output, on its own or in a tuple
//! with run-time values. Core returns the run-time component, one value or
//! the tuple of several, directly and
//! binds the checked output after the written gives. Keep source positions
//! until both the expression and the receiving pattern have been read.

use super::used_params::Used;
use super::*;
use proverb_core::chapter13::kernel as k;

/// What a call's checked result is bound to: a local of the source, or
/// a name of its own for a call returned as the caller's checked result.
pub(super) enum Output {
    Local(t::LocalId),
    Fresh(String),
}

/// A function's whole result when it begins with logical results
/// (`types.tuple.dependent`): the dependent tuple of the logical results,
/// in order, then the result's parts, with the names a call substitutes.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ResultTuple {
    /// the type parameters', then the logical generic parameters', Core
    /// names, in the order a call's target gives them
    pub types: Vec<String>,
    /// each type parameter's bounds, by trait path, in declaration order
    pub bounds: Vec<Vec<String>>,
    pub generic: Vec<String>,
    /// the run-time parameters' Core names, in the order of the arguments
    pub params: Vec<String>,
    /// the tuple's type, each component naming the earlier ones by position
    pub whole: c::Ty,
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

    /// Whether the logical results of the function `e` calls are its whole
    /// result.
    pub(super) fn only_results(&self, e: &t::Expr) -> bool {
        match &e.kind {
            t::ExprKind::Call { callee, .. } => {
                self.gives_count(&self.path(callee.item)).only_results
            }
            _ => false,
        }
    }

    /// The terms a call of a generic function gives its type parameters'
    /// logical variables (`Kernel.typeTerms` with models): each one's
    /// snapshot type, model type, model function and layout, and for each
    /// bound whose trait has logical members, the witness that meets it. An
    /// associated type is not given: a type that names one is not built
    /// here.
    ///
    /// The type parameters are `names`, with the traits of their `bounds`;
    /// the call gives them `types`, and `impls` meets the bounds in order.
    pub(super) fn type_values<'i>(
        &self,
        node: t::NodeId,
        (names, bounds): (&[String], &[Vec<String>]),
        types: &[t::TyId],
        impls: impl IntoIterator<Item = &'i t::ImplRef>,
    ) -> R<Vec<(String, c::TmTree)>> {
        if names.len() != types.len() || bounds.len() != names.len() {
            return unsupported(node, "a generic call with a dependent result");
        }
        let mut out = vec![];
        let mut impls = impls.into_iter();
        for ((a, bounds), &u) in names.iter().zip(bounds).zip(types) {
            let terms = self.arg_terms(node, u, Used::All)?;
            match self.d.ty(u) {
                t::Ty::Const(_) => out.extend(super::logic::const_vars(a).into_iter().zip(terms)),
                _ => out.extend(super::logic::type_vars(a).into_iter().zip(terms)),
            }
            for (pos, tr) in bounds.iter().enumerate() {
                let index = bounds[..pos].iter().filter(|i| *i == tr).count();
                let Some(imp) = impls.next() else {
                    return unsupported(node, "a generic call with a dependent result");
                };
                if !self.env.interfaces.contains_key(tr) {
                    continue;
                }
                let slot = k::slot_trait(&self.core_name(tr), index);
                let w = match imp {
                    t::ImplRef::Impl {
                        path, args, impls, ..
                    } => {
                        let path = self.d.path_of(*path);
                        // the witness's type names the trait's associated
                        // types, which this implementation gives
                        for (n, _) in self.env.assoc_terms.get(path).into_iter().flatten() {
                            let x = k::assoc_name(a, &slot, n);
                            let terms =
                                self.assoc_terms_selected(node, path, u, args, impls, None, n)?;
                            out.extend(super::logic::type_vars(&x).into_iter().zip(terms));
                        }
                        self.witness_selected(node, path, &[u], args, impls, None)?
                            .0
                    }
                    t::ImplRef::Bound(by, ty) if self.d.path_of(by.r#trait) == tr.as_str() => {
                        self.bound_witness(node, by, *ty, None)?.1
                    }
                    _ => return unsupported(node, "a bound of a dependent result met this way"),
                };
                out.push((k::dict_name(a, &slot), w));
            }
        }
        Ok(out)
    }

    /// The whole result of `f`, whose result begins with logical results
    /// (`types.tuple.dependent`): from its Core signature, the logical
    /// results' types, then the written parts with the checked proof at
    /// its place among them. A proof that names a run-time part is not
    /// yet a component.
    pub(super) fn result_tuple(
        &self,
        st: &mut Store,
        f: &t::FnDecl,
        names: &[String],
        contract: &[t::LocalId],
    ) -> R<ResultTuple> {
        let node = self.d.node;
        let (sig, _) = self.sig(st, f, names, contract, &mut restate::Sites::new())?;
        let k = f.logical_results.len();
        let c::FnResult::Owned { ty: data } = &sig.ret else {
            return unsupported(node, "a dependent result of places");
        };
        // the written parts after the logical results: one proof, or none,
        // among the run-time ones Core returns
        let layout = self.split_result(f);
        let proof = match layout {
            None => None,
            Some(Split {
                tuple: Some((_, at)),
                ..
            }) => Some(at),
            Some(Split { tuple: None, .. }) => Some(0),
        };
        let parts = match layout {
            None => f.result_parts.len().max(1),
            Some(Split {
                tuple: Some((ty, _)),
                ..
            }) => match self.d.ty(ty) {
                t::Ty::Tuple(parts) => parts.len(),
                _ => return unsupported(node, "a dependent result of this shape"),
            },
            Some(Split { tuple: None, .. }) => 1,
        };
        let data: c::List<c::Ty> = match (parts - proof.map_or(0, |_| 1), data) {
            (0, _) => c::List::new(),
            (1, u) => [u.clone()].into(),
            (_, c::Ty::Tuple { elems, .. }) => elems.clone(),
            _ => return unsupported(node, "a dependent result of this shape"),
        };
        // the logical results, then the checked proof, are Core's gives
        if sig.gives.len() != k + proof.map_or(0, |_| 1) {
            return unsupported(node, "a dependent result beside other gives");
        }
        let mut named = Vec::with_capacity(k + parts);
        for ((x, ty), local) in sig.gives[..k].iter().zip(&f.logical_results) {
            let form = self.part_form(st, node, f.locals[local.0 as usize].ty)?;
            let ty = ty.clone();
            named.push((x.clone(), c::Ty::Logical { ty, form }));
        }
        let mut runtime = data.into_iter();
        for j in 0..parts {
            if Some(j) == proof {
                let (x, a) = &sig.gives[k];
                named.push((x.clone(), c::Ty::logical(a.clone())));
            } else {
                let Some(u) = runtime.next() else {
                    return unsupported(node, "a dependent result of this shape");
                };
                // a run-time part has no name a later part could use
                named.push((format!("${j}"), u));
            }
        }
        if proof.is_some() && c::Ty::logical(sig.gives[k].1.clone()).mentions(st, &sig.result) {
            return unsupported(
                node,
                "a dependent result whose proof is about its run-time parts",
            );
        }
        let mut elems = vec![];
        let mut proofs = vec![];
        for (i, (_, u)) in named.iter().enumerate() {
            if Some(i) == proof.map(|p| p + k) {
                proofs.push(i);
            }
            let before: Vec<(proverb_store::terms::Sym, u32)> = named[..i]
                .iter()
                .rev()
                .enumerate()
                .map(|(m, (x, _))| (st.sym(x), m as u32))
                .collect();
            elems.push(super::bind_ty(st, u.clone(), &before, 0));
        }
        Ok(ResultTuple {
            types: sig.type_params.iter().map(|p| p.name.to_string()).collect(),
            bounds: super::bound_traits(self.d, &f.type_params),
            generic: sig.generic.iter().map(|(x, _)| x.clone()).collect(),
            params: sig.params.iter().map(|(x, _)| x.clone()).collect(),
            whole: c::Ty::Tuple {
                elems: elems.into(),
                proofs: proofs.into(),
            },
        })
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

/// The local a pattern that takes any value binds it to: `None` within for
/// `_`. `None` for a pattern that takes the value apart.
fn name_of(p: &t::Pat) -> Option<Option<t::LocalId>> {
    match p.kind {
        t::PatKind::Bind {
            local,
            mode: t::BindMode::ByValue,
            sub: None,
        } => Some(Some(local)),
        t::PatKind::Wild => Some(None),
        _ => None,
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
            // the temporary's value is the return's: nothing left to drop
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
        // A call's proof, or one read straight off a value, returned as the
        // caller's is bound first.
        let bound = if t::is_evidence(&self.tys.d.tys, layout.output)
            && checked.role == t::Role::Runtime
        {
            match &checked.kind {
                t::ExprKind::Call { .. } => {
                    let name = self.fresh("result");
                    let r = self.rval_with_result(checked, Some(Output::Fresh(name.clone())))?;
                    if !self.ended() {
                        let x = self.temp(c::Ty::unit());
                        self.write_at(checked.node, c::Place::Loc { x }, r);
                    }
                    Some(name)
                }
                t::ExprKind::FreshField { value, path, .. } => {
                    let name = self.fresh("result");
                    self.fresh_proof(name.clone(), checked.node, value, path)?;
                    Some(name)
                }
                _ => None,
            }
        } else {
            None
        };
        if self.ended() {
            return Ok(());
        }
        let output = match bound {
            // compared with the declared result along the rewrites in force
            // (`logic.rewrite.compare`)
            Some(name) if self.rewrites_in_force() => c::LArg::Term {
                t: self.returned_hole(&name),
            },
            Some(name) => c::LArg::Term {
                t: self.id(&c::TmTree::Var { x: name }),
            },
            None => match self.returned_along(checked)? {
                Some(t) => c::LArg::Term { t },
                None => c::LArg::Term {
                    t: self.logic_id(checked)?,
                },
            },
        };
        let ty = self.split_type(layout, e.node)?;
        let ty = self.at_given_results(ty);
        self.ret(operand, Some(ty), Some(output))
    }

    /// `ty`, a type of the function's result that names its logical
    /// results, at the terms the return gives for them
    /// (`types.tuple.dependent`, `core.check.call`).
    pub(super) fn at_given_results(&mut self, ty: c::Ty) -> c::Ty {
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
        self.bind_parts(pat.node, &data, Some(checked), e)
    }

    /// Bind a call's result: its run-time parts to `data`, as one value or
    /// as the parts of the tuple Core returns, and its checked part, if it
    /// has one, to `checked`.
    fn bind_parts(
        &mut self,
        node: t::NodeId,
        data: &[&t::Pat],
        checked: Option<&t::Pat>,
        e: &t::Expr,
    ) -> R<()> {
        let mut proved = None;
        let output = match checked {
            None => None,
            Some(p) => {
                let Some(name) = name_of(p) else {
                    return unsupported(p.node, "a checked result part bound to a pattern");
                };
                proved = name;
                Some(match name {
                    Some(local) => Output::Local(local),
                    None => Output::Fresh(self.fresh("result")),
                })
            }
        };
        let r = self.rval_with_result(e, output)?;
        if self.ended() {
            return Ok(());
        }
        // the parts' types: the callee's declared result's where only its
        // declaration gives them ([`Types::has_open_part`]), else the
        // pattern's
        let open = data.iter().any(|p| self.tys.has_open_part(p.ty));
        let declared = match &e.kind {
            t::ExprKind::Call { callee, .. } if open && self.dependent_call(e) => {
                Some(self.dependent_result(e.node, callee, &r)?)
            }
            _ => None,
        };
        let tys = match declared {
            Some(ty) if data.len() == 1 => vec![ty],
            Some(c::Ty::Tuple { elems, .. }) if elems.len() == data.len() => elems.to_vec(),
            Some(_) => {
                return unsupported(node, "a declared result in parts of another shape");
            }
            None => {
                let mut tys = vec![];
                for p in data {
                    tys.push(self.body_ty(p.node, p.ty)?);
                }
                tys
            }
        };
        match (data, &tys[..]) {
            ([], _) => {
                let x = self.temp(c::Ty::unit());
                self.write_at(e.node, c::Place::Loc { x }, r);
            }
            ([pat], [ty]) => {
                if let Some(Some(local)) = name_of(pat) {
                    let x = self.local(local);
                    self.declare(x.clone(), ty.clone());
                    self.write_at(e.node, c::Place::Loc { x }, r);
                } else {
                    let place = c::Place::Loc {
                        x: self.temp(ty.clone()),
                    };
                    self.write_at(e.node, place.clone(), r);
                    self.bind_pattern(pat, place, true, pat.ty, None, None)?;
                }
            }
            _ => {
                // several run-time parts: the call's tuple, then each part
                let whole = self.temp(c::Ty::tuple(tys.clone()));
                self.write_at(e.node, c::Place::Loc { x: whole.clone() }, r);
                for (j, (pat, ty)) in data.iter().zip(tys).enumerate() {
                    let p = c::Place::Field {
                        p: Box::new(c::Place::Loc { x: whole.clone() }),
                        f: j.to_string(),
                    };
                    if let Some(Some(local)) = name_of(pat) {
                        let x = self.local(local);
                        let o = self.take_part(node, p, &ty)?;
                        self.declare(x.clone(), ty);
                        self.write_at(e.node, c::Place::Loc { x }, c::RVal::Use { o });
                    } else {
                        self.bind_pattern(pat, p, true, pat.ty, None, None)?;
                    }
                }
            }
        }
        match proved {
            Some(local) => self.check_proof_binding(local),
            None => Ok(()),
        }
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
        self.call_results = parts[..k]
            .iter()
            .map(|p| match name_of(p) {
                Some(local) => Ok(local),
                None => unsupported(p.node, "a logical result bound to a pattern"),
            })
            .collect::<R<_>>()?;
        // run-time parts and at most one proof about them
        let (checked, data): (Vec<&t::Pat>, Vec<&t::Pat>) = parts[k..]
            .iter()
            .partition(|p| t::is_evidence(&self.tys.d.tys, p.ty));
        if checked.len() > 1 {
            return unsupported(pat.node, "a dependent result with several proofs");
        }
        self.bind_parts(pat.node, &data, checked.first().copied(), e)
    }

    /// `let r = f(..)` where `f`'s result begins with logical results that
    /// later parts name (`types.tuple.dependent`): the call binds them to
    /// fresh names, and its checked proof, if any, to another; `r` is the
    /// dependent tuple of those values and the run-time parts.
    pub(super) fn bind_whole_results(
        &mut self,
        local: t::LocalId,
        node: t::NodeId,
        e: &t::Expr,
    ) -> R<()> {
        if let Some((value, ty)) = self.whole_results(node, e)? {
            let x = self.local(local);
            self.declare(x.clone(), ty);
            self.write_at(e.node, c::Place::Loc { x }, value);
        }
        Ok(())
    }

    /// The whole result of the call `e`, whose first parts are logical
    /// results (`types.tuple.dependent`), as a value and its type: the
    /// tuple Core's call returns in two halves. None if it does not return.
    pub(super) fn whole_results(
        &mut self,
        node: t::NodeId,
        e: &t::Expr,
    ) -> R<Option<(c::RVal, c::Ty)>> {
        let t::ExprKind::Call { callee, .. } = &e.kind else {
            return unsupported(node, "a dependent result that is not a call's");
        };
        let path = self.tys.d.path_of(callee.item).to_string();
        let Some(r) = self.tys.env.result_tuples.get(&path).cloned() else {
            return unsupported(node, "a call's dependent result bound as one value");
        };
        let k = self.tys.call_results(e);
        let c::Ty::Tuple { elems, proofs } = &r.whole else {
            return bug(node, "a dependent result that is not a tuple");
        };
        let checked: Vec<usize> = (k..elems.len()).filter(|i| proofs.contains(i)).collect();
        let data: Vec<usize> = (k..elems.len()).filter(|i| !proofs.contains(i)).collect();
        // as `let (a, .., r) = f(..)` takes it apart: run-time parts and at
        // most one proof about them
        if data.is_empty() || checked.len() > 1 {
            return unsupported(node, "a dependent result of this shape bound as one value");
        }
        let proof = checked.first().map(|_| self.fresh("given"));
        let call = self.rval_with_result(e, proof.clone().map(Output::Fresh))?;
        if self.ended() {
            return Ok(None);
        }
        // the whole result's type at the call's type arguments, logical
        // arguments and arguments' values (`core.check.call`)
        let Some((target, args)) = self.fresh_call.take() else {
            return bug(node, "a call without what it calls");
        };
        // The call may be of an implementation's own function, which does
        // not take the trait's arguments: the types are those written, and
        // the logical arguments the last ones declared.
        let mut sigma: Vec<(c::Name, c::Ty)> = vec![];
        for (x, &u) in r.types.iter().zip(&callee.types) {
            sigma.push((x.clone().into(), self.body_ty(node, u)?));
        }
        let mut indices = vec![];
        if let c::Callee::Member { indices: outer, .. } = target.callee {
            indices.extend(outer);
        }
        indices.extend(target.indices);
        let given = r.generic.len().saturating_sub(indices.len());
        let mut values: Vec<(String, c::Tm)> =
            (r.generic[given..].iter().cloned()).zip(indices).collect();
        for (x, v) in
            self.tys
                .type_values(node, (&r.types, &r.bounds), &callee.types, &callee.impls)?
        {
            values.push((x, self.id(&v)));
        }
        for (x, a) in r.params.iter().zip(&args) {
            let snapshot = match a {
                c::Arg::Val { o } => self.integer_snapshot(o),
                c::Arg::Shr { p } | c::Arg::Mut { p } => self.place_snapshot(p),
                _ => None,
            };
            if let Some(v) = snapshot {
                values.push((x.clone(), self.id(&v)));
            }
        }
        // A part whose type names an associated type of a type parameter has
        // the type the call's own type gives it: selection worked out what
        // that associated type is here.
        let known = |y: &str| {
            (sigma.iter().map(|(x, _)| &**x))
                .chain(values.iter().map(|(x, _)| &**x))
                .any(|x| x == y)
                || y.parse::<usize>().is_ok()
        };
        let selected = (elems.iter())
            .map(|u| u.names_assoc() || u.any_name(self.st, &|y| !known(y)))
            .collect::<Vec<_>>();
        // A proof in this tuple can mention a trait projection at the
        // callee's model level. Give it the same levels as the call.
        let mut levels = vec![];
        if let Some(sig) = self.tys.env.type_levels.get(&path) {
            for name in &sig.level_binders {
                let level = values
                    .iter()
                    .find(|(n, _)| n == name)
                    .map(|(_, v)| self.tys.scoped_level(&c::tree::tree(self.st, *v)))
                    .unwrap_or_else(|| 1.into());
                let Ok(level) = level.intern(self.st) else {
                    return bug(node, "a level of a dependent result");
                };
                levels.push(level);
            }
        }
        let c::Ty::Tuple { mut elems, proofs } =
            r.whole.subst_at(self.st, &sigma, &values, &levels)
        else {
            return bug(node, "a dependent result that is not a tuple");
        };
        if selected.contains(&true) {
            let c::Ty::Tuple { elems: here, .. } = self.entry_type(node, e.ty)? else {
                return bug(node, "a call's dependent result that is not a tuple");
            };
            for (i, u) in here.into_iter().enumerate().filter(|(i, _)| selected[*i]) {
                elems[i] = u;
            }
        }
        let whole = c::Ty::Tuple {
            elems: elems.clone(),
            proofs,
        };
        let r = call;
        let results = mem::take(&mut self.fresh_results);
        if results.len() != k {
            return unsupported(node, "a call's logical results bound to other parts");
        }
        // each logical component's value, by position, for the types of the
        // components after it
        let mut logical = vec![];
        let mut at: Vec<(String, c::Tm)> = vec![];
        for (i, x) in results.iter().chain(&proof).enumerate() {
            let position = if i < k { i } else { checked[0] };
            let v = self.id(&c::TmTree::Var { x: x.clone() });
            logical.push(v);
            at.push((c::kernel::field_name(&position.to_string()), v));
        }
        let mut tys = vec![];
        for &i in &data {
            let u = c::Ty::tuple_element(self.st, &elems, i);
            // a run-time part named by another has no value here yet
            if data
                .iter()
                .any(|j| u.mentions(self.st, &c::kernel::field_name(&j.to_string())))
            {
                return unsupported(
                    node,
                    "a dependent result whose run-time parts name one another",
                );
            }
            tys.push(u.subst(self.st, &[], &at));
        }
        let mut operands = vec![];
        if let [u] = &tys[..] {
            let x = self.temp(u.clone());
            self.write_at(e.node, c::Place::Loc { x: x.clone() }, r);
            operands.push(self.take_part(node, c::Place::Loc { x }, u)?);
        } else {
            // several run-time parts: the call's tuple of them
            let x = self.temp(c::Ty::tuple(tys.clone()));
            self.write_at(e.node, c::Place::Loc { x: x.clone() }, r);
            for (j, u) in tys.iter().enumerate() {
                let p = c::Place::Field {
                    p: Box::new(c::Place::Loc { x: x.clone() }),
                    f: j.to_string(),
                };
                operands.push(self.take_part(node, p, u)?);
            }
        }
        Ok(Some((
            c::RVal::Tuple {
                elems: operands,
                ty: Some(whole.clone()),
                logical,
            },
            whole,
        )))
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
            // the call binds its logical results to this function's own
            // names, so the permissions it gives are the ones this
            // function's `gives` names
            self.call_results = self.logical_results.iter().copied().map(Some).collect();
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
            // the call's value: the result's first part when the values
            // `gives` returns are parts beside it (`fn.contract.entries`)
            let ty = match self.at_given_results(ret) {
                c::Ty::Tuple { elems, .. }
                    if self.gives.iter().any(|g| self.tys.value_entry(g.ty)) =>
                {
                    elems[0].clone()
                }
                ty => ty,
            };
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
        let parts = match &e.kind {
            // a logical result and nothing else
            _ if self.only_logical => std::slice::from_ref(e),
            t::ExprKind::Tuple(parts) => parts,
            _ => return self.return_whole(e),
        };
        let rest = &parts[k.min(parts.len())..];
        // as the body's types name them: a logical local the body defines
        // stands for its value
        let mut terms = Vec::with_capacity(k);
        for p in &parts[..k] {
            let t = self.logic_part(p)?;
            // the parts after it may move what it reads
            let t = if self.st.info(t.0).has_now() {
                let ty = self.ty(p)?;
                self.settled(p.node, ty, t)?
            } else {
                t
            };
            terms.push(c::LArg::Term { t });
        }
        // the run-time part's type names the logical results, which are
        // the terms given for them here
        self.result_terms = terms;
        if self.only_logical {
            let unit = c::Operand::Const { c: c::Const::Unit };
            return self.ret(unit, Some(c::Ty::unit()), None);
        }
        let mut elems = Vec::with_capacity(rest.len());
        let mut tys = Vec::with_capacity(rest.len());
        for (i, part) in rest.iter().enumerate() {
            let ty = self.ty(part)?;
            let ty = self.at_given_results(ty);
            let later = rest[i + 1..].iter().any(t::Expr::may_emit);
            let outer = self.placed.replace((part.node, ty.clone()));
            let o = self.operand_before(part, later);
            self.placed = outer;
            elems.push(o?);
            tys.push(ty);
            if self.ended() {
                return Ok(());
            }
        }
        if let ([o], [ty]) = (&elems[..], &tys[..]) {
            let (o, ty) = (o.clone(), ty.clone());
            return self.ret(o, Some(ty), None);
        }
        // several run-time parts: one tuple of them
        let ty = c::Ty::tuple(tys);
        let x = self.temp(ty.clone());
        let p = c::Place::Loc { x };
        self.write_at(
            e.node,
            p.clone(),
            c::RVal::Tuple {
                elems,
                ty: Some(ty.clone()),
                logical: vec![],
            },
        );
        let o = self.take_part(e.node, p, &ty)?;
        self.ret(o, Some(ty), None)
    }

    /// The logical value `t`, of Core type `ty`, defined here: a term for
    /// what `t` reads now, whatever is moved or written after.
    fn settled(&mut self, node: t::NodeId, ty: c::Ty, t: c::Tm) -> R<c::Tm> {
        let c::Ty::Logical { ty, .. } = ty else {
            return unsupported(node, "a logical part read from a run-time value");
        };
        let x = self.fresh("part");
        self.push(Frame::LetE {
            x: x.clone(),
            ty,
            value: t,
        });
        Ok(self.id(&c::TmTree::Var { x }))
    }

    /// Return `e`, one value of the function's dependent result: open it,
    /// and give its logical parts and its run-time ones.
    fn return_whole(&mut self, e: &t::Expr) -> R<()> {
        let k = self.leading_results;
        let whole = self.ty(e)?;
        let c::Ty::Tuple { elems, proofs } = &whole else {
            return bug(e.node, "a dependent result that is not a tuple");
        };
        if !proofs.is_empty() || elems.len() <= k {
            return unsupported(e.node, "a dependent result returned without its parts");
        }
        let n = elems.len();
        let o = self.operand(e)?;
        if self.ended() {
            return Ok(());
        }
        let x = self.temp(whole.clone());
        let place = c::Place::Loc { x };
        self.write_at(e.node, place.clone(), c::RVal::Use { o });
        let part = |i: usize| c::Place::Field {
            p: Box::new(place.clone()),
            f: i.to_string(),
        };
        self.open_place(&place);
        // each logical part by name, for the types of the parts after it
        let mut terms = Vec::with_capacity(k);
        let mut at = Vec::with_capacity(k);
        let mut bound = Vec::with_capacity(k);
        for i in 0..k {
            let ty = c::Ty::tuple_element(self.st, elems, i).subst(self.st, &[], &at);
            let c::Ty::Logical {
                ty: c::LogicalTy::Ty { r#type },
                ..
            } = ty
            else {
                return unsupported(e.node, "a dependent result returned without its parts");
            };
            let x = self.fresh("part");
            self.push(Frame::Bind {
                x: x.clone(),
                p: part(i),
            });
            let t = self.id(&c::TmTree::Var { x: x.clone() });
            at.push((c::kernel::field_name(&i.to_string()), t));
            bound.push((x, c::tree::tree(self.st, r#type)));
            terms.push(c::LArg::Term { t });
        }
        self.result_terms = terms;
        let mut parts = Vec::with_capacity(n - k);
        let mut tys = Vec::with_capacity(n - k);
        for i in k..n {
            let ty = c::Ty::tuple_element(self.st, elems, i).subst(self.st, &[], &at);
            let mut o = self.take_part(e.node, part(i), &ty)?;
            let proofs = self.bound_index_proofs(&ty, &bound);
            if !proofs.is_empty() {
                let p = c::Place::Loc {
                    x: self.temp(ty.clone()),
                };
                let r = c::RVal::Transport {
                    o,
                    ty: ty.clone(),
                    proofs,
                };
                self.write_at(e.node, p.clone(), r);
                o = self.take_part(e.node, p, &ty)?;
            }
            parts.push(o);
            tys.push(ty);
        }
        if let ([o], [ty]) = (&parts[..], &tys[..]) {
            return self.ret(o.clone(), Some(ty.clone()), None);
        }
        let ty = c::Ty::tuple(tys);
        let p = c::Place::Loc {
            x: self.temp(ty.clone()),
        };
        self.write_at(
            e.node,
            p.clone(),
            c::RVal::Tuple {
                elems: parts,
                ty: Some(ty.clone()),
                logical: vec![],
            },
        );
        let o = self.take_part(e.node, p, &ty)?;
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
            let declared = self.declared(local)?;
            let (prop, _) = self.settle(declared);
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

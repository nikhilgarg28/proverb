//! Permission steps (`fn.erase`): their bodies and the calls in them.
//!
//! A step's Core signature has the shape of Core's trusted rules
//! ([`Types::step_sig`]): no run-time parameters, generics for its logical
//! values, `needs` for the permissions and proofs it takes, `gives` for
//! its result's parts. Its body is a sequence of step calls and moves of
//! deeds ending in the deeds it gives.
//!
//! A deed's Core type is taken only from the binding that introduced it:
//! the step's own `needs`, a call's `gives` at its arguments. The typed
//! tree's type of a deed it inferred carries no index terms, and is never
//! read here. A move of a deed into another name is a rename: the old
//! name leaves the map, so a second use of it is refused.

use super::PermissionInput;

use proverb_core::chapter13 as c;
use proverb_store::terms::Store;
use proverb_typed as t;

use super::{R, Types, holes, logic, unsupported};

/// Where a call finds one generic argument of a step.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Gen {
    /// The `k`th of the call's type models and witnesses, in the order
    /// `generic_args` gives them.
    Type(usize),
    /// The `k`th generic logical argument, or, where the call leaves it to
    /// infer, the deeds passed.
    Logical(usize),
    /// The logical value passed for a parameter.
    Param,
}

/// Where one parameter of a step goes in its Core signature.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Slot {
    /// A logical value: the generic of this name, or none where the
    /// signature never names it.
    Generic(Option<String>),
    /// The `needs` entry at this index: a permission or a proof.
    Need(usize),
}

/// A permission step as a call reaches it.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct PermStep {
    /// Core's name for it: the bound rule's (`Deed::update`), or its path.
    pub callee: String,
    /// Positions of Core type arguments in the typed source call.
    pub type_slots: Vec<usize>,
    pub sig: c::FnSig,
    /// The suffix of `sig.gives` contributed by the written contract.
    pub contract_outputs: usize,
    /// For each of `sig.generic`, where a call finds it.
    pub from: Vec<Gen>,
    /// For each parameter, in order.
    pub params: Vec<Slot>,
}

/// `t` with `s` for its variables.
pub(super) fn subst_logical(
    st: &mut Store,
    t: &c::LogicalTy,
    s: &[(String, c::TmTree)],
) -> c::LogicalTy {
    match t {
        c::LogicalTy::Ty { r#type } => c::LogicalTy::Ty {
            r#type: c::tree::id(st, &holes::subst_under(&c::tree::tree(st, *r#type), s)),
        },
        c::LogicalTy::Perm { name, indices } => c::LogicalTy::Perm {
            name: name.clone(),
            indices: indices
                .iter()
                .map(|i| super::contracts::instantiate_index(st, &c::tree::tree(st, *i), s))
                .collect(),
        },
        other => other.clone(),
    }
}

/// A statement whose rest is still to come.
enum Frame {
    Call {
        tmp: String,
        call: c::RVal,
    },
    /// A proof named by `let`, which the checker's fill pass finds where
    /// it is left to the search (`elab.hole`).
    Let {
        x: String,
        ty: c::LogicalTy,
        value: c::Tm,
    },
}

struct StepBody<'t, 'a> {
    tys: &'t Types<'a>,
    st: &'t mut Store,
    sig: &'t c::FnSig,
    names: Vec<String>,
    /// The locals a term may name: the step's logical values and the
    /// logical values its calls give.
    logical: Vec<t::LocalId>,
    locals: &'t [t::LocalDecl],
    perms: Vec<PermissionInput>,
    outputs: &'t [t::Give],
    frames: Vec<Frame>,
    fresh: u32,
    /// The logical values the body names by `let`, each its Core name
    /// and the term it stands for.
    lets: Vec<(String, c::TmTree)>,
    /// The number of the next proof left to the search.
    next_id: u32,
}

impl Types<'_> {
    pub(super) fn is_step_call(&self, e: &t::Expr) -> bool {
        matches!(&e.kind,t::ExprKind::Call{callee,..} if self.env.steps.contains_key(self.d.path_of(callee.item)))
    }

    /// The body of the permission step `f`, whose Core signature is `sig`.
    pub(super) fn step_body(
        &self,
        st: &mut Store,
        f: &t::FnDecl,
        names: &[String],
        sig: &c::FnSig,
        b: &t::Block,
    ) -> R<c::Stmt> {
        let step = self.step(st, f, names, String::new())?;
        let mut logical = super::contract_locals(self.d, f);
        let mut perms = vec![];
        for (p, slot) in f.params.iter().zip(&step.params) {
            match slot {
                Slot::Generic(_) => logical.push(p.local),
                Slot::Need(i) if sig.needs[*i].perm => {
                    let n = &sig.needs[*i];
                    perms.push(PermissionInput {
                        mode: p.mode,
                        ..PermissionInput::owned(p.local, n.name.clone(), p.ty, n.ty.clone(), 0)
                    });
                }
                Slot::Need(_) => logical.push(p.local),
            }
        }
        perms.extend(self.permission_inputs(f, sig));
        let mut body = StepBody {
            tys: self,
            st,
            sig,
            names: names.to_vec(),
            logical,
            perms,
            locals: &f.locals,
            outputs: &f.gives,
            frames: vec![],
            fresh: 0,
            lets: vec![],
            next_id: 0,
        };
        let ret = body.block(b)?;
        if body.next_id >= holes::LIMIT {
            return unsupported(b.node, "too many proof and current-value slots in one step");
        }
        Ok(body.close(ret))
    }
}

/// The local `e` reads, through a move or a borrow.
pub(super) fn read_local(e: &t::Expr) -> Option<t::LocalId> {
    match &e.kind {
        t::ExprKind::Local(l) => Some(*l),
        t::ExprKind::Use { place, .. } | t::ExprKind::Borrow { place, .. } => read_local(place),
        _ => None,
    }
}

impl StepBody<'_, '_> {
    fn node(&self) -> t::NodeId {
        self.tys.d.node
    }

    fn fresh(&mut self, base: &str) -> String {
        self.fresh += 1;
        format!("${base}{}", self.fresh)
    }

    fn term(&self, e: &t::Expr) -> R<c::TmTree> {
        logical_term(
            self.tys,
            &mut logic::Scope::new(&self.logical, &[], &self.names),
            &self.lets,
            e,
        )
    }

    /// The statements so far around `last`.
    fn close(&mut self, last: c::Stmt) -> c::Stmt {
        let mut out = last;
        while let Some(f) = self.frames.pop() {
            out = match f {
                Frame::Let { x, ty, value } => c::Stmt::LetE {
                    x,
                    ty,
                    value,
                    rest: Box::new(out),
                },
                Frame::Call { tmp, call } => c::Stmt::Var {
                    x: tmp.clone(),
                    ty: c::Ty::Tuple { elems: vec![] },
                    rest: Box::new(c::Stmt::Assign {
                        p: c::Place::Loc { x: tmp },
                        r: call,
                        rest: Box::new(out),
                    }),
                },
            };
        }
        out
    }

    /// The block's statements, then its result given.
    fn block(&mut self, b: &t::Block) -> R<c::Stmt> {
        for s in &b.stmts {
            match s {
                t::Stmt::Let {
                    pat,
                    init: Some(init),
                    els: None,
                    name: None,
                } => self.let_(pat, init)?,
                t::Stmt::Expr(e) if self.tys.is_step_call(e) => {
                    self.call(e, vec![])?;
                }
                _ => return unsupported(self.node(), "this statement in a permission step"),
            }
        }
        match &b.tail {
            Some(e) => self.give(e),
            None if self.sig.gives.len() == self.outputs.len() => self.ret(vec![]),
            None => unsupported(b.node, "a permission step that gives nothing back"),
        }
    }

    fn ret(&mut self, mut gives: Vec<c::LArg>) -> R<c::Stmt> {
        for output in self.outputs {
            if matches!(self.tys.d.ty(output.ty), t::Ty::Proof(_)) {
                gives.push(proof_hole(self.st, &mut self.next_id));
                continue;
            }
            let k = self.tys.permission_input(
                self.locals,
                &mut self.perms,
                self.tys.d.node,
                super::PermissionRequest {
                    erased: true,
                    ty: output.ty,
                    requested: t::Mode::Val,
                    exact: Some(&self.sig.gives[gives.len()].1),
                    explicit: None,
                },
                gives.iter(),
            )?;
            gives.push(c::LArg::Perm {
                k,
                mode: c::Mode::Val,
            });
        }
        Ok(c::Stmt::Ret {
            o: c::Operand::Const { c: c::Const::Unit },
            gives,
        })
    }

    fn bindings(pat: &t::Pat) -> R<Vec<t::LocalId>> {
        let binds: Vec<t::LocalId> = match &pat.kind {
            t::PatKind::Wild => vec![],
            t::PatKind::Bind {
                local, sub: None, ..
            } => vec![*local],
            t::PatKind::Tuple(ps) => ps
                .iter()
                .map(|p| match &p.kind {
                    t::PatKind::Bind {
                        local, sub: None, ..
                    } => Ok(*local),
                    _ => unsupported(p.node, "this pattern in a permission step"),
                })
                .collect::<R<_>>()?,
            _ => return unsupported(pat.node, "this pattern in a permission step"),
        };
        Ok(binds)
    }

    fn let_(&mut self, pat: &t::Pat, init: &t::Expr) -> R<()> {
        let binds = Self::bindings(pat)?;
        if self.tys.is_step_call(init) {
            let given = self.call(init, binds.iter().map(|l| Some(*l)).collect())?;
            debug_assert_eq!(given.len(), binds.len());
            return Ok(());
        }
        // a deed moved into another name
        if let ([to], Some(from)) = (binds.as_slice(), read_local(init))
            && let Some(d) = PermissionInput::take(&mut self.perms, from)
        {
            self.perms.push(PermissionInput {
                local: *to,
                unnamed: false,
                ..d
            });
            return Ok(());
        }
        // a proof named: a `let` of Core, its proof found by the search
        // where it is left to it
        if let ([to], t::Ty::Proof(_)) = (binds.as_slice(), self.tys.d.ty(init.ty)) {
            let mut scope = logic::Scope::in_body(&self.logical, &self.names, self.next_id);
            let (goal, perm) = self.tys.entry_type(init.node, init.ty, &mut scope)?;
            let value = self.tys.term(init, &mut scope)?;
            self.next_id = scope.next_id.unwrap_or(self.next_id);
            if perm {
                return unsupported(
                    init.node,
                    "a permission named by `let` in a permission step",
                );
            }
            let (goal, value) = match self.lets.is_empty() {
                true => (goal.core(self.st), value),
                false => {
                    let v = holes::subst_under(&value, &self.lets);
                    let g = goal.core(self.st);
                    (subst_logical(self.st, &g, &self.lets), v)
                }
            };
            let value = c::tree::id(self.st, &value);
            let x = self.names[to.0 as usize].clone();
            self.frames.push(Frame::Let { x, ty: goal, value });
            self.logical.push(*to);
            return Ok(());
        }
        // a logical value named: the term it stands for, wherever the
        // body names it
        if let [to] = binds.as_slice()
            && read_local(init).is_none_or(|l| !self.perms.iter().any(|p| p.local == l))
        {
            let t = self.term(init)?;
            self.logical.push(*to);
            self.lets.push((self.names[to.0 as usize].clone(), t));
            return Ok(());
        }
        unsupported(init.node, "this value in a permission step")
    }

    /// The step's result: what `e` gives, each part as the step's `gives`.
    fn give(&mut self, e: &t::Expr) -> R<c::Stmt> {
        let gives = if self.tys.is_step_call(e) {
            let parts = self.sig.gives.len() - self.outputs.len();
            self.call(e, vec![None; parts])?
        } else {
            let parts: Vec<&t::Expr> = match &e.kind {
                t::ExprKind::Tuple(es) => es.iter().collect(),
                _ => vec![e],
            };
            let mut out = vec![];
            for p in parts {
                out.push(
                    match read_local(p).and_then(|l| PermissionInput::take(&mut self.perms, l)) {
                        Some(PermissionInput { name: k, .. }) => c::LArg::Perm {
                            k,
                            mode: c::Mode::Val,
                        },
                        None => {
                            // Each return slot is checked against its declared
                            // type with previous outputs substituted. Allocate
                            // holes from the same supply as proof lets.
                            let mut scope =
                                logic::Scope::in_body(&self.logical, &self.names, self.next_id);
                            let t = logical_term(self.tys, &mut scope, &self.lets, p)?;
                            self.next_id = scope.next_id.unwrap_or(self.next_id);
                            c::LArg::Term {
                                t: c::tree::id(self.st, &t),
                            }
                        }
                    },
                );
            }
            out
        };
        if gives.len() + self.outputs.len() != self.sig.gives.len() {
            return unsupported(e.node, "a permission step's result of another shape");
        }
        self.ret(gives)
    }

    /// A call of a step, its `gives` bound to `binds` where given: the
    /// call's statement is added, and what it gives is returned as
    /// arguments, in order.
    fn call(&mut self, e: &t::Expr, binds: Vec<Option<t::LocalId>>) -> R<Vec<c::LArg>> {
        let (call, given) = Call {
            places: Default::default(),
            level: 0,
            tys: self.tys,
            st: self.st,
            names: &self.names,
            logical: &mut self.logical,
            perms: &mut self.perms,
            locals: self.locals,
            lets: &self.lets,
            next_id: &mut self.next_id,
            fresh: &mut self.fresh,
        }
        .lower(e, binds)?;
        let tmp = self.fresh("step");
        self.frames.push(Frame::Call { tmp, call });
        Ok(given)
    }
}

/// A step has the same arguments and results in a runtime function as
/// in another step. Keep the caller's control flow outside this operation.
struct Call<'t, 'a> {
    places: std::collections::BTreeMap<usize, (c::Place, c::LogicalTy)>,
    level: usize,
    tys: &'t Types<'a>,
    st: &'t mut Store,
    names: &'t [String],
    logical: &'t mut Vec<t::LocalId>,
    perms: &'t mut Vec<PermissionInput>,
    locals: &'t [t::LocalDecl],
    lets: &'t [(String, c::TmTree)],
    next_id: &'t mut u32,
    fresh: &'t mut u32,
}

/// Leave an obligation at the call or return. Only Core knows the
/// proposition after substituting the preceding arguments at that edge.
fn proof_hole(st: &mut Store, next_id: &mut u32) -> c::LArg {
    let t = c::terms::mk::hole(st, *next_id);
    *next_id += 1;
    c::LArg::Term { t }
}

impl Call<'_, '_> {
    fn term(&self, e: &t::Expr) -> R<c::TmTree> {
        logical_term(
            self.tys,
            &mut logic::Scope::new(self.logical, &[], self.names),
            self.lets,
            e,
        )
    }

    /// Both kinds of permission supply indices to the same inference
    /// below. Only the permission context can transfer ownership.
    fn permission_argument(
        &mut self,
        index: usize,
        a: &t::Expr,
        mode: c::Mode,
    ) -> R<(c::LArg, c::LogicalTy)> {
        if let Some((p, ty)) = self.places.remove(&index) {
            if mode != c::Mode::Shr {
                return Err(self.tys.missing_permission(a.node));
            }
            return Ok((
                c::LArg::Place {
                    p,
                    exclusive: false,
                },
                ty,
            ));
        }
        let Some(l) = read_local(a) else {
            return unsupported(a.node, "a permission argument without a binding or place");
        };
        let held = if mode == c::Mode::Val {
            PermissionInput::take(self.perms, l)
        } else {
            let loan = if mode == c::Mode::Shr {
                t::Mode::Shr
            } else {
                t::Mode::Mut
            };
            self.perms
                .iter()
                .find(|p| p.local == l && !p.pinned && p.can_pass(self.locals, loan))
                .cloned()
        };
        let Some(PermissionInput {
            name: k,
            core: Some(ty),
            ..
        }) = held
        else {
            return Err(self.tys.missing_permission(a.node));
        };
        Ok((c::LArg::Perm { k, mode }, ty))
    }

    fn lower(&mut self, e: &t::Expr, binds: Vec<Option<t::LocalId>>) -> R<(c::RVal, Vec<c::LArg>)> {
        let node = e.node;
        let t::ExprKind::Call {
            callee,
            args,
            needs,
        } = &e.kind
        else {
            return unsupported(node, "a step call");
        };
        let path = self.tys.d.path_of(callee.item);
        let Some(step) = self.tys.env.steps.get(path) else {
            return unsupported(node, "a call of a permission step not known here");
        };
        let ordinary = binds.len();
        let mut binds = binds;
        if args.len() != step.params.len()
            || ordinary + step.contract_outputs != step.sig.gives.len()
        {
            return unsupported(node, "a step call of another arity");
        }
        // A proof with no binding still gets a fresh name in Core. Keep
        // later permissions in their declared positions even across gaps.
        binds.resize(step.sig.gives.len(), None);
        for (slot, output) in &callee.outputs {
            let Some(binding) = binds[ordinary..].get_mut(*slot) else {
                return unsupported(node, "a binding outside the step's outputs");
            };
            *binding = Some(output.local);
        }
        // the generic arguments the call states
        let types = self.tys.generic_args(node, path, callee, None)?;
        let mut solved: Vec<(String, Option<c::TmTree>)> = Vec::new();
        for ((x, _), from) in step.sig.generic.iter().zip(&step.from) {
            let value = match from {
                Gen::Type(k) => types.get(*k).cloned(),
                Gen::Logical(k) => match callee.logical.get(*k) {
                    Some(a) if !matches!(a.kind, t::ExprKind::Hole) => Some(self.term(a)?),
                    _ => None,
                },
                Gen::Param => None,
            };
            solved.push((x.clone(), value));
        }
        let at = |solved: &mut Vec<(String, Option<c::TmTree>)>, x: &str, v: c::TmTree| {
            if let Some(slot) = solved.iter_mut().find(|(y, _)| y == x) {
                slot.1 = Some(v);
            }
        };
        // the logical values passed, and the deeds and proofs, in order
        let mut largs: Vec<Option<c::LArg>> = vec![None; step.sig.needs.len()];
        for (index, (a, slot)) in args.iter().zip(&step.params).enumerate() {
            match slot {
                Slot::Generic(x) => {
                    let v = self.term(a)?;
                    if let Some(x) = x {
                        at(&mut solved, x, v);
                    }
                }
                Slot::Need(i) => {
                    let need = &step.sig.needs[*i];
                    if need.perm {
                        let (argument, ty) = self.permission_argument(index, a, need.mode)?;
                        if let (
                            c::LogicalTy::Perm { indices: want, .. },
                            c::LogicalTy::Perm { indices: have, .. },
                        ) = (&need.ty, &ty)
                        {
                            for (w, h) in want.iter().zip(have) {
                                let (w, h) =
                                    (c::tree::tree(self.st, *w), c::tree::tree(self.st, *h));
                                logic::first_order_match(&w, &h, &mut solved);
                            }
                        }
                        largs[*i] = Some(argument);
                    } else {
                        let t = self.term(a)?;
                        largs[*i] = Some(c::LArg::Term {
                            t: c::tree::id(self.st, &t),
                        });
                    }
                }
            }
        }
        let mut indices = vec![];
        let mut subst = vec![];
        for (x, v) in solved {
            let Some(v) = v else {
                return unsupported(node, "a step call whose generic arguments are not found");
            };
            indices.push(c::tree::id(self.st, &v));
            subst.push((x, v));
        }
        let Some(first) = largs.len().checked_sub(needs.len()) else {
            return unsupported(node, "a step call with too many contract entries");
        };
        for (i, entry) in super::ordered_entries(needs) {
            largs[first + i] = Some(match entry {
                t::Entry::Hole => proof_hole(self.st, self.next_id),
                t::Entry::Given(p) => {
                    let mut scope = logic::Scope::in_body(self.logical, self.names, *self.next_id);
                    let term = logical_term(self.tys, &mut scope, self.lets, p)?;
                    *self.next_id = scope.next_id.unwrap_or(*self.next_id);
                    c::LArg::Term {
                        t: c::tree::id(self.st, &term),
                    }
                }
                t::Entry::Perm { ty, mode, explicit } => {
                    let exact = subst_logical(self.st, &step.sig.needs[first + i].ty, &subst);
                    let k = self.tys.permission_input(
                        self.locals,
                        self.perms,
                        node,
                        super::PermissionRequest {
                            erased: true,
                            ty: *ty,
                            requested: *mode,
                            exact: Some(&exact),
                            explicit: *explicit,
                        },
                        largs.iter().flatten(),
                    )?;
                    c::LArg::Perm {
                        k,
                        mode: super::mode(*mode),
                    }
                }
            });
        }
        let Some(largs) = largs.into_iter().collect::<Option<Vec<_>>>() else {
            return unsupported(node, "a step call missing an argument");
        };
        // what it gives, by the names bound
        let mut given = vec![];
        let mut bound = vec![];
        for ((g, ty), b) in step.sig.gives.iter().zip(&binds) {
            let name = match b {
                Some(l) => self.names[l.0 as usize].clone(),
                None => {
                    *self.fresh += 1;
                    format!("$given{}", self.fresh)
                }
            };
            subst.push((g.clone(), c::TmTree::Var { x: name.clone() }));
            let ty = subst_logical(self.st, ty, &subst);
            let perm = matches!(ty, c::LogicalTy::Perm { .. });
            match (b, perm) {
                (Some(l), true) => {
                    let local = &self.locals[l.0 as usize];
                    self.tys.check_permission_binding(
                        self.st,
                        local,
                        &ty,
                        &mut logic::Scope::new(self.logical, &[], self.names),
                    )?;
                    let mut held =
                        PermissionInput::owned(*l, name.clone(), local.ty, ty, self.level);
                    held.unnamed = local.name == "_";
                    self.perms.push(held);
                }
                (Some(l), false) => self.logical.push(*l),
                (None, _) => {}
            }
            given.push(match perm {
                true => c::LArg::Perm {
                    k: name.clone(),
                    mode: c::Mode::Val,
                },
                false => c::LArg::Term {
                    t: c::terms::mk::var(self.st, &name),
                },
            });
            bound.push(name);
        }
        let types = step
            .type_slots
            .iter()
            .map(|&i| {
                let Some(&ty) = callee.types.get(i) else {
                    return unsupported(node, "a missing type argument at a permission step");
                };
                self.tys.ty(self.st, node, ty)
            })
            .collect::<R<Vec<_>>>()?;
        let call = c::RVal::Call {
            f: self
                .tys
                .call_target(node, callee, step.callee.clone(), types, indices)?,
            args: vec![],
            largs,
            binds: bound,
            apart: vec![],
        };
        given.truncate(ordinary);
        Ok((call, given))
    }
}

impl super::Body<'_> {
    pub(super) fn step_call(&mut self, e: &t::Expr, pat: Option<&t::Pat>) -> R<()> {
        let binds = match pat {
            Some(p) => StepBody::bindings(p)?.into_iter().map(Some).collect(),
            None => vec![],
        };
        self.emit_step(e, binds)?;
        if let Some(p) = pat
            && matches!(p.kind, t::PatKind::Tuple(_))
        {
            for local in StepBody::bindings(p)? {
                self.check_proof_binding(local)?;
            }
        }
        Ok(())
    }

    /// A return can consume a step's output directly. The fresh binder
    /// belongs to that call and is never an ambient permission candidate.
    pub(super) fn emit_step(
        &mut self,
        e: &t::Expr,
        binds: Vec<Option<t::LocalId>>,
    ) -> R<Vec<c::LArg>> {
        let (r, outputs) = self.step_rval(e, binds)?;
        let x = self.temp(c::Ty::Tuple { elems: vec![] });
        self.write_at(e.node, c::Place::Loc { x }, r);
        Ok(outputs)
    }

    pub(super) fn step_rval(
        &mut self,
        e: &t::Expr,
        binds: Vec<Option<t::LocalId>>,
    ) -> R<(c::RVal, Vec<c::LArg>)> {
        let mut places = std::collections::BTreeMap::new();
        if let t::ExprKind::Call { args, .. } = &e.kind {
            for (i, arg) in args.iter().enumerate() {
                if let Some(place) = self.permission_place(arg)? {
                    places.insert(i, place);
                }
            }
        }
        Call {
            places,
            level: self.level,
            tys: &self.tys,
            st: self.st,
            names: &self.names,
            logical: &mut self.contract,
            perms: &mut self.seg.flow.perms,
            locals: self.locals,
            lets: &[],
            next_id: &mut self.next_id,
            fresh: &mut self.fresh,
        }
        .lower(e, binds)
    }
}

fn logical_term(
    tys: &Types<'_>,
    scope: &mut logic::Scope,
    lets: &[(String, c::TmTree)],
    e: &t::Expr,
) -> R<c::TmTree> {
    let t = tys.term(e, scope)?;
    Ok(match lets.is_empty() {
        true => t,
        false => holes::subst_under(&t, lets),
    })
}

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

use super::contracts::Live;

use proverb_core::chapter13 as c;
use proverb_store::terms::Store;
use proverb_typed as t;

use super::{R, Types, holes, logic, unsupported};

// These are private Core fields. Their names are not source identifiers.
const SAVED: &str = "$snapshot:";
const EQUATION: &str = "$equation:";
const EVIDENCE: &str = "$evidence:";

pub(super) fn evidence_name(field: &str) -> String {
    format!("{EVIDENCE}{field}")
}

pub(super) fn saved_name(field: &str) -> String {
    format!("{SAVED}{field}")
}
pub(super) fn equation_name(field: &str) -> String {
    format!("{EQUATION}{field}")
}

/// Where a call finds one generic argument of a step.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Gen {
    /// The `k`th of the call's type models and witnesses, in the order
    /// `generic_args` gives them.
    Type(usize),
    /// A record payload's nominal type and snapshot are independent
    /// of the model required by an ordinary logical argument.
    Identity(usize),
    Snapshot(usize),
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
    pub sig: c::FnSig,
    /// Number of results before the implicit contract outputs.
    pub results: usize,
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
    let mut under = |t: &c::Tm| {
        let t = holes::subst_under(&c::tree::tree(st, *t), s);
        c::tree::id(st, &t)
    };
    match t {
        c::LogicalTy::Ty { r#type } => c::LogicalTy::Ty {
            r#type: under(r#type),
        },
        c::LogicalTy::Perm { name, indices } => c::LogicalTy::Perm {
            name: name.clone(),
            indices: indices.iter().map(under).collect(),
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

struct RuntimeScope {
    parts: Vec<(t::LocalId, c::TmTree)>,
    stable: Vec<t::LocalId>,
}

struct StepBody<'t, 'a> {
    tys: &'t Types<'a>,
    st: &'t mut Store,
    gives: &'t [(String, c::LogicalTy)],
    names: Vec<String>,
    /// The locals a term may name: the step's logical values and the
    /// logical values its calls give.
    logical: Vec<t::LocalId>,
    /// Includes both named permissions and unbound contract results.
    deeds: Vec<Live>,
    results: usize,
    frames: Vec<(t::NodeId, Frame)>,
    fresh: u32,
    /// The logical values the body names by `let`, each its Core name
    /// and the term it stands for.
    lets: Vec<(String, c::TmTree)>,
    /// The number of the next proof left to the search.
    next_id: u32,
    /// Present for a call from runtime code, where a logical term can
    /// refer to the current value of a runtime place.
    runtime: Option<RuntimeScope>,
}

impl Types<'_> {
    /// A step result need not have a written type at the call. Start
    /// from the live entry with its actual indices, then follow only
    /// saved snapshots through the checked record shapes.
    fn record_shape(&self, st: &Store, live: &[Live], place: &c::TmTree) -> Option<c::TmTree> {
        match place {
            c::TmTree::Var { x } => {
                let live = live.iter().find(|r| &r.name == x)?;
                let c::LogicalTy::Perm { name, indices } = &live.ty else {
                    return None;
                };
                let record = self.env.records.get(name)?;
                let shape = self.env.record_snapshots.get(name)?;
                let args = record
                    .indices
                    .iter()
                    .zip(indices)
                    .map(|((n, _), i)| (n.clone(), c::tree::tree(st, *i)))
                    .collect::<Vec<_>>();
                Some(holes::subst_under(shape, &args))
            }
            c::TmTree::Now { x, .. } => {
                let t::DeclKind::Fn(fun) = &self.d.kind else {
                    return None;
                };
                let index = super::local_names(fun).iter().position(|name| name == x)?;
                let local = &fun.locals[index];
                self.snapshot_type(local.node, local.ty).ok()
            }
            c::TmTree::Field { t, f } => {
                let c::TmTree::ShapeTy {
                    s: c::ShapeTree::Record { fields, .. },
                } = self.record_shape(st, live, t)?
                else {
                    return None;
                };
                let mut preceding = Vec::new();
                for (name, shape) in fields {
                    if &name == f {
                        return match shape {
                            c::ShapeTree::Scalar { r#type } if f.starts_with(SAVED) => {
                                Some(*r#type)
                            }
                            c::ShapeTree::Record { .. } => Some(c::TmTree::ShapeTy { s: shape }),
                            c::ShapeTree::Family { predicate } => {
                                holes::apply_fields(*predicate, &preceding)
                            }
                            _ => None,
                        };
                    }
                    if !matches!(
                        shape,
                        c::ShapeTree::Proof { .. } | c::ShapeTree::Family { .. }
                    ) {
                        preceding.push(c::TmTree::Field {
                            t: t.clone(),
                            f: name,
                        });
                    }
                }
                None
            }
            _ => None,
        }
    }

    /// The proof predicate in a snapshot is closed over the record's
    /// data fields. Apply it to projections of this very same record.
    pub(super) fn projection_statement(
        &self,
        st: &Store,
        live: &[Live],
        value: &c::TmTree,
    ) -> Option<c::TmTree> {
        let c::TmTree::Field { t, f } = value else {
            return None;
        };
        let c::TmTree::ShapeTy {
            s: c::ShapeTree::Record { fields, name },
        } = self.record_shape(st, live, t)?
        else {
            return None;
        };
        let at = fields.iter().position(|(field, _)| field == f)?;
        let c::ShapeTree::Proof { predicate } = &fields[at].1 else {
            return None;
        };
        let project = |field: &String| c::TmTree::Field {
            t: t.clone(),
            f: field.clone(),
        };
        let args = if let Some(record) = self.env.records.get(&name) {
            record
                .values
                .iter()
                .map(|(field, _)| project(field))
                .collect::<Vec<_>>()
        } else {
            // A runtime struct binds only preceding independent data
            // when closing a proof field (Kernel.shapeOfTy).
            fields[..at]
                .iter()
                .filter_map(|(field, shape)| match shape {
                    c::ShapeTree::Proof { .. } | c::ShapeTree::Family { .. } => None,
                    _ => Some(project(field)),
                })
                .collect()
        };
        holes::apply_fields(*predicate.clone(), &args)
    }

    pub(super) fn is_step_call(&self, e: &t::Expr) -> bool {
        matches!(&e.kind, t::ExprKind::Call { callee, .. }
            if self.env.steps.contains_key(self.d.path_of(callee.item)))
    }

    /// A permission's Fungible law is a checked erased step. The trait
    /// header alone is no evidence. Check the exact result on the two
    /// borrowed snapshots. Core checks the step's body independently.
    pub(super) fn record_law(&self, st: &mut Store, imp: &t::ImplDecl) -> R<()> {
        let node = self.d.node;
        let [(method, item)] = &imp.members[..] else {
            return unsupported(node, "a permission agreement implementation without same");
        };
        let Some(step) = self.env.steps.get(self.d.path_of(*item)) else {
            return unsupported(node, "an agreement law without a permission step");
        };
        let sig = &step.sig;
        let ([a, b], [(_, c::LogicalTy::Ty { r#type: goal })]) = (&sig.needs[..], &sig.gives[..])
        else {
            return unsupported(
                node,
                "a permission agreement law without exactly two inputs and one proof",
            );
        };
        let c::LogicalTy::Perm { name, indices } = &a.ty else {
            return unsupported(node, "a permission agreement law without a record");
        };
        let locals: Vec<_> = (0..imp.locals.len())
            .map(|i| t::LocalId(i as u32))
            .collect();
        let names: Vec<_> = imp.locals.iter().map(|l| l.name.clone()).collect();
        let mut scope = logic::Scope::new(&locals, &[], &names);
        let (target, _) = self.entry_type(node, imp.self_ty, &mut scope)?;
        let mismatch = || {
            super::Unsupported {
            node,
            construct: "the wrong Fungible law",
            diagnostic: Some(super::SourceError {
                file: self.d.file,
                code: crate::codes::PROOF_NOT_FOUND.0,
                message: "this implementation does not establish permission agreement",
                help: "Use two shared borrows of Self at the declared indices and prove `snap!(a) === snap!(b)`.".into(),
            }),
            internal: false,
        }
        };
        if method != "same"
            || !a.perm
            || !b.perm
            || a.mode != c::Mode::Shr
            || b.mode != c::Mode::Shr
            || a.ty != b.ty
            || a.ty != target.core(st)
            || !matches!(&step.params[..], [Slot::Need(0), Slot::Need(1)])
        {
            return Err(mismatch());
        }
        let Some(record) = self.env.records.get(name) else {
            return unsupported(node, "a permission agreement law on an unknown record");
        };
        let args = record
            .indices
            .iter()
            .zip(indices)
            .map(|((x, _), t)| (x.clone(), c::tree::tree(st, *t)))
            .collect::<Vec<_>>();
        let snapshot = self
            .env
            .record_snapshots
            .get(name)
            .expect("the record has a snapshot");
        let shape = holes::subst_under(snapshot, &args);
        let expected = logic::record_equality(
            record,
            shape,
            c::TmTree::Var { x: a.name.clone() },
            c::TmTree::Var { x: b.name.clone() },
        );
        if c::tree::tree(st, *goal) != expected {
            return Err(mismatch());
        }
        Ok(())
    }

    pub(super) fn uniform_record_law(&self, st: &mut Store, imp: &t::ImplDecl) -> bool {
        if !imp.wheres.is_empty()
            || imp
                .type_params
                .iter()
                .any(|p| p.copy || !p.maybe_linear || !p.bounds.is_empty())
            || self.record_law(st, imp).is_err()
        {
            return false;
        }
        let path = self.d.path_of(imp.members[0].1);
        let Some(step) = self.env.steps.get(path) else {
            return false;
        };
        let sig = &step.sig;
        let c::LogicalTy::Perm { indices, .. } = &sig.needs[0].ty else {
            return false;
        };
        // Identity and snapshot parameters are separate arguments.
        let mut seen = std::collections::BTreeSet::new();
        sig.generic.len() == indices.len()
            && indices.iter().all(|index| {
                let c::TmTree::Var { x } = c::tree::tree(st, *index) else {
                    return false;
                };
                sig.generic.iter().any(|(name, _)| name == &x) && seen.insert(x)
            })
    }

    pub(super) fn check_record_contract(&self, f: &t::FnDecl) -> R<()> {
        for (local, ty) in f
            .needs
            .iter()
            .map(|q| (q.local, q.ty))
            .chain(f.gives.iter().map(|q| (q.local, q.ty)))
        {
            if let t::Ty::Adt { path, .. } = self.d.ty(ty)
                && self.record_ty(ty)
                && !self.env.record_laws.contains(self.d.path_of(*path))
            {
                return Err(super::Unsupported {
                    node: f.locals[local.0 as usize].node,
                    construct: "a permission contract without a uniform agreement law",
                    diagnostic: Some(super::SourceError {
                        file: self.d.file,
                        code: crate::codes::PERMISSION_NOT_IN_SCOPE.0,
                        message: "this permission needs a proof of agreement to appear in a contract",
                        help: "Implement Fungible for all indices and prove equality of the two snapshots, or pass the permission explicitly.".into(),
                    }),
                    internal: false,
                });
            }
        }
        Ok(())
    }

    /// The body of the permission step `f`, whose Core signature is `sig`.
    pub(super) fn step_body(
        &self,
        st: &mut Store,
        f: &t::FnDecl,
        names: &[String],
        sig: &c::FnSig,
        b: &t::Block,
    ) -> R<super::Closed> {
        let step = self.step(st, f, names, String::new())?;
        let mut logical = super::contract_locals(self.d, f);
        let mut deeds = Vec::new();
        for (p, slot) in f.params.iter().zip(&step.params) {
            match slot {
                Slot::Generic(_) => logical.push(p.local),
                Slot::Need(i) if sig.needs[*i].perm => {
                    let n = &sig.needs[*i];
                    deeds.push(Live {
                        name: n.name.clone(),
                        ty: n.ty.clone(),
                        mode: n.mode,
                        binding: (f.locals[p.local.0 as usize].name != "_").then_some(p.local),
                    });
                }
                Slot::Need(_) => logical.push(p.local),
            }
        }
        let explicit = sig.needs.len() - f.needs.len();
        for (q, n) in f.needs.iter().zip(&sig.needs[explicit..]) {
            if n.perm {
                deeds.push(Live {
                    name: n.name.clone(),
                    ty: n.ty.clone(),
                    mode: n.mode,
                    binding: (f.locals[q.local.0 as usize].name != "_").then_some(q.local),
                });
            }
        }
        let mut body = StepBody {
            tys: self,
            st,
            gives: &sig.gives,
            names: names.to_vec(),
            logical,
            deeds,
            results: step.results,
            frames: vec![],
            fresh: 0,
            lets: vec![],
            next_id: 0,
            runtime: None,
        };
        let ret = body.block(b)?;
        Ok(body.close(ret, b.tail.as_ref().map_or(b.node, |e| e.node)))
    }
}

impl super::Body<'_> {
    /// A runtime body and an erased one use the same Core call. Transfer
    /// the live entries into the step and keep its updated set. No deed
    /// can remain available in a separate runtime environment.
    pub(super) fn step_call(&mut self, e: &t::Expr, pat: Option<&t::Pat>) -> R<()> {
        let mut names = self.names.clone();
        for r in &self.seg.flow.records {
            if let Some(l) = r.binding {
                names[l.0 as usize].clone_from(&r.name);
            }
        }
        // An immutable pointer parameter already has a snapshot at
        // entry. Its two indices in a contract refer to that binder.
        // A mutable place must keep its current value instead.
        let stable = match &self.tys.d.kind {
            t::DeclKind::Fn(f) => f
                .params
                .iter()
                .filter(|p| {
                    p.mode != t::Mode::Mut
                        && !f.locals[p.local.0 as usize].mutable
                        && matches!(self.tys.d.ty(p.ty), t::Ty::Ptr(_))
                })
                .map(|p| p.local)
                .collect(),
            _ => vec![],
        };
        let parts = self.alias_parts();
        let mut step = StepBody {
            tys: &self.tys,
            st: self.st,
            gives: &[],
            names,
            logical: std::mem::take(&mut self.contract),
            deeds: std::mem::take(&mut self.seg.flow.records),
            results: 0,
            frames: vec![],
            fresh: self.fresh,
            lets: vec![],
            next_id: self.next_id,
            runtime: Some(RuntimeScope { parts, stable }),
        };
        if let Some(p) = pat {
            step.let_(p, e)?;
        } else {
            step.call(e, vec![])?;
        }
        self.contract = step.logical;
        self.seg.flow.records = step.deeds;
        self.fresh = step.fresh;
        self.next_id = step.next_id;
        for (node, frame) in step.frames {
            let Frame::Call { tmp, call } = frame else {
                return unsupported(node, "an unexpected proof in a permission call");
            };
            // Only the logical results survive. Leaving the unit
            // temporary in scope changes the locals at the next join.
            let outer = std::mem::replace(&mut self.at, node);
            self.declare(tmp.clone(), c::Ty::Tuple { elems: vec![] });
            self.write(c::Place::Loc { x: tmp.clone() }, call);
            self.end(&tmp)?;
            self.at = outer;
        }
        Ok(())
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

    // The state of a live permission is available to logical code.
    // Naming that snapshot never adds an entry to the ownership map.
    fn visible(&self) -> Vec<t::LocalId> {
        self.logical
            .iter()
            .copied()
            .chain(self.deeds.iter().filter_map(|r| r.binding))
            .collect()
    }

    fn term(&mut self, e: &t::Expr) -> R<c::TmTree> {
        let logical = self.visible();
        let mut s = logic::Scope::new(&logical, &[], &self.names);
        if let Some(runtime) = &self.runtime {
            s.next_id = Some(self.next_id);
            s.modeled = &runtime.stable;
            s.parts.clone_from(&runtime.parts);
        }
        // A step's pointer parameter denotes the complete current
        // snapshot. Keep both observations, even for zero-sized cells.
        let t = if self.runtime.is_some()
            && matches!(self.tys.d.ty(e.ty), t::Ty::Ptr(_))
            && Self::read_local(e).is_some()
        {
            self.tys.snapshot(e, &mut s)?
        } else {
            self.tys.term(e, &mut s)?
        };
        self.next_id = s.next_id.unwrap_or(self.next_id);
        Ok(match self.lets.is_empty() {
            true => t,
            false => holes::subst_under(&t, &self.lets),
        })
    }

    /// The statements so far around `last`.
    fn close(&mut self, last: c::Stmt, tail: t::NodeId) -> super::Closed {
        let origin = |node| super::Origin {
            node,
            children: vec![],
            implicit_drop: false,
        };
        let mut out = last;
        let mut chain = vec![origin(tail)];
        while let Some((node, f)) = self.frames.pop() {
            // A step call emits both a temporary and an assignment.
            if matches!(f, Frame::Call { .. }) {
                chain.push(origin(node));
            }
            chain.push(origin(node));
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
        chain.reverse();
        (out, chain)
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
            None if self.results == 0 => self.ret(b.node, vec![]),
            None => unsupported(b.node, "a permission step that gives nothing back"),
        }
    }

    /// Look up an available permission. The autoselected owned entry
    /// leaves scope immediately, before looking for another argument.
    fn take_entry<'a>(
        &mut self,
        node: t::NodeId,
        wanted: &c::LogicalTy,
        mode: c::Mode,
        binding: Option<t::LocalId>,
        reserved: impl Iterator<Item = &'a c::LArg> + Clone,
    ) -> R<c::LArg> {
        super::contracts::take_record(
            &mut self.deeds,
            self.tys.d.file,
            node,
            wanted,
            mode,
            binding,
            reserved,
        )
    }

    fn introduce(&mut self, name: String, ty: c::LogicalTy, binding: Option<t::LocalId>) {
        self.deeds.push(Live {
            name,
            ty,
            binding,
            mode: c::Mode::Val,
        });
    }

    fn held(&self, l: t::LocalId) -> Option<&Live> {
        self.deeds.iter().find(|r| r.binding == Some(l))
    }

    fn remove(&mut self, l: t::LocalId) -> Option<Live> {
        let i = self.deeds.iter().position(|r| r.binding == Some(l))?;
        Some(self.deeds.remove(i))
    }

    fn ret(&mut self, node: t::NodeId, mut gives: Vec<c::LArg>) -> R<c::Stmt> {
        for (_, ty) in &self.gives[self.results..] {
            gives.push(self.take_entry(node, ty, c::Mode::Val, None, gives.iter())?);
        }
        Ok(c::Stmt::Ret {
            o: c::Operand::Const { c: c::Const::Unit },
            gives,
        })
    }

    /// The local `e` reads, through a move or a borrow.
    fn read_local(e: &t::Expr) -> Option<t::LocalId> {
        match &e.kind {
            t::ExprKind::Local(l) => Some(*l),
            t::ExprKind::Use { place, .. } | t::ExprKind::Borrow { place, .. } => {
                Self::read_local(place)
            }
            _ => None,
        }
    }

    fn permission(&mut self, a: &t::Expr, mode: c::Mode) -> R<(String, c::LogicalTy)> {
        let Some(l) = Self::read_local(a) else {
            return unsupported(a.node, "a permission argument that is not a local");
        };
        let held = if mode == c::Mode::Val {
            self.remove(l)
        } else {
            self.held(l).cloned()
        };
        held.map(|r| (r.name, r.ty))
            .ok_or_else(|| super::contracts::moved_permission(self.tys.d.file, a.node))
    }

    fn permission_arg(&mut self, a: &t::Expr, mode: c::Mode) -> R<(c::LArg, c::LogicalTy)> {
        if mode == c::Mode::Shr
            && let Some(loan) = super::contracts::field_loan(self.st, self.tys, &self.deeds, a)?
        {
            return Ok((loan.arg, loan.ty));
        }
        let (k, ty) = self.permission(a, mode)?;
        Ok((c::LArg::Perm { k, mode }, ty))
    }

    /// Pass state terms before the owned fields, in declaration order.
    /// The expected result type supplies the stable indices. Core checks
    /// each authority against the supplied state, and returns an equation
    /// for this construction only.
    fn pack(&mut self, e: &t::Expr, expected: &c::LogicalTy) -> R<c::LArg> {
        let (t::ExprKind::Struct { fields, base: None }, c::LogicalTy::Perm { name, indices }) =
            (&e.kind, expected)
        else {
            return unsupported(e.node, "a permission literal without a result type");
        };
        let Some(r) = self.tys.env.records.get(name) else {
            return unsupported(e.node, "a permission literal without a record declaration");
        };
        if !matches!(self.tys.d.ty(e.ty), t::Ty::Adt {path, ..} if self.tys.d.path_of(*path) == name)
            || fields.len()
                != r.values
                    .iter()
                    .filter(|(x, _)| !x.starts_with(SAVED))
                    .count()
                    + r.fields
                        .iter()
                        .filter(|(x, _)| !x.starts_with(EQUATION) && !x.starts_with(EVIDENCE))
                        .count()
        {
            return unsupported(e.node, "a permission literal with another layout");
        }
        let field = |x: &str| match fields.iter().find(|(f, _)| f == x) {
            Some((_, v)) => Ok(v),
            None => unsupported(e.node, "a missing permission field"),
        };
        let mut args = vec![];
        for (x, _) in &r.values {
            let v = if let Some(child) = x.strip_prefix(SAVED) {
                let (k, _) = self.permission(field(child)?, c::Mode::Shr)?;
                c::tree::var(&k)
            } else {
                self.term(field(x)?)?
            };
            args.push(c::LArg::Term {
                t: c::tree::id(self.st, &v),
            });
        }
        let logical = self.visible();
        for (x, ty) in &r.fields {
            if x.starts_with(EQUATION) {
                let id = self.next_id;
                self.next_id += 1;
                args.push(c::LArg::Term {
                    t: c::tree::id(self.st, &c::TmTree::Hole { id }),
                });
                continue;
            }
            let a = field(x.strip_prefix(EVIDENCE).unwrap_or(x))?;
            if matches!(ty, c::LogicalTy::Ty { .. }) {
                let mut scope = logic::Scope::in_body(&logical, &self.names, self.next_id);
                let value = self.tys.term(a, &mut scope)?;
                self.next_id = scope.next_id.unwrap_or(self.next_id);
                let proof = holes::subst_under(&value, &self.lets);
                args.push(c::LArg::Term {
                    t: c::tree::id(self.st, &proof),
                });
                continue;
            }
            let (k, _) = self.permission(a, c::Mode::Val)?;
            args.push(c::LArg::Perm {
                k,
                mode: c::Mode::Val,
            });
        }
        let k = self.fresh("record");
        let eq = self.fresh("equation");
        self.emit_call(
            e.node,
            format!("{name}::new"),
            indices.clone(),
            args,
            vec![k.clone(), eq],
        );
        Ok(c::LArg::Perm {
            k,
            mode: c::Mode::Val,
        })
    }

    /// Opening consumes the record exactly once. The state is projected
    /// from its snapshot, the deeds are new bindings of the generated
    /// rule. In particular a projection on its own cannot create a deed.
    fn open(&mut self, init: &t::Expr, fields: &[(String, t::Pat)]) -> R<()> {
        let (k, c::LogicalTy::Perm { name, indices }) = self.permission(init, c::Mode::Val)? else {
            return unsupported(init.node, "opening a non-record permission");
        };
        let Some(r) = self.tys.env.records.get(&name) else {
            return unsupported(init.node, "opening an opaque permission");
        };
        let binding = |x: &str| match fields.iter().find(|(f, _)| f == x).map(|(_, p)| &p.kind) {
            Some(t::PatKind::Bind {
                local,
                mode: t::BindMode::ByValue,
                sub: None,
            }) => Ok(*local),
            _ => unsupported(init.node, "an unbound field in a permission pattern"),
        };
        let mut subst: Vec<_> = r
            .indices
            .iter()
            .zip(&indices)
            .map(|((x, _), i)| (x.clone(), c::tree::tree(self.st, *i)))
            .collect();
        for (x, _) in &r.values {
            let state = c::TmTree::Field {
                t: Box::new(c::TmTree::Var { x: k.clone() }),
                f: x.clone(),
            };
            subst.push((x.clone(), state.clone()));
            if x.starts_with(SAVED) {
                continue;
            }
            let local = binding(x)?;
            self.logical.push(local);
            self.lets
                .push((self.names[local.0 as usize].clone(), state));
        }
        let mut binds = vec![];
        for (x, ty) in &r.fields {
            if x.starts_with(EQUATION) || x.starts_with(EVIDENCE) {
                binds.push(self.fresh("snapshot"));
                continue;
            }
            let local = binding(x)?;
            let bound = self.names[local.0 as usize].clone();
            let ty = subst_logical(self.st, ty, &subst);
            if matches!(ty, c::LogicalTy::Ty { .. }) {
                self.logical.push(local);
            } else {
                self.introduce(bound.clone(), ty, Some(local));
            }
            // Later proofs name the opened field at its fresh binding.
            subst.push((x.clone(), c::TmTree::Var { x: bound.clone() }));
            binds.push(bound);
        }
        self.emit_call(
            init.node,
            format!("{name}::open"),
            indices,
            vec![c::LArg::Perm {
                k,
                mode: c::Mode::Val,
            }],
            binds,
        );
        Ok(())
    }

    fn let_(&mut self, pat: &t::Pat, init: &t::Expr) -> R<()> {
        let binds: Vec<t::LocalId> = match &pat.kind {
            t::PatKind::Struct {
                fields,
                rest: false,
            } if self.tys.record_ty(init.ty) => {
                return self.open(init, fields);
            }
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
        if self.tys.is_step_call(init) {
            let given = self.call(init, binds.iter().map(|l| Some(*l)).collect())?;
            debug_assert_eq!(given.len(), binds.len());
            return Ok(());
        }
        // a deed moved into another name
        if let ([to], Some(from)) = (binds.as_slice(), Self::read_local(init))
            && let Some(mut d) = self.remove(from)
        {
            self.names[to.0 as usize] = d.name.clone();
            d.binding = Some(*to);
            self.deeds.push(d);
            return Ok(());
        }
        // a proof named: a `let` of Core, its proof found by the search
        // where it is left to it
        if let ([to], t::Ty::Proof(prop)) = (binds.as_slice(), self.tys.d.ty(init.ty)) {
            let logical = self.visible();
            let mut scope = logic::Scope::in_body(&logical, &self.names, self.next_id);
            let value = self.tys.term(init, &mut scope)?;
            let goal = match self.tys.lemma_statement(init, *prop, &value)? {
                Some(statement) => statement,
                None if matches!(self.tys.d.term(*prop).kind, t::ExprKind::Hole)
                    && let Some(statement) =
                        self.tys.projection_statement(self.st, &self.deeds, &value) =>
                {
                    statement
                }
                None => self.tys.term(self.tys.d.term(*prop), &mut scope)?,
            };
            self.next_id = scope.next_id.unwrap_or(self.next_id);
            let bind = |term: c::TmTree| {
                if self.lets.is_empty() {
                    term
                } else {
                    holes::subst_under(&term, &self.lets)
                }
            };
            let goal = c::LogicalTy::Ty {
                r#type: c::tree::id(self.st, &bind(goal)),
            };
            let value = c::tree::id(self.st, &bind(value));
            let x = self.names[to.0 as usize].clone();
            self.frames
                .push((init.node, Frame::Let { x, ty: goal, value }));
            self.logical.push(*to);
            return Ok(());
        }
        // a logical value named: the term it stands for, wherever the
        // body names it
        if let [to] = binds.as_slice()
            && Self::read_local(init).is_none_or(|l| self.held(l).is_none())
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
            let parts = self.results;
            self.call(e, vec![None; parts])?
        } else {
            let parts: Vec<&t::Expr> = match &e.kind {
                t::ExprKind::Tuple(es) => es.iter().collect(),
                _ => vec![e],
            };
            let mut out = vec![];
            for (i, p) in parts.into_iter().enumerate() {
                if matches!(p.kind, t::ExprKind::Struct { .. }) && self.tys.record_ty(p.ty) {
                    let Some((_, ty)) = self.gives.get(i) else {
                        return unsupported(p.node, "an extra permission result");
                    };
                    out.push(self.pack(p, ty)?);
                    continue;
                }
                out.push(match Self::read_local(p).and_then(|l| self.remove(l)) {
                    Some(r) => c::LArg::Perm {
                        k: r.name,
                        mode: c::Mode::Val,
                    },
                    None => {
                        let t = self.proof_or_term(p)?;
                        c::LArg::Term {
                            t: c::tree::id(self.st, &t),
                        }
                    }
                });
            }
            out
        };
        if gives.len() != self.results {
            return unsupported(e.node, "a permission step's result of another shape");
        }
        self.ret(e.node, gives)
    }

    /// A call of a step, its `gives` bound to `binds` where given: the
    /// call's statement is added, and what it gives is returned as
    /// arguments, in order.
    /// Proof arguments and results both have a checked expected type.
    /// Leave an explicit hole for the checker at this exact call or return.
    /// Ordinary logical arguments must still be given before search.
    fn proof_or_term(&mut self, p: &t::Expr) -> R<c::TmTree> {
        if matches!(p.kind, t::ExprKind::Hole) && matches!(self.tys.d.ty(p.ty), t::Ty::Proof(_)) {
            let id = self.next_id;
            self.next_id += 1;
            Ok(c::TmTree::Hole { id })
        } else {
            self.term(p)
        }
    }

    fn call(&mut self, e: &t::Expr, binds: Vec<Option<t::LocalId>>) -> R<Vec<c::LArg>> {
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
        if args.len() != step.params.len() || binds.len() != step.results {
            return unsupported(node, "a step call of another arity");
        }
        // the generic arguments the call states
        let types = if step.from.iter().any(|g| matches!(g, Gen::Type(_))) {
            self.tys.generic_args(node, path, callee, None)?
        } else {
            vec![]
        };
        let mut solved: Vec<(String, Option<c::TmTree>)> = Vec::new();
        for ((x, _), from) in step.sig.generic.iter().zip(&step.from) {
            let value = match from {
                Gen::Type(k) => types.get(*k).cloned(),
                Gen::Identity(k) | Gen::Snapshot(k) => {
                    let Some(&arg) = callee.types.get(*k) else {
                        return unsupported(node, "a step missing its payload type");
                    };
                    Some(if matches!(from, Gen::Identity(_)) {
                        self.tys.permission_identity(node, arg)?
                    } else {
                        self.tys.snapshot_type(node, arg)?
                    })
                }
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
        for (a, slot) in args.iter().zip(&step.params) {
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
                        let (arg, ty) = self.permission_arg(a, need.mode)?;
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
                        largs[*i] = Some(arg);
                    } else {
                        let t = self.proof_or_term(a)?;
                        largs[*i] = Some(c::LArg::Term {
                            t: c::tree::id(self.st, &t),
                        });
                    }
                }
            }
        }
        let Some(explicit) = largs.len().checked_sub(needs.len()) else {
            return unsupported(node, "more contract arguments than step entries");
        };
        // As for runtime calls, infer only from entries the caller
        // actually passes, before any search for omitted arguments.
        for (entry, q) in needs.iter().zip(&step.sig.needs[explicit..]) {
            let t::Entry::Given(arg) = entry else {
                continue;
            };
            let actual = super::contracts::written_type(self.st, self.tys, &self.deeds, arg)?;
            if let Some(c::LogicalTy::Perm { name, indices }) = &actual
                && let c::LogicalTy::Perm {
                    name: wanted,
                    indices: patterns,
                } = &q.ty
                && name == wanted
            {
                for (p, v) in patterns.iter().zip(indices) {
                    let pattern = c::tree::tree(self.st, *p);
                    if matches!(pattern, c::TmTree::Var { .. }) {
                        logic::first_order_match(
                            &pattern,
                            &c::tree::tree(self.st, *v),
                            &mut solved,
                        );
                    }
                }
            }
        }
        let mut indices = vec![];
        let mut subst = vec![];
        for (x, v) in solved {
            let Some(v) = v else {
                return Err(super::Unsupported {
                    node,
                    construct: "an undetermined argument to a permission step",
                    diagnostic: Some(super::SourceError {
                        file: self.tys.d.file,
                        code: crate::codes::UNDETERMINED_NEED.0,
                        message: "the inputs to this step do not determine all permission indices",
                        help: format!(
                            "Specify `{x}` explicitly or pass a permission that determines it."
                        ),
                    }),
                    internal: false,
                });
            };
            indices.push(c::tree::id(self.st, &v));
            subst.push((x, v));
        }
        // Substitution happens only after all explicit arguments have
        // been reserved and every generic has been determined. An omitted
        // permission must never be used to solve a missing index.
        let entries = || needs.iter().enumerate();
        let written = entries().filter(|(_, e)| matches!(e, t::Entry::Given(_)));
        let omitted = entries().filter(|(_, e)| !matches!(e, t::Entry::Given(_)));
        for (i, entry) in written.chain(omitted) {
            let at = explicit + i;
            let q = &step.sig.needs[at];
            if !q.perm || largs[at].is_some() {
                return unsupported(node, "this permission step argument");
            }
            let binding = match entry {
                t::Entry::Perm { mode, ty }
                    if self.tys.record_ty(*ty) && super::mode(*mode) == q.mode =>
                {
                    None
                }
                t::Entry::Given(p) if self.tys.record_ty(p.ty) => {
                    if q.mode == c::Mode::Shr
                        && let Some(loan) =
                            super::contracts::field_loan(self.st, self.tys, &self.deeds, p)?
                    {
                        subst.push((q.name.clone(), c::tree::tree(self.st, loan.snapshot)));
                        largs[at] = Some(loan.arg);
                        continue;
                    }
                    let (x, mode) = super::contracts::written_record(p)?;
                    if mode != q.mode {
                        return unsupported(node, "a record passed in another mode");
                    }
                    Some(x)
                }
                _ => return unsupported(node, "this permission step argument"),
            };
            let wanted = subst_logical(self.st, &q.ty, &subst);
            let arg = self.take_entry(node, &wanted, q.mode, binding, largs.iter().flatten())?;
            if let c::LArg::Perm { k, .. } = &arg {
                subst.push((q.name.clone(), c::TmTree::Var { x: k.clone() }));
            }
            largs[at] = Some(arg);
        }
        let largs = largs
            .into_iter()
            .map(|a| a.ok_or(()))
            .collect::<Result<Vec<_>, ()>>()
            .or_else(|()| unsupported(node, "a step call missing an argument"))?;
        // what it gives, by the names bound
        let mut given = vec![];
        let mut bound = vec![];
        for (i, (g, ty)) in step.sig.gives.iter().enumerate() {
            let written = i.checked_sub(step.results).and_then(|position| {
                callee
                    .record_binds
                    .iter()
                    .find(|(at, _)| *at == position)
                    .map(|(_, x)| *x)
            });
            let b = binds.get(i).unwrap_or(&written);
            let name = match b {
                Some(l) => self.names[l.0 as usize].clone(),
                None => self.fresh("given"),
            };
            subst.push((g.clone(), c::TmTree::Var { x: name.clone() }));
            let ty = subst_logical(self.st, ty, &subst);
            let perm = matches!(ty, c::LogicalTy::Perm { .. });
            if i >= step.results {
                self.introduce(name.clone(), ty, written);
                bound.push(name);
                continue;
            }
            match (b, perm) {
                (Some(l), true) => {
                    self.introduce(name.clone(), ty, Some(*l));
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
        self.emit_call(node, step.callee.clone(), indices, largs, bound);
        Ok(given)
    }

    fn emit_call(
        &mut self,
        node: t::NodeId,
        callee: String,
        indices: Vec<c::Tm>,
        largs: Vec<c::LArg>,
        bound: Vec<String>,
    ) {
        let call = c::RVal::Call {
            f: c::Target {
                callee: c::Callee::Fn { g: callee },
                types: vec![],
                indices,
            },
            args: vec![],
            largs,
            binds: bound,
            apart: vec![],
        };
        let tmp = self.fresh("step");
        self.frames.push((node, Frame::Call { tmp, call }));
    }
}

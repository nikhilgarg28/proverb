//! A walk over the logical terms of a typed tree: what reads the types and
//! calls in them says what it does at each, and has the rest from here.

use super::t;
use t::ExprKind as K;

pub(super) trait Visit<'a> {
    fn tree(&self) -> &'a t::TypedDecl;

    /// A type: an expression's or a pattern's, or one written in it.
    fn ty(&mut self, ty: t::TyId);

    fn call(&mut self, callee: &'a t::Callee);

    fn local(&mut self, _x: t::LocalId) {}

    /// A form this walk does not enter: one of running code, or one a
    /// logical term rarely has.
    fn unread(&mut self);

    fn tys(&mut self, tys: &[t::TyId]) {
        tys.iter().for_each(|u| self.ty(*u));
    }

    fn terms(&mut self, terms: &[t::TermId]) {
        let d = self.tree();
        for e in terms {
            self.expr(d.term(*e));
        }
    }

    fn implementation(&mut self, _path: t::PathId, args: &[t::TyId]) {
        self.tys(args);
    }
    fn impls(&mut self, impls: &'a [t::ImplRef]) {
        for r in impls {
            match r {
                t::ImplRef::Impl {
                    path,
                    args,
                    indices,
                    impls,
                    ..
                } => {
                    self.implementation(*path, args);
                    self.terms(indices);
                    self.impls(impls);
                }
                t::ImplRef::Bound(r, ty) => {
                    self.tys(&r.args);
                    self.ty(*ty);
                }
                t::ImplRef::Builtin { elems, impls, .. } => {
                    self.tys(elems);
                    self.impls(impls);
                }
            }
        }
    }

    fn exprs(&mut self, es: impl IntoIterator<Item = &'a t::Expr>) {
        es.into_iter().for_each(|e| self.expr(e));
    }

    fn block(&mut self, b: &'a t::Block) {
        self.statements(&b.stmts);
        self.exprs(b.tail.as_deref());
    }

    fn statements(&mut self, stmts: &'a [t::Stmt]) {
        for s in stmts {
            match s {
                t::Stmt::Let { pat, init, els, .. } => {
                    self.pat(pat);
                    self.exprs(init);
                    els.iter().for_each(|b| self.block(b));
                }
                t::Stmt::Expr(e) => self.expr(e),
                // a label of asm code, which is running code
                t::Stmt::Label(_) => self.unread(),
            }
        }
    }

    fn pat(&mut self, p: &'a t::Pat) {
        self.ty(p.ty);
        match &p.kind {
            t::PatKind::Any { sub, .. } => self.pat(sub),
            t::PatKind::Bind { sub, .. } => sub.iter().for_each(|p| self.pat(p)),
            t::PatKind::Tuple(ps) | t::PatKind::Variant { fields: ps, .. } => {
                ps.iter().for_each(|p| self.pat(p));
            }
            t::PatKind::Struct { fields, .. } => fields.iter().for_each(|(_, p)| self.pat(p)),
            _ => {}
        }
    }

    fn links(&mut self, links: &'a [t::Link]) {
        for l in links {
            match l {
                t::Link::Test(e) | t::Link::Named { test: e, .. } => self.expr(e),
                t::Link::Let { pat, value } => {
                    self.pat(pat);
                    self.expr(value);
                }
            }
        }
    }

    fn entries(&mut self, entries: &'a [t::Entry]) {
        for e in entries {
            match e {
                t::Entry::Hole => {}
                t::Entry::Given(e) | t::Entry::Passed(e) => self.expr(e),
                t::Entry::Perm { .. } => self.unread(),
            }
        }
    }

    fn proof(&mut self, proof: &'a Option<t::PrimProof>) {
        if let Some(t::PrimProof::Term(e)) = proof {
            self.expr(e);
        }
    }

    fn at(&mut self, _node: t::NodeId) {}
    fn runtime(&mut self, _e: &'a t::Expr) {
        self.unread();
    }
    fn proposition(&mut self, _path: t::PathId, types: &[t::TyId]) {
        self.tys(types);
    }

    fn expr(&mut self, e: &'a t::Expr) {
        self.at(e.node);
        self.ty(e.ty);
        match &e.kind {
            K::AnyMk {
                witnesses,
                impls,
                value,
            } => {
                self.tys(witnesses);
                self.impls(impls);
                self.expr(value);
            }
            K::Lit(_)
            | K::Static(_)
            | K::ConstParam(_)
            | K::Hole
            | K::Names(_)
            | K::Component { .. }
            | K::Final(_)
            | K::Abort => {}
            K::Local(x) => self.local(*x),
            K::FnItem(callee) => self.call(callee),
            K::Handle(e) | K::Constant(e) => self.expr(e),
            K::Call {
                callee,
                args,
                needs,
            } => {
                self.call(callee);
                self.exprs(args);
                self.entries(needs);
            }
            K::Same { callee, args } => {
                self.call(callee);
                self.exprs(args);
            }
            K::Decided { call, by } => {
                self.expr(call);
                self.call(by);
            }
            K::Field { base, .. } | K::Len { base } | K::Deref(base) => self.expr(base),
            K::Index {
                base,
                index,
                via,
                proof,
            } => {
                self.exprs([&**base, &**index]);
                via.iter().for_each(|c| self.call(c));
                self.proof(proof);
            }
            K::Use { place, .. } | K::Borrow { place, .. } => self.expr(place),
            K::Tuple(es) | K::Array(es) => self.exprs(es),
            K::Struct { fields, base } => {
                self.exprs(fields.iter().map(|(_, e)| e));
                self.exprs(base.as_deref());
            }
            K::Variant { fields, .. } => self.exprs(fields),
            K::Prim { args, proof, .. } => {
                self.exprs(args);
                self.proof(proof);
            }
            K::LogicOp { args, .. } | K::Builtin { args, .. } => self.exprs(args),
            K::Size { of, args, .. } => {
                self.ty(*of);
                self.exprs(args.iter().flatten());
            }
            K::Cast { value, proof } => {
                self.expr(value);
                self.proof(proof);
            }
            K::Transport { value, proofs } => {
                self.expr(value);
                self.exprs(proofs);
            }
            K::Block(b) => self.block(b),
            K::If {
                cond, then, els, ..
            } => {
                self.expr(cond);
                self.block(then);
                self.exprs(els.as_deref());
            }
            K::IfLet {
                links, then, els, ..
            } => {
                self.links(links);
                self.block(then);
                self.exprs(els.as_deref());
            }
            K::Match { scrutinee, arms } => {
                self.expr(scrutinee);
                for a in arms {
                    self.pat(&a.pat);
                    self.exprs(&a.guard);
                    self.expr(&a.body);
                }
            }
            K::Matches {
                scrutinee,
                pat,
                guard,
            } => {
                self.expr(scrutinee);
                self.pat(pat);
                self.exprs(guard.as_deref());
            }
            K::Quant { body, .. } => self.expr(body),
            K::Lambda { params, body } => {
                params.iter().for_each(|(_, ty)| self.ty(*ty));
                self.expr(body);
            }
            K::Apply { fun: f, args } | K::ApplyProof { proof: f, args } => {
                self.expr(f);
                self.exprs(args);
            }
            K::PropApp { prop, types, args } => {
                self.proposition(*prop, types);
                self.exprs(args);
            }
            K::PropBuild {
                witnesses, proofs, ..
            } => {
                self.exprs(witnesses);
                self.exprs(proofs);
            }
            K::Prove(e)
            | K::Unfold { call: e }
            | K::Assume(e)
            | K::Decide(e)
            | K::Classical(e)
            | K::Model(e)
            | K::ToInt(e)
            | K::Snap(e)
            | K::Take(e)
            | K::ByProof(e)
            | K::Named { cond: e, .. } => self.expr(e),
            // forms of running code, or ones a logic fn rarely has
            K::IndexRange { .. }
            | K::SequenceWrite { .. }
            | K::FreshField { .. }
            | K::PlaceTuple { .. }
            | K::Repeat { .. }
            | K::Closure(_)
            | K::CallPtr { .. }
            | K::CompoundAssign { .. }
            | K::Assign { .. }
            | K::Loop { .. }
            | K::While { .. }
            | K::WhileLet { .. }
            | K::For { .. }
            | K::TryBlock { .. }
            | K::Continued(_)
            | K::Using { .. }
            | K::Break { .. }
            | K::Continue { .. }
            | K::Return(_)
            | K::Giving { .. }
            | K::Asm(_)
            | K::Jump(_)
            | K::Held { .. }
            | K::Address { .. }
            | K::PointerAddress { .. }
            | K::PointerAt { .. }
            | K::Memory(_)
            | K::Part { .. }
            | K::Sum(_)
            | K::Pointer(_)
            | K::Form(_) => self.runtime(e),
        }
    }
}

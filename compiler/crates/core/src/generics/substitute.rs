//! Simultaneous substitution. A substituted caller term is never traversed
//! again as if it belonged to the callee's binder scope.

use crate::syntax::*;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default, Clone)]
pub struct Substitution {
    pub types: BTreeMap<String, Ty>,
    pub indices: BTreeMap<String, Term>,
}

impl Substitution {
    pub fn term(&self, t: &Term) -> Term {
        match t {
            Term::Var(n) => self.indices.get(n).cloned().unwrap_or_else(|| t.clone()),
            Term::App(f, a) => Term::App(Box::new(self.term(f)), Box::new(self.term(a))),
            _ => t.clone(),
        }
    }
    pub fn ty(&self, t: &Ty) -> Ty {
        match t {
            Ty::Param(n) => self.types.get(n).cloned().unwrap_or_else(|| t.clone()),
            Ty::Apply(n, ts, is) => Ty::Apply(
                n.clone(),
                ts.iter().map(|t| self.ty(t)).collect(),
                is.iter().map(|t| self.term(t)).collect(),
            ),
            Ty::Assoc(n, s, ts, is, m, js) => Ty::Assoc(
                n.clone(),
                Box::new(self.ty(s)),
                ts.iter().map(|t| self.ty(t)).collect(),
                is.iter().map(|t| self.term(t)).collect(),
                m.clone(),
                js.iter().map(|t| self.term(t)).collect(),
            ),
            Ty::Ptr(u) => Ty::Ptr(Box::new(self.ty(u))),
            Ty::Array(u, n) => Ty::Array(Box::new(self.ty(u)), *n),
            Ty::Slice(u) => Ty::Slice(Box::new(self.ty(u))),
            Ty::FnPtr(ps, r) => Ty::FnPtr(
                ps.iter().map(|(m, t)| (*m, self.ty(t))).collect(),
                Box::new(self.ty(r)),
            ),
            Ty::ExternFn(ps, r) => Ty::ExternFn(
                ps.iter().map(|t| self.ty(t)).collect(),
                Box::new(self.ty(r)),
            ),
            Ty::Indexed(n, is) => Ty::Indexed(n.clone(), is.iter().map(|t| self.term(t)).collect()),
            Ty::Perm(n, i) => Ty::Perm(n.clone(), self.term(i)),
            Ty::Ref(i, m, t) => Ty::Ref(self.term(i), *m, Box::new(self.ty(t))),
            _ => t.clone(),
        }
    }
    pub fn application(&self, a: &TraitApplication) -> TraitApplication {
        TraitApplication {
            name: a.name.clone(),
            receiver: self.ty(&a.receiver),
            types: a.types.iter().map(|t| self.ty(t)).collect(),
            indices: a.indices.iter().map(|t| self.term(t)).collect(),
        }
    }
    pub fn target(&self, t: &CallTarget) -> CallTarget {
        match t {
            CallTarget::Function(n, ts, is) => CallTarget::Function(
                n.clone(),
                ts.iter().map(|t| self.ty(t)).collect(),
                is.iter().map(|t| self.term(t)).collect(),
            ),
            CallTarget::Member(a, n, ts, is) => CallTarget::Member(
                Box::new(self.application(a)),
                n.clone(),
                ts.iter().map(|t| self.ty(t)).collect(),
                is.iter().map(|t| self.term(t)).collect(),
            ),
        }
    }
    pub fn operand(&self, o: &Operand) -> Operand {
        match o {
            Operand::FnInstance(t) => Operand::FnInstance(self.target(t)),
            _ => o.clone(),
        }
    }
    pub fn arg(&self, a: &Arg) -> Arg {
        match a {
            Arg::Val(o) => Arg::Val(self.operand(o)),
            _ => a.clone(),
        }
    }
    pub fn rval(&self, r: &RVal) -> RVal {
        match r {
            RVal::Use(o) => RVal::Use(self.operand(o)),
            RVal::Unary(op, o) => RVal::Unary(*op, self.operand(o)),
            RVal::Prim(n, a, b) => RVal::Prim(n.clone(), self.operand(a), self.operand(b)),
            RVal::Call(n, args, ls, bs) => RVal::Call(
                n.clone(),
                args.iter().map(|a| self.arg(a)).collect(),
                ls.clone(),
                bs.clone(),
            ),
            RVal::Instance(t, args, ls, bs) => RVal::Instance(
                self.target(t),
                args.iter().map(|a| self.arg(a)).collect(),
                ls.clone(),
                bs.clone(),
            ),
            RVal::Construct(t, fs) => RVal::Construct(
                self.ty(t),
                fs.iter()
                    .map(|(n, o)| (n.clone(), self.operand(o)))
                    .collect(),
            ),
            RVal::Variant(t, n, os) => RVal::Variant(
                self.ty(t),
                n.clone(),
                os.iter().map(|o| self.operand(o)).collect(),
            ),
            RVal::Struct(n, fs) => RVal::Struct(
                n.clone(),
                fs.iter()
                    .map(|(n, o)| (n.clone(), self.operand(o)))
                    .collect(),
            ),
            RVal::Enum(n, v, os) => RVal::Enum(
                n.clone(),
                v.clone(),
                os.iter().map(|o| self.operand(o)).collect(),
            ),
            RVal::Array(os) => RVal::Array(os.iter().map(|o| self.operand(o)).collect()),
            RVal::CallPtr(o, args) => {
                RVal::CallPtr(self.operand(o), args.iter().map(|a| self.arg(a)).collect())
            }
            RVal::EmptyArray(t) => RVal::EmptyArray(self.ty(t)),
            RVal::ArrayRepeat(o, n) => RVal::ArrayRepeat(self.operand(o), *n),
            RVal::Len(_) | RVal::Deref(..) => r.clone(),
        }
    }
    fn case_arms(&self, arms: &[Arm]) -> Vec<Arm> {
        arms.iter()
            .map(|a| Arm {
                body: self.statement(&a.body),
                ..a.clone()
            })
            .collect()
    }

    pub fn statement(&self, s: &Stmt) -> Stmt {
        match s {
            Stmt::Block(ss) => Stmt::Block(ss.iter().map(|s| self.statement(s)).collect()),
            Stmt::Var(n, t) => Stmt::Var(n.clone(), self.ty(t)),
            Stmt::Assign(p, r) => Stmt::Assign(p.clone(), self.rval(r)),
            Stmt::Ite(o, a, b) => Stmt::Ite(
                self.operand(o),
                Box::new(self.statement(a)),
                Box::new(self.statement(b)),
            ),
            Stmt::LogicalIf(condition, yes, no) => Stmt::LogicalIf(
                condition.clone(),
                Box::new(self.statement(yes)),
                Box::new(self.statement(no)),
            ),
            Stmt::CaseE(o, arms) => Stmt::CaseE(self.operand(o), self.case_arms(arms)),
            Stmt::CasePlace(mode, p, arms) => {
                Stmt::CasePlace(*mode, p.clone(), self.case_arms(arms))
            }
            Stmt::Loop(n, b) => Stmt::Loop(n.clone(), Box::new(self.statement(b))),
            Stmt::ReturnPlace(p, gs) => Stmt::ReturnPlace(p.clone(), gs.clone()),
            Stmt::Ret(o, gs) => Stmt::Ret(self.operand(o), gs.clone()),
            Stmt::Prove(t) => Stmt::Prove(self.term(t)),
            Stmt::Let(n, t) => Stmt::Let(n.clone(), self.term(t)),
            Stmt::Assert(o) => Stmt::Assert(self.operand(o)),
            Stmt::Store(n, o, k) => Stmt::Store(n.clone(), self.operand(o), k.clone()),
            Stmt::DeedStep(step) => match step.as_ref() {
                DeedStep::RuntimeReturn(value, logical, deeds) => Stmt::DeedStep(Box::new(
                    DeedStep::RuntimeReturn(self.operand(value), logical.clone(), deeds.clone()),
                )),
                DeedStep::RuntimeCall(destination, name, args, logical, deeds, results) => {
                    Stmt::DeedStep(Box::new(DeedStep::RuntimeCall(
                        destination.clone(),
                        name.clone(),
                        args.iter().map(|arg| self.arg(arg)).collect(),
                        logical.clone(),
                        deeds.clone(),
                        results.clone(),
                    )))
                }
                DeedStep::RuntimeCallInstance(
                    destination,
                    target,
                    args,
                    logical,
                    deeds,
                    results,
                ) => Stmt::DeedStep(Box::new(DeedStep::RuntimeCallInstance(
                    destination.clone(),
                    self.target(target),
                    args.iter().map(|arg| self.arg(arg)).collect(),
                    logical.clone(),
                    deeds.clone(),
                    results.clone(),
                ))),
                _ => s.clone(),
            },
            Stmt::HoldCall(x, n, args, ls, bs) => Stmt::HoldCall(
                x.clone(),
                n.clone(),
                args.iter().map(|a| self.arg(a)).collect(),
                ls.clone(),
                bs.clone(),
            ),
            Stmt::HoldCallInstance(name, target, args, needs, gives) => Stmt::HoldCallInstance(
                name.clone(),
                self.target(target),
                args.iter().map(|a| self.arg(a)).collect(),
                needs.clone(),
                gives.clone(),
            ),
            Stmt::StepInstance(target, needs, gives) => {
                Stmt::StepInstance(self.target(target), needs.clone(), gives.clone())
            }
            Stmt::EnterInstance(value, enter, exit, place, binds) => Stmt::EnterInstance(
                value.clone(),
                self.target(enter),
                self.target(exit),
                place.clone(),
                binds.clone(),
            ),
            _ => s.clone(),
        }
    }
    /// Instantiate a callable signature without traversing its implementation.
    pub fn signature(&self, f: &FnDecl) -> FnDecl {
        let param = |p: &Param| Param {
            name: p.name.clone(),
            mode: p.mode,
            ty: self.ty(&p.ty),
        };
        FnDecl {
            name: f.name.clone(),
            trusted: f.trusted.clone(),
            intrinsic: f.intrinsic,
            permission_step: f.permission_step,
            deed_contract: f.deed_contract.clone(),
            linkage: f.linkage.clone(),
            params: f.params.iter().map(param).collect(),
            lparams: f.lparams.clone(),
            needs: f.needs.iter().map(param).collect(),
            needs_p: f.needs_p.iter().map(|t| self.term(t)).collect(),
            ret: self.ty(&f.ret),
            gives: f
                .gives
                .iter()
                .map(|(n, t)| (n.clone(), self.ty(t)))
                .collect(),
            gives_p: f.gives_p.iter().map(|t| self.term(t)).collect(),
            typed_postcondition: f.typed_postcondition.as_ref().map(|p| TypedPostcondition {
                entry_range_parameters: p.entry_range_parameters.clone(),
                entry_range_fields: p.entry_range_fields.clone(),
                requirement: p.requirement.clone(),
                models: p.models.iter().map(|t| self.ty(t)).collect(),
                evidence: p.evidence.iter().map(|a| self.application(a)).collect(),
                condition: p.condition.clone(),
                proof: p.proof.clone(),
                proof_arguments: p.proof_arguments.as_ref().map(|a| ProofArguments {
                    models: a.models.iter().map(|t| self.ty(t)).collect(),
                    evidence: a.evidence.iter().map(|b| self.application(b)).collect(),
                }),
            }),
            body: None,
            lresults: f.lresults.clone(),
            ret_mode: f.ret_mode,
        }
    }
    pub fn function(&self, f: &FnDecl) -> FnDecl {
        let mut out = self.signature(f);
        out.body = f.body.as_ref().map(|s| self.statement(s));
        out
    }
}

pub fn type_variables(t: &Ty, out: &mut BTreeSet<String>) {
    match t {
        Ty::Param(n) => {
            out.insert(n.clone());
        }
        Ty::Apply(_, ts, _) => {
            for t in ts {
                type_variables(t, out);
            }
        }
        Ty::Assoc(_, s, ts, _, _, _) => {
            type_variables(s, out);
            for t in ts {
                type_variables(t, out);
            }
        }
        Ty::Ptr(t) | Ty::Array(t, _) | Ty::Slice(t) | Ty::Ref(_, _, t) => type_variables(t, out),
        Ty::FnPtr(ps, r) => {
            type_variables(r, out);
            for (_, t) in ps {
                type_variables(t, out);
            }
        }
        Ty::ExternFn(ps, r) => {
            type_variables(r, out);
            for t in ps {
                type_variables(t, out);
            }
        }
        _ => {}
    }
}
pub fn term_variables(t: &Term, out: &mut BTreeSet<String>) {
    match t {
        Term::Var(n) => {
            out.insert(n.clone());
        }
        Term::App(a, b) => {
            term_variables(a, out);
            term_variables(b, out);
        }
        _ => {}
    }
}
pub fn index_variables(t: &Ty, out: &mut BTreeSet<String>) {
    match t {
        Ty::Apply(_, ts, is) => {
            for t in ts {
                index_variables(t, out);
            }
            for t in is {
                term_variables(t, out);
            }
        }
        Ty::Assoc(_, s, ts, is, _, js) => {
            index_variables(s, out);
            for t in ts {
                index_variables(t, out);
            }
            for t in is.iter().chain(js) {
                term_variables(t, out);
            }
        }
        Ty::Perm(_, i) => term_variables(i, out),
        Ty::Indexed(_, is) => {
            for i in is {
                term_variables(i, out);
            }
        }
        Ty::Ref(i, _, u) => {
            term_variables(i, out);
            index_variables(u, out);
        }
        Ty::Ptr(u) | Ty::Array(u, _) | Ty::Slice(u) => index_variables(u, out),
        Ty::FnPtr(ps, r) => {
            index_variables(r, out);
            for (_, t) in ps {
                index_variables(t, out);
            }
        }
        Ty::ExternFn(ps, r) => {
            index_variables(r, out);
            for t in ps {
                index_variables(t, out);
            }
        }
        _ => {}
    }
}

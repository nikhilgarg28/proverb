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
            Ty::Exist(binders, bounds, body) => self.exist(binders, bounds, body),
            _ => t.clone(),
        }
    }
    /// Binders shadow; a binder that a substituted type mentions is renamed,
    /// as in the Lean model.
    fn exist(&self, binders: &[TypeParameter], bounds: &[ExistBound], body: &Ty) -> Ty {
        let bound = |n: &str| binders.iter().any(|b| b.name == n);
        let mut inner = Substitution {
            types: self
                .types
                .iter()
                .filter(|(n, _)| !bound(n))
                .map(|(n, t)| (n.clone(), t.clone()))
                .collect(),
            indices: self.indices.clone(),
        };
        let mut incoming = BTreeSet::new();
        for t in inner.types.values() {
            type_variables(t, &mut incoming);
        }
        let mut used: BTreeSet<String> = incoming.clone();
        used.extend(inner.types.keys().cloned());
        used.extend(binders.iter().map(|b| b.name.clone()));
        let mut all_free = BTreeSet::new();
        type_variables(body, &mut all_free);
        for b in bounds {
            type_variables(&b.receiver, &mut all_free);
            for t in &b.types {
                type_variables(t, &mut all_free);
            }
        }
        used.extend(all_free);
        let mut renamed = Vec::with_capacity(binders.len());
        for b in binders {
            if incoming.contains(&b.name) {
                let mut n = format!("{}'", b.name);
                while used.contains(&n) {
                    n.push('\'');
                }
                used.insert(n.clone());
                inner.types.insert(b.name.clone(), Ty::Param(n.clone()));
                renamed.push(TypeParameter {
                    name: n,
                    ..b.clone()
                });
            } else {
                renamed.push(b.clone());
            }
        }
        Ty::Exist(
            renamed,
            bounds
                .iter()
                .map(|b| ExistBound {
                    name: b.name.clone(),
                    receiver: inner.ty(&b.receiver),
                    types: b.types.iter().map(|t| inner.ty(t)).collect(),
                })
                .collect(),
            Box::new(inner.ty(body)),
        )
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
            RVal::ExistIntro(t, ws, o) => RVal::ExistIntro(
                self.ty(t),
                ws.iter().map(|w| self.ty(w)).collect(),
                self.operand(o),
            ),
            RVal::ExistPacked(t, c, o) => RVal::ExistPacked(self.ty(t), self.ty(c), self.operand(o)),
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
            Stmt::EnterInstance(value, enter, exit, place, binds) => Stmt::EnterInstance(
                value.clone(),
                self.target(enter),
                self.target(exit),
                place.clone(),
                binds.clone(),
            ),
            Stmt::ExistOpen(t, names, x, o, body) => {
                // the opened names shadow; the checker rejects names already in scope
                let mut inner = self.clone();
                inner.types.retain(|n, _| !names.contains(n));
                Stmt::ExistOpen(
                    self.ty(t),
                    names.clone(),
                    x.clone(),
                    self.operand(o),
                    Box::new(inner.statement(body)),
                )
            }
            Stmt::ExistOpenAt(t, names, x, m, p, body) => {
                let mut inner = self.clone();
                inner.types.retain(|n, _| !names.contains(n));
                Stmt::ExistOpenAt(
                    self.ty(t),
                    names.clone(),
                    x.clone(),
                    *m,
                    p.clone(),
                    Box::new(inner.statement(body)),
                )
            }
            Stmt::ExistOpened(t, c, names, x, o, body) => Stmt::ExistOpened(
                self.ty(t),
                self.ty(c),
                names.clone(),
                x.clone(),
                match o {
                    crate::syntax::ExistSource::Value(o) => {
                        crate::syntax::ExistSource::Value(self.operand(o))
                    }
                    held => held.clone(),
                },
                Box::new(self.statement(body)),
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
            resource_step: f.resource_step,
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
    fn member_signature(&self, m: &GenericFnDecl) -> GenericFnDecl {
        GenericFnDecl {
            parameters: m.parameters.clone(),
            bounds: m.bounds.iter().map(|b| self.application(b)).collect(),
            equalities: m
                .equalities
                .iter()
                .map(|(a, b)| (self.ty(a), self.ty(b)))
                .collect(),
            definition: self.signature(&m.definition),
            logical: m.logical,
        }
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
        Ty::Exist(binders, bounds, body) => {
            let mut inner = BTreeSet::new();
            type_variables(body, &mut inner);
            for b in bounds {
                type_variables(&b.receiver, &mut inner);
                for t in &b.types {
                    type_variables(t, &mut inner);
                }
            }
            out.extend(
                inner
                    .into_iter()
                    .filter(|n| !binders.iter().any(|b| b.name == *n)),
            );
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
        Ty::Exist(_, bounds, body) => {
            index_variables(body, out);
            for b in bounds {
                index_variables(&b.receiver, out);
                for t in &b.types {
                    index_variables(t, out);
                }
            }
        }
        _ => {}
    }
}

/// The result is signature-only. Runtime bodies retain their original scoped
/// binders and are instantiated with a single simultaneous substitution.
pub fn fresh_signature(
    m: &GenericFnDecl,
    mut avoid_types: BTreeSet<String>,
    mut avoid_terms: BTreeSet<String>,
) -> GenericFnDecl {
    let mut next = 0;
    let mut fresh = |used: &mut BTreeSet<String>| loop {
        let n = format!("$generic {next}");
        next += 1;
        if !used.contains(&format!("final {n}")) && used.insert(n.clone()) {
            break n;
        }
    };
    avoid_types.extend(m.parameters.iter().map(|p| p.name.clone()));
    let f = &m.definition;
    for t in std::iter::once(&f.ret)
        .chain(f.params.iter().map(|p| &p.ty))
        .chain(f.needs.iter().map(|p| &p.ty))
        .chain(f.gives.iter().map(|(_, t)| t))
        .chain(
            m.bounds
                .iter()
                .flat_map(|b| std::iter::once(&b.receiver).chain(&b.types)),
        )
        .chain(m.equalities.iter().flat_map(|(a, b)| [a, b]))
    {
        type_variables(t, &mut avoid_types);
        index_variables(t, &mut avoid_terms);
    }
    for t in f
        .needs_p
        .iter()
        .chain(&f.gives_p)
        .chain(m.bounds.iter().flat_map(|b| &b.indices))
    {
        term_variables(t, &mut avoid_terms);
    }
    let binders: Vec<_> = f
        .lparams
        .iter()
        .chain(&f.lresults)
        .chain(f.params.iter().map(|p| &p.name))
        .chain(f.needs.iter().map(|p| &p.name))
        .chain(f.gives.iter().map(|(n, _)| n))
        .cloned()
        .collect();
    avoid_terms.extend(binders.iter().cloned());
    avoid_terms.insert("result".into());
    let mut subst = Substitution::default();
    for p in &m.parameters {
        subst
            .types
            .insert(p.name.clone(), Ty::Param(fresh(&mut avoid_types)));
    }
    let mut renaming = BTreeMap::new();
    for n in binders {
        let new = fresh(&mut avoid_terms);
        subst.indices.insert(n.clone(), Term::Var(new.clone()));
        renaming.insert(n, new);
    }
    for p in f.params.iter().chain(&f.needs) {
        subst.indices.insert(
            format!("final {}", p.name),
            Term::Var(format!("final {}", renaming[&p.name])),
        );
    }
    let mut out = subst.member_signature(m);
    for p in &mut out.parameters {
        if let Ty::Param(n) = &subst.types[&p.name] {
            p.name = n.clone();
        }
    }
    let f = &mut out.definition;
    for n in f.lparams.iter_mut().chain(&mut f.lresults) {
        *n = renaming[n].clone();
    }
    for p in f.params.iter_mut().chain(&mut f.needs) {
        p.name = renaming[&p.name].clone();
    }
    for (n, _) in &mut f.gives {
        *n = renaming[n].clone();
    }
    out
}

pub fn substitute_parent(parent: &Substitution, m: &GenericFnDecl) -> GenericFnDecl {
    let mut types: BTreeSet<_> = parent.types.keys().cloned().collect();
    let mut indices: BTreeSet<_> = parent.indices.keys().cloned().collect();
    for t in parent.types.values() {
        type_variables(t, &mut types);
        index_variables(t, &mut indices);
    }
    for t in parent.indices.values() {
        term_variables(t, &mut indices);
    }
    parent.member_signature(&fresh_signature(m, types, indices))
}

/// Separate a shape's ordinary type structure from its logical arguments.
/// Each occurrence takes its own slot, so a shared declaration preserves
/// both equal and unequal arguments through its applications.
pub(super) fn abstract_indices(ty: &Ty) -> (Ty, Vec<(String, Term)>) {
    fn map(ty: &Ty, slot: &mut impl FnMut(&Term) -> Term) -> Ty {
        match ty {
            Ty::Apply(name, types, keys) => Ty::Apply(
                name.clone(),
                types.iter().map(|ty| map(ty, slot)).collect(),
                keys.iter().map(slot).collect(),
            ),
            Ty::Assoc(trait_, receiver, types, keys, member, arguments) => Ty::Assoc(
                trait_.clone(),
                Box::new(map(receiver, slot)),
                types.iter().map(|ty| map(ty, slot)).collect(),
                keys.iter().map(&mut *slot).collect(),
                member.clone(),
                arguments.iter().map(slot).collect(),
            ),
            Ty::Indexed(name, keys) => Ty::Indexed(name.clone(), keys.iter().map(slot).collect()),
            Ty::Perm(name, key) => Ty::Perm(name.clone(), slot(key)),
            Ty::Ref(key, exclusive, referent) => {
                Ty::Ref(slot(key), *exclusive, Box::new(map(referent, slot)))
            }
            Ty::Ptr(ty) => Ty::Ptr(Box::new(map(ty, slot))),
            Ty::Array(ty, len) => Ty::Array(Box::new(map(ty, slot)), *len),
            Ty::Slice(ty) => Ty::Slice(Box::new(map(ty, slot))),
            Ty::FnPtr(params, ret) => Ty::FnPtr(
                params
                    .iter()
                    .map(|(mode, ty)| (*mode, map(ty, slot)))
                    .collect(),
                Box::new(map(ret, slot)),
            ),
            Ty::ExternFn(params, ret) => Ty::ExternFn(
                params.iter().map(|ty| map(ty, slot)).collect(),
                Box::new(map(ret, slot)),
            ),
            _ => ty.clone(),
        }
    }
    let mut arguments = Vec::new();
    let shape = map(ty, &mut |key| {
        let name = format!("$shape slot {}", arguments.len());
        arguments.push((name.clone(), key.clone()));
        Term::Var(name)
    });
    (shape, arguments)
}

//! What blocks and forms with branches hand on (`fn.contract.tail`): the
//! entries that their last calls give enter the scope the form stands in.
use super::*;

/// An entry on its way out of the forms around the calls that give it.
pub(super) struct Passing {
    pub(super) ty: t::TyId,
    /// The call on the first path that gives it, and its position there.
    call: (u32, usize),
    from: Vec<Source>,
    /// The form with branches it left last. A proof is one again after
    /// each, about that form's value.
    merged: Option<u32>,
}

impl Passing {
    /// Where a form around this one takes the entry from, for a branch that
    /// gives it.
    fn sources(self, proof: bool) -> Vec<Source> {
        match self.merged {
            Some(form) if proof => vec![Source::Form(form, self.from)],
            _ => self.from,
        }
    }
}

/// Where a path takes an entry from.
enum Source {
    /// The local that the path's last call gives it to.
    Call(t::LocalId),
    /// A proof that a form with branches at the path's end hands on.
    Form(u32, Vec<Source>),
}

impl<'a> Emit<'a> {
    /// The entries that `e` leaves in scope where it stands. A form's are
    /// taken from it, for the form around it. Of proofs, only those that a
    /// `let` names come to anything.
    pub(super) fn passed_from(&mut self, e: &t::Expr) -> Vec<Passing> {
        let given = match &e.kind {
            t::ExprKind::Call { callee, .. } => &callee.outputs,
            t::ExprKind::CallPtr { outputs, .. } => outputs,
            _ => return self.passing.remove(&e.node.0).unwrap_or_default(),
        };
        let outputs = given.iter().filter(|(_, g)| !g.at_release);
        outputs
            .map(|(position, g)| Passing {
                ty: g.ty,
                call: (e.node.0, *position),
                from: vec![Source::Call(g.local)],
                merged: None,
            })
            .collect()
    }

    /// Whether the call `n` ends a branch of a form of which a `let` names
    /// a proof.
    pub(super) fn ends_a_named_form(&self, n: Node<'a>) -> bool {
        self.body.passed_names.iter().any(|p| {
            let mut ends = false;
            if self.names_proof(p) {
                crate::check::each_last(self.node(p.form), &mut |e| {
                    ends |= crate::check::outermost_call(e).index() == n.index();
                });
            }
            ends
        })
    }

    fn names_proof(&self, p: &crate::check::PassedName) -> bool {
        let local = self.body.locals.get(&p.token);
        local.is_some_and(|l| matches!(self.view.kind(l.ty), Kind::Proof))
    }

    /// The positions of the proofs among the entries that `sig` gives.
    pub(super) fn given_proofs(&self, sig: &'a FnSig) -> impl Iterator<Item = usize> + use<'a> {
        let file = &self.resolved.world.file(sig.file).parsed;
        crate::items::contract_entries(file.tree.node(sig.node), K::Gives)
            .enumerate()
            .filter(|(_, entry)| entry.child(K::ProofType).is_some())
            .map(|(position, _)| position)
    }

    /// The block `n` of a form that hands on what its last expression gives.
    /// The body of a function or a loop is not one: what its last call gives
    /// stays with that call.
    pub(super) fn passing_block(&mut self, n: Node<'a>) -> R<t::Block> {
        let first = self.locals.len();
        let block = self.block(n)?;
        if let Some(tail) = &block.tail {
            let mut list = self.passed_from(tail);
            // the checker refuses the name of a proof that ends here
            list.retain(|p| self.passes_proof(p) || self.outlives(p.ty, first));
            self.pass_on(n.index(), list);
        }
        Ok(block)
    }

    fn passes_proof(&self, p: &Passing) -> bool {
        matches!(self.tys[p.ty.0 as usize], t::Ty::Proof(_))
    }

    pub(super) fn pass_on(&mut self, form: u32, list: Vec<Passing>) {
        if !list.is_empty() {
            self.passing.insert(form, list);
        }
    }

    /// Hand on what every branch of `form` that reaches its end gives alike
    /// (`fn.contract.tail.branches`).
    pub(super) fn branches_pass_on(&mut self, form: u32, kind: &t::ExprKind) {
        let never = |e: &Self, ty: t::TyId| e.tys[ty.0 as usize] == t::Ty::Never;
        let mut lists = vec![];
        match kind {
            t::ExprKind::If { then, els, .. } | t::ExprKind::IfLet { then, els, .. } => {
                let list = self.passing.remove(&then.node.0).unwrap_or_default();
                if !never(self, then.ty) {
                    lists.push(list);
                }
                match els {
                    Some(els) => {
                        let list = self.passed_from(els);
                        if !never(self, els.ty) {
                            lists.push(list);
                        }
                    }
                    None => return,
                }
            }
            t::ExprKind::Match { arms, .. } => {
                for arm in arms {
                    let list = self.passed_from(&arm.body);
                    if !never(self, arm.body.ty) {
                        lists.push(list);
                    }
                }
            }
            _ => return,
        }
        // proofs and the others are looked at apart
        let mut all = vec![];
        for proofs in [true, false] {
            let part = lists.iter_mut().map(|list| {
                let (part, rest) = (std::mem::take(list).into_iter())
                    .partition(|p| matches!(self.tys[p.ty.0 as usize], t::Ty::Proof(_)) == proofs);
                *list = rest;
                part
            });
            all.extend(self.given_alike(form, part.collect(), proofs));
        }
        self.pass_on(form, all);
    }

    /// What each of the `lists` gives, if that is the same for all. What
    /// the `proofs` prove is compared in elaboration, which knows it.
    fn given_alike(&self, form: u32, lists: Vec<Vec<Passing>>, proofs: bool) -> Vec<Passing> {
        let mut lists = lists.into_iter();
        let Some(all) = lists.next() else {
            return vec![];
        };
        let mut all: Vec<Passing> = (all.into_iter())
            .map(|p| Passing {
                ty: p.ty,
                call: p.call,
                from: p.sources(proofs),
                merged: Some(form),
            })
            .collect();
        for list in lists {
            let same = all.len() == list.len()
                && (all.iter().zip(&list)).all(|(a, b)| proofs || self.same_entry(a.ty, b.ty));
            if !same {
                return vec![];
            }
            for (a, b) in all.iter_mut().zip(list) {
                a.from.extend(b.sources(proofs));
            }
        }
        all
    }

    /// Declare the locals for what the `let` around `form` names.
    pub(super) fn name_passed_on(&mut self, form: u32) -> R<()> {
        let names: Vec<_> = self
            .body
            .passed_names
            .iter()
            .filter(|p| p.form == form)
            .copied()
            .collect();
        if names.is_empty() {
            return Ok(());
        }
        for p in self.passing.remove(&form).unwrap_or_default() {
            let name = names.iter().find(|n| (n.call, n.position) == p.call);
            let name = name.map(|n| n.token);
            if name.is_some() || !self.passes_proof(&p) {
                self.declare_passed(form, p, name);
            }
        }
        for n in names {
            if !self.local_index.contains_key(&n.token) {
                let token = self.node(n.token);
                return unsupported(
                    token,
                    "a `let` naming a proof that more than one branch gives",
                );
            }
        }
        Ok(())
    }

    fn declare_passed(&mut self, form: u32, p: Passing, name: Option<u32>) {
        let local = match name {
            Some(token) => {
                let token = self.node(token);
                let mutable = self.written_mut(token);
                self.declare(token, token.text(self.text), p.ty, mutable)
            }
            None => {
                let at = self.node(form);
                self.declare(at, "_", p.ty, false)
            }
        };
        self.take_from(form, local, p.ty, p.from);
    }

    /// `local`, of type `ty`, takes at `form` what each of `from` gives.
    fn take_from(&mut self, form: u32, local: t::LocalId, ty: t::TyId, from: Vec<Source>) {
        let mut locals = Vec::with_capacity(from.len());
        for source in from {
            locals.push(match source {
                Source::Call(local) => local,
                Source::Form(inner, from) => {
                    let at = self.node(inner);
                    let local = self.declare(at, "_", ty, false);
                    self.take_from(inner, local, ty, from);
                    local
                }
            });
        }
        self.passed_on.push(t::PassedOn {
            form: t::NodeId(form),
            local,
            from: locals,
        });
    }

    /// Every entry handed on in the body, those without a name declared now.
    pub(super) fn take_passed_on(&mut self) -> Vec<t::PassedOn> {
        for (form, list) in std::mem::take(&mut self.passing) {
            for p in list
                .into_iter()
                .filter(|p| !self.passes_proof(p))
                .collect::<Vec<_>>()
            {
                self.declare_passed(form, p, None);
            }
        }
        let mut out = std::mem::take(&mut self.passed_on);
        out.sort_by_key(|p| p.form);
        out
    }

    /// Whether the type `ty` speaks only of what is declared before the
    /// local `first` and does not change, so that it reads the same after a
    /// form that starts there.
    pub(super) fn outlives(&self, ty: t::TyId, first: usize) -> bool {
        let (parts, indices) = self.type_parts(ty);
        parts.iter().all(|&p| self.outlives(p, first))
            && indices.iter().all(|&i| {
                let mut e = &self.terms[i.0 as usize];
                while let t::ExprKind::Field { base, .. } = &e.kind {
                    e = base;
                }
                match &e.kind {
                    t::ExprKind::Local(l) => {
                        (l.0 as usize) < first && !self.locals[l.0 as usize].mutable
                    }
                    t::ExprKind::Lit(_) => true,
                    _ => false,
                }
            })
    }

    /// Whether two paths give the same entry: one type, whose indices name
    /// the same values.
    fn same_entry(&self, a: t::TyId, b: t::TyId) -> bool {
        if a == b {
            return true;
        }
        let head = |ty: t::TyId| match &self.tys[ty.0 as usize] {
            t::Ty::Adt { path, .. } => Some(Some(*path)),
            t::Ty::Tuple(_) => Some(None),
            _ => None,
        };
        let ((ps, is), (qs, js)) = (self.type_parts(a), self.type_parts(b));
        head(a).is_some()
            && head(a) == head(b)
            && ps.len() == qs.len()
            && is.len() == js.len()
            && ps.iter().zip(&qs).all(|(&p, &q)| self.same_entry(p, q))
            && is
                .iter()
                .zip(&js)
                .all(|(i, j)| same_term(&self.terms[i.0 as usize], &self.terms[j.0 as usize]))
    }

    /// The types and the index terms that `ty` is made of.
    fn type_parts(&self, ty: t::TyId) -> (Vec<t::TyId>, Vec<t::TermId>) {
        use t::Ty as T;
        match &self.tys[ty.0 as usize] {
            T::Tuple(parts) => (parts.clone(), vec![]),
            T::Dependent { parts, .. } => (parts.clone(), vec![]),
            T::Array { elem, .. } => (vec![*elem], vec![]),
            T::Slice(t) | T::Ptr(t) | T::Snap(t) => (vec![*t], vec![]),
            T::Adt { args, indices, .. } | T::Assoc { args, indices, .. } => {
                (args.clone(), indices.clone())
            }
            T::FnPtr {
                params,
                ret,
                needs,
                gives,
                ..
            } => {
                let entries = needs.iter().map(|(_, ty)| ty).chain(gives);
                (
                    params.iter().chain([ret]).chain(entries).copied().collect(),
                    vec![],
                )
            }
            T::Arrow { param, ret } => (vec![*param, *ret], vec![]),
            T::Proof(p) => (vec![], vec![*p]),
            _ => (vec![], vec![]),
        }
    }
}

fn same_term(a: &t::Expr, b: &t::Expr) -> bool {
    use t::ExprKind as K;
    match (&a.kind, &b.kind) {
        (K::Local(x), K::Local(y)) => x == y,
        (K::Lit(x), K::Lit(y)) => x == y,
        (K::Field { base: x, field: f }, K::Field { base: y, field: g }) => {
            f == g && same_term(x, y)
        }
        _ => false,
    }
}

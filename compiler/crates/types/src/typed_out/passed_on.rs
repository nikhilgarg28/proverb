//! What blocks and forms with branches hand on (`fn.contract.tail`): the
//! entries that their last calls give enter the scope the form stands in.
use super::*;

/// An entry on its way out of the forms around the calls that give it.
pub(super) struct Passing {
    pub(super) ty: t::TyId,
    /// The call on the first path that gives it, and its position there.
    call: (u32, usize),
    /// The local each path's call gives it to.
    from: Vec<t::LocalId>,
}

impl<'a> Emit<'a> {
    /// The entries other than proofs that `e` leaves in scope where it
    /// stands. A form's are taken from it, for the form around it.
    pub(super) fn passed_from(&mut self, e: &t::Expr) -> Vec<Passing> {
        let given = match &e.kind {
            t::ExprKind::Call { callee, .. } => &callee.outputs,
            t::ExprKind::CallPtr { outputs, .. } => outputs,
            _ => return self.passing.remove(&e.node.0).unwrap_or_default(),
        };
        let outputs = given.iter().filter(|(_, g)| {
            !g.at_release && !matches!(self.tys[g.ty.0 as usize], t::Ty::Proof(_))
        });
        outputs
            .map(|(position, g)| Passing {
                ty: g.ty,
                call: (e.node.0, *position),
                from: vec![g.local],
            })
            .collect()
    }

    /// The block `n` of a form that hands on what its last expression gives.
    /// The body of a function or a loop is not one: what its last call gives
    /// stays with that call.
    pub(super) fn passing_block(&mut self, n: Node<'a>) -> R<t::Block> {
        let first = self.locals.len();
        let block = self.block(n)?;
        if let Some(tail) = &block.tail {
            let mut list = self.passed_from(tail);
            list.retain(|p| self.outlives(p.ty, first));
            self.pass_on(n.index(), list);
        }
        Ok(block)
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
        let mut lists = lists.into_iter();
        let Some(mut all) = lists.next() else {
            return;
        };
        for list in lists {
            let same = all.len() == list.len()
                && all
                    .iter()
                    .zip(&list)
                    .all(|(a, b)| self.same_entry(a.ty, b.ty));
            if !same {
                return;
            }
            for (a, b) in all.iter_mut().zip(list) {
                a.from.extend(b.from);
            }
        }
        self.pass_on(form, all);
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
            self.declare_passed(form, p, name);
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
        self.passed_on.push(t::PassedOn {
            form: t::NodeId(form),
            local,
            from: p.from,
        });
    }

    /// Every entry handed on in the body, those without a name declared now.
    pub(super) fn take_passed_on(&mut self) -> Vec<t::PassedOn> {
        for (form, list) in std::mem::take(&mut self.passing) {
            for p in list {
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

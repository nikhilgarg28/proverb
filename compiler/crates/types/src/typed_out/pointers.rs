//! Function pointer types and calls through them (`fn.pointer`).
use super::*;

impl<'a> Emit<'a> {
    fn lent(&self, p: Ty) -> (Mode, Ty) {
        match self.view.kind(p) {
            Kind::Lent(p, true) => (Mode::Mut, p),
            Kind::Lent(p, false) => (Mode::Shr, p),
            _ => (Mode::Val, p),
        }
    }

    /// The type `fn(..) -> ret needs(..) gives(..)` with the parameters and
    /// entries in `list`.
    pub(super) fn pointer_ty(
        &mut self,
        at: Node<'_>,
        (list, ret, ext): (crate::ty::List, Ty, bool),
        args: Option<&[t::TyId]>,
    ) -> R<t::Ty> {
        let (mut modes, mut params) = (vec![], vec![]);
        let (mut needs, mut gives) = (vec![], vec![]);
        for p in self.view.list(list).to_vec() {
            let Kind::Entry(entry, given) = self.view.kind(p) else {
                let (m, p) = self.lent(p);
                modes.push(mode(m));
                params.push(self.ty_in(at, p, args)?);
                continue;
            };
            let (m, declared) = self.lent(entry);
            if self.view.kind(declared) == Kind::Proof {
                return unsupported(at, "a proof in the contract of a function pointer type");
            }
            let ty = self.ty_in(at, declared, args)?;
            match (given, m) {
                (true, Mode::Val) => gives.push(ty),
                (true, _) => return unsupported(at, "a borrowed entry in `gives`"),
                (false, Mode::Shr) => {
                    self.shared_parts(declared, ty, &mut vec![], &mut |part, _| {
                        needs.push((t::Mode::Shr, part));
                    });
                }
                (false, _) => needs.push((mode(m), ty)),
            }
        }
        let ret = self.ty_in(at, ret, args)?;
        if ext {
            if !needs.is_empty() || !gives.is_empty() {
                return unsupported(at, "a contract of an `extern fn` pointer type");
            }
            return Ok(t::Ty::ExternFn { modes, params, ret });
        }
        Ok(t::Ty::FnPtr {
            modes,
            params,
            ret,
            needs,
            gives,
        })
    }

    /// The pointer that the call `n` goes through, and its type's list.
    pub(super) fn pointer_callee(&self, n: Node<'a>) -> Option<(Node<'a>, crate::ty::List)> {
        if n.kind() != K::CallExpr {
            return None;
        }
        let f = n.children().find(|c| !c.is_token())?;
        match self.view.kind(*self.body.exprs.get(&f.index())?) {
            Kind::FnPtr(list, ..) => Some((f, list)),
            _ => None,
        }
    }

    /// The call `n` of the pointer `f`, whose type lists `list`.
    pub(super) fn call_pointer(
        &mut self,
        n: Node<'a>,
        f: Node<'a>,
        list: crate::ty::List,
    ) -> R<t::ExprKind> {
        let (mut params, mut entries, mut given) = (vec![], vec![], vec![]);
        for &p in self.view.list(list) {
            match self.view.kind(p) {
                Kind::Entry(t, false) => entries.push(t),
                Kind::Entry(t, true) => given.push(t),
                _ => params.push(p),
            }
        }
        let written: Vec<Node<'a>> = match n.child(K::Args) {
            Some(list) => list.children().filter(|c| !c.is_token()).collect(),
            None => Vec::new(),
        };
        if written.len() != params.len() {
            return unsupported(n, "a call with a different number of arguments");
        }
        let args = written
            .into_iter()
            .zip(params)
            .map(|(a, p)| self.argument(a, self.lent(p).0))
            .collect::<R<Vec<_>>>()?;
        let slots = match self.givens.take() {
            Some((at, slots)) if at == n.index() => slots,
            other => {
                self.givens = other;
                vec![]
            }
        };
        let mut needs = vec![];
        for (i, entry) in entries.into_iter().enumerate() {
            let (m, declared) = self.lent(entry);
            let ty = self.ty(n, declared)?;
            let written = slots.get(i).copied().flatten();
            let written = written.filter(|a| a.kind() != K::Hole);
            let explicit = written.and_then(|a| self.permission_local(a));
            if let (Some(arg), None) = (written, explicit) {
                let parts = (m == Mode::Shr).then_some(declared);
                self.pass_written(arg, m, ty, parts, &mut needs)?;
                continue;
            }
            let mut emit = |ty, path: &[(t::TyId, u32)]| {
                needs.push(t::Entry::Perm {
                    ty,
                    explicit,
                    mode: mode(m),
                    projection: (!path.is_empty()).then(|| path.into()),
                });
            };
            if m == Mode::Shr {
                self.shared_parts(declared, ty, &mut vec![], &mut emit);
            } else {
                emit(ty, &[]);
            }
        }
        let names: Vec<Option<Node<'a>>> = match self.pointer_binds.take() {
            Some((at, list)) if at == n.index() => list
                .children()
                .filter(|c| matches!(c.kind(), K::Ident | K::Underscore))
                .map(|c| (c.kind() == K::Ident).then_some(c))
                .collect(),
            other => {
                self.pointer_binds = other;
                vec![]
            }
        };
        let mut outputs = vec![];
        for (i, ty) in given.into_iter().enumerate() {
            let ty = self.ty(n, ty)?;
            let local = match names.get(i).copied().flatten() {
                Some(name) => {
                    let mutable = self.written_mut(name);
                    self.declare(name, name.text(self.text), ty, mutable)
                }
                None => self.declare(n, "_", ty, false),
            };
            outputs.push((
                i,
                t::Give {
                    local,
                    ty,
                    at_release: false,
                },
            ));
        }
        Ok(t::ExprKind::CallPtr {
            f: Box::new(self.value(f)?),
            args,
            needs,
            outputs,
        })
    }

    /// Whether the address of `sig` is one that its pointer type calls: a
    /// pointer type passes `needs(&(A, B))` as `A` and `B`, and so does a
    /// function that does not name the entry.
    pub(super) fn addressable(&self, sig: &FnSig) -> bool {
        !sig.needs.iter().any(|entry| {
            let Some(slot) = entry.permission else {
                return false;
            };
            let typed = &sig.contract_tys[slot];
            entry.label.is_some()
                && typed.mode == Mode::Shr
                && matches!(self.view.kind(typed.ty), Kind::Tuple(l) if !self.view.list(l).is_empty())
        })
    }
}

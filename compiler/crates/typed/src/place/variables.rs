//! A variable splice carries the identity of one constructor call. Its
//! name is diagnostic only. The same handle can be bound in several
//! placements of a quotation, each with its own local in the result.

use super::*;

#[derive(Default)]
pub(super) struct Bindings {
    active: HashMap<u32, LocalId>,
    undo: Vec<(u32, Option<LocalId>)>,
}

impl Bindings {
    /// Parameter bindings outlive all block scopes in this placement.
    pub(super) fn parameter(&mut self, key: u32, local: LocalId) -> bool {
        self.active.insert(key, local).is_none()
    }

    pub(super) fn lookup(&self, key: u32) -> Option<LocalId> {
        self.active.get(&key).copied()
    }

    pub(super) fn mark(&self) -> usize {
        self.undo.len()
    }

    pub(super) fn push(&mut self, key: u32, local: LocalId) {
        self.undo.push((key, self.active.insert(key, local)));
    }

    pub(super) fn restore(&mut self, mark: usize) {
        while self.undo.len() > mark {
            let (key, previous) = self.undo.pop().unwrap();
            if let Some(old) = previous {
                self.active.insert(key, old);
            } else {
                self.active.remove(&key);
            }
        }
    }
}

impl Placer<'_> {
    pub(super) fn logical_binder(
        &mut self,
        c: &mut Copy<'_>,
        local: LocalId,
        at: NodeId,
    ) -> R<LocalId> {
        match self.introduce(c, local, at, None)? {
            Some(bound) => Ok(bound),
            None => self.bind(c, local),
        }
    }

    fn introduce(
        &mut self,
        c: &mut Copy<'_>,
        local: LocalId,
        at: NodeId,
        expected: Option<TyId>,
    ) -> R<Option<LocalId>> {
        let Some(Argument::Variable(key, display)) = c.arguments.get(&local.0) else {
            return Ok(None);
        };
        let (key, display) = (*key, *display);
        let Some(decl) = c.template_locals.get(local.0 as usize) else {
            return self.refuse("a variable splice has no type");
        };
        let (ty, mutable) = (decl.ty, decl.mutable);
        let ty = self.ty(c, ty)?;
        if let Some(expected) = expected
            && self.ty(c, expected)? != ty
        {
            return self.refuse(format!("variable {display} has a different binding type"));
        }
        // A display label is arbitrary text. In particular "_" would
        // receive special treatment in implicit permission selection.
        // Keep labels on the expansion for reporting and give the
        // ordinary typed local a reserved, placement-specific name.
        let name = format!("$var{}", self.t.locals.len());
        let node = self.node(c, at);
        let local = self.t.local(LocalDecl {
            opaque_linear: false,
            name,
            ty,
            mutable,
            node,
        });
        self.bindings
            .get_or_insert_with(Default::default)
            .push(key, local);
        Ok(Some(local))
    }

    /// Read the initializer and diverging branch in the preceding scope.
    pub(super) fn let_pattern(&mut self, c: &mut Copy<'_>, pat: &Pat) -> R<Pat> {
        let PatKind::Bind {
            local,
            mode: BindMode::ByValue,
            sub: None,
        } = &pat.kind
        else {
            return self.pat(c, pat);
        };
        let Some(local) = self.introduce(c, *local, pat.node, Some(pat.ty))? else {
            return self.pat(c, pat);
        };
        let LocalDecl { node, ty, .. } = self.t.locals[local.0 as usize];
        Ok(Pat {
            node,
            ty,
            kind: PatKind::Bind {
                local,
                mode: BindMode::ByValue,
                sub: None,
            },
        })
    }

    /// A fragment may be written before its binding is constructed.
    /// The declaration active here determines whether writing is legal.
    pub(super) fn write_place(&mut self, c: &mut Copy<'_>, place: &Expr) -> R<Box<Expr>> {
        let result = self.boxed(c, place)?;
        if let ExprKind::Local(id) = place.kind
            && let Some(Argument::Variable(_, label)) = c.arguments.get(&id.0)
            && let ExprKind::Local(dest) = result.kind
            && !self.t.locals[dest.0 as usize].mutable
        {
            return self.refuse(format!("variable {label} is declared without `mut`"));
        }
        Ok(result)
    }

    pub(super) fn variable(
        &mut self,
        c: &mut Copy<'_>,
        key: u32,
        display: &str,
        read: &Expr,
    ) -> R<Expr> {
        let Some(local) = self.bindings.as_ref().and_then(|s| s.lookup(key)) else {
            // A selected method retains its source nodes. A fragment
            // from another file must still blame its placement site.
            return Err(NotPlaced {
                node: self.node(c, read.node),
                what: format!("variable {display} is outside the scope of its declaration"),
            });
        };
        let ty = self.t.locals[local.0 as usize].ty;
        // Only a proposition hole can take its type from the bound proof.
        // Explicit propositions still require exact identity. Core checks
        // the actual proof against the proposition required by its use.
        let inferred = read.role == Role::Proof
            && matches!(self.t.tys[ty.0 as usize], Ty::Proof(_))
            && c.template.is_some_and(|t| {
                matches!(t.ty(read.ty),Ty::Proof(prop)
                if matches!(t.term(*prop).kind,ExprKind::Hole))
            });
        if !inferred && self.ty(c, read.ty)? != ty {
            return self.refuse(format!("variable {display} has a different type here"));
        }
        Ok(Expr {
            node: self.node(c, read.node),
            ty,
            role: read.role,
            kind: ExprKind::Local(local),
        })
    }
}

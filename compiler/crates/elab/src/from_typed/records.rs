//! Construction and by-value decomposition of structs that hold permissions.
//! A permission travels through the permission context. Its indices are
//! checked at pack and recovered from the same siblings at destruct.
use super::*;

impl Types<'_> {
    pub(super) fn is_permission(&self, ty: t::TyId) -> bool {
        matches!(self.d.ty(ty), t::Ty::Adt { path, .. } if {
            let path = self.d.path_of(*path);
            self.env.perms.contains(path) || self.env.bound.get(path).is_some_and(|c| c == "Deed")
        })
    }
}

impl Body<'_> {
    pub(super) fn holds_permissions(&self, ty: t::TyId) -> bool {
        let t::Ty::Adt { path, .. } = self.tys.d.ty(ty) else {
            return false;
        };
        self.tys
            .env
            .structs
            .get(self.tys.d.path_of(*path))
            .is_some_and(|s| s.permissions)
    }

    fn put_local(&mut self, p: c::Place, e: &t::Expr) -> R<c::LogicalTy> {
        let Some(local) = steps::read_local(e) else {
            return unsupported(e.node, "a permission initializer other than a local");
        };
        let Some(PermissionInput {
            name: k,
            core: Some(ty),
            ..
        }) = PermissionInput::take(&mut self.seg.flow.perms, local)
        else {
            return Err(self.tys.missing_permission(e.node));
        };
        self.push(Frame::Put { p, k });
        Ok(ty)
    }

    fn take_local(&mut self, p: c::Place, local: t::LocalId, ty: c::LogicalTy) {
        let k = self.local(local);
        self.push(Frame::Take { p, k: k.clone() });
        self.seg.flow.perms.push(PermissionInput::owned(
            local,
            k,
            self.locals[local.0 as usize].ty,
            ty,
            self.level,
        ));
    }

    /// Resolve a borrowed permission in place. Core checks the field
    /// against its actual siblings and retains ownership in the record.
    pub(super) fn permission_place(&mut self, e: &t::Expr) -> R<Option<(c::Place, c::LogicalTy)>> {
        use t::ExprKind as K;
        match &e.kind {
            K::Use { place, .. } | K::Borrow { place, .. } => self.permission_place(place),
            K::Local(l) => Ok(self
                .aliases
                .get(l)
                .cloned()
                .zip(self.permission_aliases.get(l).cloned())),
            K::Field { base, field } if self.tys.is_permission(e.ty) => {
                if !matches!(base.kind, K::Local(_)) {
                    return unsupported(base.node, "a borrowed permission in a computed record");
                }
                let p = self.place(base)?;
                let Some(snapshot) = self.place_snapshot(&p) else {
                    return unsupported(e.node, "a borrowed record without a snapshot");
                };
                let ty = self.ty(base)?;
                let mut terms = self.tys.field_terms(e.node, base.ty)?;
                for (f, ty) in self.fields_of(&ty)? {
                    if f == *field {
                        let c::Ty::Logical { ty } = ty else {
                            return unsupported(e.node, "a non-logical permission field");
                        };
                        let ty = steps::subst_logical(self.st, &ty, &terms);
                        return Ok(Some((c::Place::Field { p: Box::new(p), f }, ty)));
                    }
                    let value = c::TmTree::Field {
                        t: Box::new(snapshot.clone()),
                        f: f.clone(),
                    };
                    terms.push((f, value));
                }
                unsupported(e.node, "an undeclared permission field")
            }
            _ => Ok(None),
        }
    }

    pub(super) fn bind_permission(&mut self, pat: &t::Pat, e: &t::Expr) -> R<()> {
        if let t::PatKind::Bind {
            local,
            mode: t::BindMode::ByRef,
            sub: None,
        } = pat.kind
            && let Some((p, ty)) = self.permission_place(e)?
        {
            self.tys.check_permission_binding(
                self.st,
                &self.locals[local.0 as usize],
                &ty,
                &mut logic::Scope::new(&self.contract, &[], &self.names),
            )?;
            let x = self.hold_path(local, p, false);
            self.holds.push(x);
            self.permission_aliases.insert(local, ty);
            return Ok(());
        }
        let t::PatKind::Bind {
            local,
            mode: t::BindMode::ByValue,
            sub: None,
        } = pat.kind
        else {
            return unsupported(pat.node, "this permission binding");
        };
        if matches!(e.kind, t::ExprKind::Call { .. }) {
            let r = self.rval_with_result(e, Some(local))?;
            if !self.ended() {
                let x = self.temp(c::Ty::Tuple { elems: vec![] });
                self.write_at(e.node, c::Place::Loc { x }, r);
            }
            return Ok(());
        }
        if matches!(self.tys.d.ty(pat.ty), t::Ty::Adt { indices, .. } if indices.is_empty()) {
            // A move with no annotation is just a change of source name.
            let Some(held) = steps::read_local(e)
                .and_then(|l| PermissionInput::take(&mut self.seg.flow.perms, l))
            else {
                return Err(self.tys.missing_permission(e.node));
            };
            self.seg.flow.perms.push(PermissionInput {
                local,
                unnamed: false,
                level: self.level,
                ..held
            });
            return Ok(());
        }
        let mut scope = logic::Scope::new(&self.contract, &[], &self.names);
        let (entry, true) = self.tys.entry_type(pat.node, pat.ty, &mut scope)? else {
            return unsupported(pat.node, "a permission with a non-permission annotation");
        };
        let ty = entry.core(self.st);
        // Put checks the written indices against the actual permission.
        let x = self.temp(c::Ty::Logical { ty: ty.clone() });
        let p = c::Place::Loc { x };
        self.put_local(p.clone(), e)?;
        self.take_local(p, local, ty);
        Ok(())
    }

    pub(super) fn construct_record(
        &mut self,
        e: &t::Expr,
        fields: &[(String, t::Expr)],
    ) -> R<c::RVal> {
        let ty = self.ty(e)?;
        let declared = self.fields_of(&ty)?;
        let x = self.temp(ty);
        let p = c::Place::Loc { x };
        self.push(Frame::Unpack { p: p.clone() });
        // Evaluate operands and transfer permissions in source order.
        // Install the pure terms in declaration order once their sibling
        // values are present, even if the literal wrote a proof first.
        let mut terms = Vec::new();
        for (f, v) in fields {
            let Some((index, (_, field))) = declared.iter().enumerate().find(|(_, (g, _))| g == f)
            else {
                return unsupported(v.node, "an unknown field of a permission record");
            };
            let target = c::Place::Field {
                p: Box::new(p.clone()),
                f: f.clone(),
            };
            match field {
                c::Ty::Logical {
                    ty: c::LogicalTy::Perm { .. } | c::LogicalTy::Root { .. },
                } => {
                    self.put_local(target, v)?;
                }
                c::Ty::Logical { .. } => {
                    let value = self.logic_id(v)?;
                    terms.push((index, v.node, target, value));
                }
                _ => {
                    let o = self.operand(v)?;
                    self.write_at(v.node, target, c::RVal::Use { o });
                }
            }
        }
        terms.sort_unstable_by_key(|entry| entry.0);
        for (_, node, target, value) in terms {
            self.write_at(node, target, c::RVal::Term { value });
        }
        self.push(Frame::Pack { p: p.clone() });
        Ok(c::RVal::Use {
            o: c::Operand::Move { p },
        })
    }

    pub(super) fn destruct_record(&mut self, col: Col<'_>, fields: &[(String, t::Pat)]) -> R<()> {
        let ty = self.tys.ty(self.st, col.pat.node, col.ty)?;
        let declared = self.fields_of(&ty)?;
        let Some(snapshot) = self.place_snapshot(&col.place) else {
            return unsupported(col.pat.node, "a record without a snapshot");
        };
        let mut bindings = vec![];
        let mut siblings = self.tys.field_terms(col.pat.node, col.ty)?;
        for (f, ty) in declared {
            let Some((_, pat)) = fields.iter().find(|(g, _)| g == &f) else {
                return unsupported(col.pat.node, "omitting a field of a permission record");
            };
            let t::PatKind::Bind {
                local,
                mode: t::BindMode::ByValue,
                sub: None,
            } = pat.kind
            else {
                return unsupported(pat.node, "a nested pattern in a permission record");
            };
            let x = self.local(local);
            let field = c::TmTree::Field {
                t: Box::new(snapshot.clone()),
                f: f.clone(),
            };
            let p = c::Place::Field {
                p: Box::new(col.place.clone()),
                f: f.clone(),
            };
            match ty {
                c::Ty::Logical { ty }
                    if !matches!(ty, c::LogicalTy::Perm { .. } | c::LogicalTy::Root { .. }) =>
                {
                    let value = self.id(&field);
                    let ty = steps::subst_logical(self.st, &ty, &siblings);
                    self.push(Frame::LetE {
                        x: x.clone(),
                        ty,
                        value,
                    });
                    self.contract.push(local);
                    siblings.push((f, c::TmTree::Var { x }));
                }
                c::Ty::Logical { ty } => {
                    let ty = steps::subst_logical(self.st, &ty, &siblings);
                    bindings.push((p, local, c::Ty::Logical { ty }));
                }
                ty => {
                    bindings.push((p, local, ty));
                    siblings.push((f, field));
                }
            }
        }
        self.open_product(&col)?;
        for (p, local, ty) in bindings {
            if let c::Ty::Logical { ty } = ty {
                self.moved(col.pat.node, &p)?;
                self.take_local(p, local, ty);
            } else {
                let x = self.local(local);
                let o = if self.copy(&ty) {
                    c::Operand::Copy { p }
                } else {
                    self.moved(col.pat.node, &p)?;
                    c::Operand::Move { p }
                };
                self.declare(x.clone(), ty);
                self.write(c::Place::Loc { x }, c::RVal::Use { o });
            }
        }
        Ok(())
    }
}

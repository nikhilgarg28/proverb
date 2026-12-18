//! Construction and by-value decomposition of structs that hold permissions.
//! A permission travels through the permission context. Its indices are
//! checked at pack and recovered from the same siblings at destruct.
use super::*;

impl Types<'_> {
    /// A `needs` or `gives` entry that is a value (`fn.contract.entries`):
    /// an ordinary parameter or part of the result, erased only when its
    /// type is. Propositions and the permissions of the old category are
    /// not.
    pub(super) fn value_entry(&self, ty: t::TyId) -> bool {
        matches!(self.d.ty(ty), t::Ty::Adt { path, .. } if {
            let path = self.d.path_of(*path);
            !self.is_permission(ty) && !logic::is_root(path)
        })
    }

    /// The entries of `f`'s `needs` that stay Core `needs` entries, in
    /// order: every one but the values, which are parameters.
    pub(super) fn contract_needs<'f>(&self, f: &'f t::FnDecl) -> Vec<&'f t::Need> {
        f.needs.iter().filter(|q| !self.value_entry(q.ty)).collect()
    }

    /// The value entries of `f`'s `gives`, in order: the parts of its
    /// result after the written one.
    pub(super) fn value_gives<'f>(&self, f: &'f t::FnDecl) -> Vec<&'f t::Give> {
        f.gives.iter().filter(|g| self.value_entry(g.ty)).collect()
    }

    pub(super) fn is_permission(&self, ty: t::TyId) -> bool {
        matches!(self.d.ty(ty), t::Ty::Adt { path, .. } if {
            let path = self.d.path_of(*path);
            self.env.perms.contains(path) || self.env.bound.get(path).is_some_and(|c| c == "Deed")
        })
    }
}

impl Types<'_> {
    /// A record holding permissions (`perm R { .. }`).
    pub(super) fn is_record(&self, ty: t::TyId) -> bool {
        matches!(self.d.ty(ty), t::Ty::Adt { path, .. }
            if self.env.structs.get(self.d.path_of(*path)).is_some_and(|s| s.permissions))
    }

    /// The snapshot of a record of type `ty` held flattened: the record of
    /// its fields' values, `fields` giving each logical field's term and a
    /// permission field unit, as permissions are in a snapshot
    /// (`types.logical.snapshot`). A term reading the record reads it.
    pub(super) fn flat_snapshot(
        &self,
        node: t::NodeId,
        ty: t::TyId,
        fields: &dyn Fn(&str) -> Option<c::TmTree>,
    ) -> R<c::TmTree> {
        let c::TmTree::ShapeTy {
            s: shape @ c::ShapeTree::Record { .. },
        } = self.snapshot_type(node, ty)?
        else {
            return unsupported(node, "the snapshot of this permission record");
        };
        let c::ShapeTree::Record { fields: shaped, .. } = &shape else {
            unreachable!()
        };
        let values = shaped
            .iter()
            .map(|(f, _)| fields(f).unwrap_or_else(|| c::tree::c("PUnit.unit", &[1])))
            .collect();
        Ok(c::TmTree::Record { s: shape, values })
    }

    /// A record declared `!Discard`: taken apart only by consuming it.
    pub(super) fn linear_record(&self, ty: t::TyId) -> bool {
        matches!(self.d.ty(ty), t::Ty::Adt { path, .. } if {
            let path = self.d.path_of(*path);
            self.env.adts.0.iter().any(|d| d.name == path && d.linear)
        })
    }

    /// A linear value a step would leave behind (`values.linear`).
    pub(super) fn unconsumed_linear(&self, node: t::NodeId) -> Unsupported {
        Unsupported {
            node,
            construct: "an unconsumed linear value".into(),
            diagnostic: Some(SourceError {
                file: self.d.file,
                code: crate::codes::UNCONSUMED_LINEAR.0,
                message: SourceMessage::Plain("a linear value would be discarded here"),
                help: "Move the value into a consuming call or explicitly take it apart before leaving this scope.".into(),
            }),
            internal: false,
            file: None,
        }
    }

    /// The fields of the permission record type `ty` as a signature's
    /// entries, flattened (`x.f` each, in declaration order): each
    /// field's type at the record's type arguments' models, its indices,
    /// and its earlier siblings `x.g`. None for any other type. A record
    /// with a run-time field has no flattened form.
    pub(super) fn record_fields(
        &self,
        st: &mut Store,
        node: t::NodeId,
        ty: t::TyId,
        x: &str,
        s: &mut logic::Scope,
    ) -> R<Option<Vec<(String, c::LogicalTy)>>> {
        let t::Ty::Adt {
            path,
            args,
            indices,
        } = self.d.ty(ty)
        else {
            return Ok(None);
        };
        let path = self.d.path_of(*path);
        if !self.env.structs.get(path).is_some_and(|s| s.permissions) {
            return Ok(None);
        }
        let Some(decl) = self.env.adts.0.iter().find(|d| d.name == path) else {
            return unsupported(node, "a permission record without a declaration");
        };
        let mut sigma = vec![];
        for (q, &a) in decl.type_params.iter().zip(args) {
            sigma.push((q.name.clone(), self.ty(st, node, a)?));
        }
        let mut at = vec![];
        for (i, &term) in decl.indices.iter().zip(indices) {
            let t = self.term(self.d.term(term), s)?;
            at.push((i.clone(), c::tree::id(st, &t)));
        }
        let mut siblings = self.field_terms(node, ty)?;
        let mut out = vec![];
        for (f, u) in &decl.fields {
            let c::Ty::Logical { ty } = u.subst(st, &sigma, &at) else {
                return unsupported(
                    node,
                    "a record with a run-time field in a logical signature",
                );
            };
            let ty = steps::subst_logical(st, &ty, &siblings);
            let name = format!("{x}.{f}");
            siblings.push((f.clone(), c::TmTree::Var { x: name.clone() }));
            out.push((name, ty));
        }
        Ok(Some(out))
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
    /// The fields of the run-time record `&r` a step borrows, each logical
    /// one its value in the record's snapshot (`fn.erase`). Nothing moves.
    /// A parameter lends no permission; a `needs` entry (`lend`) lends each
    /// permission field, its place.
    pub(super) fn borrowed_record(
        &mut self,
        e: &t::Expr,
        lend: bool,
    ) -> R<Vec<(String, steps::Field)>> {
        let t::ExprKind::Borrow { place: base, .. } = &e.kind else {
            return unsupported(
                e.node,
                "a permission record borrowed other than from a local",
            );
        };
        if !matches!(base.kind, t::ExprKind::Local(_)) {
            return unsupported(base.node, "a borrowed permission in a computed record");
        }
        let p = self.place(base)?;
        let Some(snapshot) = self.place_snapshot(&p) else {
            return unsupported(e.node, "a borrowed record without a snapshot");
        };
        // the local's own type, as in `unpack_record`
        let ty = match &p {
            c::Place::Loc { x } => match self.owned.get(x) {
                Some(ty) => ty.clone(),
                None => self.ty(base)?,
            },
            _ => self.ty(base)?,
        };
        let mut terms = self.tys.field_terms(e.node, base.ty)?;
        let mut out = vec![];
        for (f, fty) in self.fields_of(&ty)? {
            let value = c::TmTree::Field {
                t: Box::new(snapshot.clone()),
                f: f.clone(),
            };
            match fty {
                c::Ty::Logical {
                    ty: ty @ (c::LogicalTy::Perm { .. } | c::LogicalTy::Root { .. }),
                } => {
                    if lend {
                        let ty = steps::subst_logical(self.st, &ty, &terms);
                        let at = c::Place::Field {
                            p: Box::new(p.clone()),
                            f: f.clone(),
                        };
                        out.push((f.clone(), steps::Field::Place { p: at, ty }));
                    }
                }
                _ => out.push((f.clone(), steps::Field::Term(value.clone()))),
            }
            terms.push((f, value));
        }
        Ok(out)
    }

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
            let r = self.rval_with_result(e, Some(results::Output::Local(local)))?;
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
        // A deed at other indices than written moves along them by `cast`
        // (`perm.index-eq`).
        if let Some(from) = steps::read_local(e)
            && let Some(held) = self.seg.flow.perms.iter().find(|p| p.local == from)
            && let Some(have) = held.core.clone()
            && have != ty
        {
            let Some(held) = PermissionInput::take(&mut self.seg.flow.perms, from) else {
                return Err(self.tys.missing_permission(e.node));
            };
            let k = self.cast_deed(pat.node, held.name.clone(), &have, &ty)?;
            self.seg.flow.perms.push(PermissionInput {
                name: k,
                core: Some(ty.clone()),
                ..held
            });
        }
        // Put checks the written indices against the actual permission.
        let x = self.temp(c::Ty::Logical { ty: ty.clone() });
        let p = c::Place::Loc { x };
        self.put_local(p.clone(), e)?;
        self.take_local(p, local, ty);
        Ok(())
    }

    /// The record `e` moves, taken apart into its fields: its logical
    /// fields read before it is opened, its permissions taken.
    pub(super) fn unpack_record(&mut self, e: &t::Expr) -> R<Vec<(String, steps::Field)>> {
        let node = e.node;
        let Some(local) = steps::read_local(e) else {
            return unsupported(node, "a permission record other than a local");
        };
        let x = self.local(local);
        // a local's own type: a step may have given it indices its
        // binding does not write
        let ty = match self.owned.get(&x) {
            Some(ty) => ty.clone(),
            None => self.ty(e)?,
        };
        // moved whole first, so Core checks it is still there to move
        let src = c::Place::Loc { x };
        self.moved(node, &src)?;
        let tmp = self.temp(ty.clone());
        let p = c::Place::Loc { x: tmp };
        self.write_at(
            node,
            p.clone(),
            c::RVal::Use {
                o: c::Operand::Move { p: src },
            },
        );
        let Some(snapshot) = self.place_snapshot(&p) else {
            return unsupported(node, "a record without a snapshot");
        };
        let declared = self.fields_of(&ty)?;
        let mut siblings = self.tys.field_terms(node, e.ty)?;
        let mut out = vec![];
        let mut perms = vec![];
        for (f, ty) in declared {
            let c::Ty::Logical { ty } = ty else {
                return unsupported(
                    node,
                    "a record with a run-time field in a logical signature",
                );
            };
            let ty = steps::subst_logical(self.st, &ty, &siblings);
            if matches!(ty, c::LogicalTy::Perm { .. } | c::LogicalTy::Root { .. }) {
                perms.push((out.len(), f.clone(), ty));
                out.push((f, steps::Field::Term(c::TmTree::Sort { u: 0 })));
                continue;
            }
            let field = c::TmTree::Field {
                t: Box::new(snapshot.clone()),
                f: f.clone(),
            };
            let x = self.fresh(&f);
            let value = self.id(&field);
            self.push(Frame::LetE {
                x: x.clone(),
                ty,
                value,
            });
            let var = c::TmTree::Var { x };
            siblings.push((f.clone(), var.clone()));
            out.push((f, steps::Field::Term(var)));
        }
        self.open_value(node, p.clone(), e.ty)?;
        for (i, f, ty) in perms {
            let src = c::Place::Field {
                p: Box::new(p.clone()),
                f: f.clone(),
            };
            self.moved(node, &src)?;
            let k = self.fresh(&f);
            self.push(Frame::Take {
                p: src,
                k: k.clone(),
            });
            out[i].1 = steps::Field::Perm { k, ty };
        }
        Ok(out)
    }

    /// The record a step gave, flattened, built into its binding.
    pub(super) fn pack_record(&mut self, node: t::NodeId, bundle: steps::Bundle) -> R<()> {
        let x = self.local(bundle.local);
        // the type a step gave it, where its binding writes no indices
        let written = self.locals[bundle.local.0 as usize].ty;
        let ty = match (&bundle.ty, self.tys.d.ty(written)) {
            (Some(ty), t::Ty::Adt { indices, .. }) if indices.is_empty() => ty.clone(),
            _ => self.body_ty(node, written)?,
        };
        self.declare(x.clone(), ty);
        let p = c::Place::Loc { x };
        self.push(Frame::Unpack { p: p.clone() });
        let mut terms = vec![];
        for (f, field) in bundle.fields {
            let target = c::Place::Field {
                p: Box::new(p.clone()),
                f,
            };
            match field {
                steps::Field::Perm { k, .. } => self.push(Frame::Put { p: target, k }),
                steps::Field::Term(t) => terms.push((target, t)),
                steps::Field::Place { .. } => {
                    return unsupported(node, "a lent permission given back as a record");
                }
            }
        }
        for (target, t) in terms {
            let value = self.id(&t);
            self.write_at(node, target, c::RVal::Term { value });
        }
        self.push(Frame::Pack { p });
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
        // a local's own type: a step may have given it indices its
        // binding does not write
        let ty = match &col.place {
            c::Place::Loc { x } if let Some(ty) = self.owned.get(x) => ty.clone(),
            _ => self.body_ty(col.pat.node, col.ty)?,
        };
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

    /// `let x: R(j..) = y` for a record `y: R(i..)` at other indices
    /// (`perm.index-eq`): each differing index proved equal, by a hole for
    /// the search, and the record rebuilt at the written indices, a deed
    /// field whose type moves along them by `cast`. A record whose fields
    /// do not mention an index is still only retyped when it is proved.
    pub(super) fn reindex_record(
        &mut self,
        pat: &t::Pat,
        e: &t::Expr,
        have: &c::Ty,
        want: &c::Ty,
    ) -> R<c::RVal> {
        let node = pat.node;
        let (
            c::Ty::Named {
                name: a,
                args: ha,
                indices: hi,
            },
            c::Ty::Named {
                name: b,
                args: wa,
                indices: wi,
            },
        ) = (have, want)
        else {
            return Err(self.tys.mismatched_permission(node));
        };
        if a != b || ha != wa || hi.len() != wi.len() {
            return Err(self.tys.mismatched_permission(node));
        }
        if steps::read_local(e).is_none() {
            return unsupported(e.node, "re-indexing a record other than a local");
        }
        let t::Ty::Adt {
            indices: written, ..
        } = self.tys.d.ty(pat.ty)
        else {
            return unsupported(node, "a permission record without a declared type");
        };
        let written = written.clone();
        for ((&h, &w), &term) in hi.iter().zip(wi).zip(&written) {
            if h == w {
                continue;
            }
            let ty = self.tys.logical_type(node, self.tys.d.term(term).ty)?;
            let prop = c::tree::eq(ty, c::tree::tree(self.st, h), c::tree::tree(self.st, w));
            let id = self.next_id;
            self.next_id += 1;
            let x = self.fresh("index");
            self.let_fact(x.clone(), &prop, &c::TmTree::Hole { id });
            self.scoped_facts.push((x, self.level));
        }
        let p = self.place(e)?;
        let Some(snapshot) = self.place_snapshot(&p) else {
            return unsupported(node, "a record without a snapshot");
        };
        let from = self.fields_of(have)?;
        let to = self.fields_of(want)?;
        // The logical fields are read before the record is opened, as
        // `destruct_record` reads them.
        let mut siblings = self.tys.field_terms(node, e.ty)?;
        let mut values = vec![];
        for (f, ty) in &from {
            let field = c::TmTree::Field {
                t: Box::new(snapshot.clone()),
                f: f.clone(),
            };
            let value = match ty {
                c::Ty::Logical {
                    ty: c::LogicalTy::Perm { .. } | c::LogicalTy::Root { .. },
                } => None,
                c::Ty::Logical { ty } => {
                    let ty = steps::subst_logical(self.st, ty, &siblings);
                    let x = self.fresh(f);
                    let value = self.id(&field);
                    self.push(Frame::LetE {
                        x: x.clone(),
                        ty,
                        value,
                    });
                    let var = c::TmTree::Var { x };
                    siblings.push((f.clone(), var.clone()));
                    Some(var)
                }
                _ => {
                    siblings.push((f.clone(), field));
                    None
                }
            };
            values.push(value);
        }
        self.open_product(&Col {
            place: p.clone(),
            by_value: true,
            ty: e.ty,
            pat,
            known: None,
            copied: false,
        })?;
        let x = self.temp(want.clone());
        let out = c::Place::Loc { x };
        self.push(Frame::Unpack { p: out.clone() });
        for (((f, h), (_, w)), value) in from.into_iter().zip(to).zip(values) {
            let src = c::Place::Field {
                p: Box::new(p.clone()),
                f: f.clone(),
            };
            let dst = c::Place::Field {
                p: Box::new(out.clone()),
                f: f.clone(),
            };
            match (h, w) {
                (
                    c::Ty::Logical {
                        ty: h @ (c::LogicalTy::Perm { .. } | c::LogicalTy::Root { .. }),
                    },
                    c::Ty::Logical { ty: w },
                ) => {
                    let h = steps::subst_logical(self.st, &h, &siblings);
                    let w = steps::subst_logical(self.st, &w, &siblings);
                    self.moved(node, &src)?;
                    let mut k = self.fresh(&f);
                    self.push(Frame::Take {
                        p: src,
                        k: k.clone(),
                    });
                    if h != w {
                        k = self.cast_deed(node, k, &h, &w)?;
                    }
                    self.push(Frame::Put { p: dst, k });
                }
                (c::Ty::Logical { .. }, _) => {
                    let Some(value) = value else {
                        return unsupported(node, "a logical field without a value");
                    };
                    let value = self.id(&value);
                    self.write_at(node, dst, c::RVal::Term { value });
                }
                (ty, _) => {
                    let o = if self.copy(&ty) {
                        c::Operand::Copy { p: src }
                    } else {
                        self.moved(node, &src)?;
                        c::Operand::Move { p: src }
                    };
                    self.write_at(node, dst, c::RVal::Use { o });
                }
            }
        }
        self.push(Frame::Pack { p: out.clone() });
        Ok(c::RVal::Use {
            o: c::Operand::Move { p: out },
        })
    }

    /// `Deed::cast` of the deed `k` from `have` to `want`, which differ
    /// only in asset and stake, its two equalities left to the search
    /// (`perm.index-eq`, `elab.index-eq`): the name of the deed it gives.
    /// Permissions of other types at other indices do not match.
    pub(super) fn cast_deed(
        &mut self,
        node: t::NodeId,
        k: String,
        have: &c::LogicalTy,
        want: &c::LogicalTy,
    ) -> R<String> {
        let (
            c::LogicalTy::Perm {
                name: a,
                indices: hi,
            },
            c::LogicalTy::Perm {
                name: b,
                indices: wi,
            },
        ) = (have, want)
        else {
            return Err(self.tys.mismatched_permission(node));
        };
        if a != "Deed" || b != "Deed" || hi.len() != 4 || wi.len() != 4 || hi[..2] != wi[..2] {
            return Err(self.tys.mismatched_permission(node));
        }
        if !self
            .tys
            .env
            .steps
            .values()
            .any(|s| s.callee == "Deed::cast")
        {
            return unsupported(
                node,
                "a deed at other indices without the library's `Deed::cast`",
            );
        }
        let mut largs = vec![c::LArg::Perm {
            k,
            mode: c::Mode::Val,
        }];
        for _ in 0..2 {
            let id = self.next_id;
            self.next_id += 1;
            largs.push(c::LArg::Term {
                t: self.id(&c::TmTree::Hole { id }),
            });
        }
        let out = self.fresh("cast");
        let f = c::Target {
            callee: c::Callee::Fn {
                g: "Deed::cast".into(),
            },
            // the charter's model and witness, then from and to
            types: vec![],
            indices: vec![hi[0], hi[1], hi[2], hi[3], wi[2], wi[3]],
        };
        let x = self.temp(c::Ty::Tuple { elems: vec![] });
        self.write_at(
            node,
            c::Place::Loc { x },
            c::RVal::Call {
                f,
                args: vec![],
                largs,
                binds: vec![out.clone()],
                apart: vec![],
            },
        );
        Ok(out)
    }
}

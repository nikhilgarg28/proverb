//! A local deed record has ordinary data places and erased deed fields.
use super::{
    CTy, Def, K, Kind, Lw, Node, Operand, Place, R, RVal, RuntimeDeedSite, Stmt, Ty, Use,
    first_expr, ny,
};
use proverb_resolve::ItemId;

impl<'a> Lw<'a> {
    pub(super) fn runtime_deed_ty(&self, ty: Ty, at: super::Span) -> R<CTy> {
        if let Kind::Adt(item, arguments) = self.tys.kind(ty)
            && self.tys.names.deed_records.contains(&item)
        {
            return self.tys.adt_core_ty(item, arguments).ok_or_else(|| {
                ny(
                    at,
                    "this deed record",
                    "the type arguments of this deed record",
                )
            });
        }
        self.core_ty(ty, at)
    }

    pub(super) fn deed_record_operand(&self, value: Node<'a>) -> R<Operand> {
        let place = self.deed_record_place(value)?;
        self.check_use(&place, Use::Change, value.span())?;
        Ok(Operand::Move(place))
    }

    pub(super) fn deed_record_place(&self, value: Node<'a>) -> R<Place> {
        let binding = self.local_of(value).ok_or_else(|| {
            ny(
                value.span(),
                "this struct",
                "a deed record argument or result without a local binding",
            )
        })?;
        Ok(Place::Loc(self.name_of(binding, value.span())?))
    }

    pub(super) fn deed_record_type(&self, expression: Node<'a>) -> Option<ItemId> {
        let ty = self.body.exprs.get(&expression.index()).copied()?;
        if let Kind::Adt(item, _) = self.tys.kind(ty)
            && self.tys.names.deed_records.contains(&item)
        {
            Some(item)
        } else {
            None
        }
    }

    fn contains_indexed_deed_record(&self, ty: Ty) -> bool {
        match self.tys.kind(ty) {
            Kind::Adt(item, _) if self.tys.names.deed_records.contains(&item) => {
                let declaration = self.resolved.world.item(item);
                self.resolved
                    .world
                    .file(declaration.file)
                    .parsed
                    .tree
                    .node(declaration.node)
                    .child(K::Params)
                    .is_some_and(|params| params.children().any(|p| p.kind() == K::Param))
            }
            Kind::Tuple(items) => self
                .tys
                .list(items)
                .into_iter()
                .any(|item| self.contains_indexed_deed_record(item)),
            _ => false,
        }
    }

    pub(super) fn record_deed_record_statement(&mut self, statement: Node<'a>) -> R<bool> {
        if self.tys.names.deed_records.is_empty() || statement.kind() != K::LetStmt {
            return Ok(false);
        }
        let Some(init) = first_expr(statement) else {
            return Ok(false);
        };
        let indexed_move = init.kind() == K::PathExpr
            && statement.child(K::IdentPat).is_some()
            && statement
                .child(K::PathType)
                .is_some_and(|annotation| annotation.child(K::ValueArgs).is_some())
            && self.deed_record_type(init).is_some()
            && self.local_of(init).is_some();
        if init.kind() != K::StructExpr
            && !indexed_move
            && let Some(annotation) = statement
                .children()
                .find(|node| matches!(node.kind(), K::PathType | K::RefType | K::TupleType))
            && {
                let value = if init.kind() == K::RefExpr {
                    first_expr(init).unwrap_or(init)
                } else {
                    init
                };
                self.body
                    .exprs
                    .get(&value.index())
                    .is_some_and(|&ty| self.contains_indexed_deed_record(ty))
            }
        {
            return Err(ny(
                annotation.span(),
                "this indexed deed record type",
                "an explicit type annotation on an existing indexed deed record",
            ));
        }
        let Some(item) = self.deed_record_type(init) else {
            return Ok(false);
        };
        if matches!(init.kind(), K::RefExpr | K::CallExpr | K::WithPerms) {
            // The typed runtime call creates the destination record.
            return Ok(false);
        }
        let logical = self.checked.sigs.adts[&item].logical;
        let operation = if let Some(pattern) = statement.child(K::IdentPat) {
            let binding = crate::pattern_binding(self.resolved, self.file, pattern)
                .ok_or_else(|| ny(pattern.span(), "this binding", "this deed record pattern"))?;
            if logical {
                self.logical_record_scopes
                    .push((self.scopes.len() - 1, binding.index()));
            }
            if init.kind() == K::StructExpr {
                if !logical {
                    self.build_deed_record(init, item, binding)?;
                }
                RuntimeDeedSite::RecordConstruct(binding.index())
            } else if let Some(source) = self.local_of(init) {
                if !logical {
                    let operand = self.deed_record_operand(init)?;
                    let core = self.runtime_deed_ty(self.ty_of(init)?, init.span())?;
                    let name = self.declare_deed_record(core, binding);
                    self.emit(Stmt::Assign(Place::Loc(name), RVal::Use(operand)));
                }
                RuntimeDeedSite::RecordMove {
                    source,
                    destination: binding.index(),
                }
            } else {
                return Err(ny(
                    init.span(),
                    "this struct",
                    "this deed record initializer",
                ));
            }
        } else if let Some(pattern) = statement.child(K::StructPat)
            && let Some(binding) = self.local_of(init)
        {
            if !logical {
                self.destruct_deed_record(init, pattern, item, binding)?;
            }
            RuntimeDeedSite::RecordDestruct(binding)
        } else {
            return Err(ny(
                statement.span(),
                "this struct",
                "a deed record outside direct local construction or destructuring",
            ));
        };
        let marker = self.charter_site(statement, vec![], None, Some(operation));
        self.emit(Stmt::Var(marker, CTy::Unit));
        Ok(true)
    }

    fn declare_deed_record(&mut self, ty: CTy, binding: Node<'a>) -> String {
        let name = self.declare(binding.index(), binding.text(self.text));
        self.emit(Stmt::Var(name.clone(), ty));
        self.scopes.last_mut().unwrap().push(name.clone());
        name
    }

    fn build_deed_record(&mut self, init: Node<'a>, item: ItemId, binding: Node<'a>) -> R<()> {
        let core = self.runtime_deed_ty(self.ty_of(init)?, init.span())?;
        let name = self.declare_deed_record(core, binding);
        self.emit(Stmt::Unpack(name.clone()));
        let declaration = &self.checked.sigs.adts[&item];
        for field in init.children().filter(|n| n.kind() == K::FieldInit) {
            let label = field
                .child(K::Ident)
                .ok_or_else(|| ny(field.span(), "here", "this field"))?;
            let id = label.text(self.text);
            let signature = declaration
                .fields
                .iter()
                .find(|f| f.name == id)
                .ok_or_else(|| ny(label.span(), "here", "this field"))?;
            if signature.logical {
                continue;
            }
            let value = if let Some(value) = first_expr(field) {
                self.operand(value)?
            } else {
                let Some(Def::Local(local)) = self.def(label) else {
                    return Err(ny(label.span(), "here", "this field initializer"));
                };
                let ty = self
                    .body
                    .locals
                    .get(&local.decl)
                    .ok_or_else(|| ny(label.span(), "here", "the type of this field initializer"))?
                    .ty;
                let source = self.name_of(local.decl, label.span())?;
                self.place_operand(Place::Loc(source), ty, label.span())?
            };
            self.emit(Stmt::Assign(
                Place::Field(name.clone(), id.to_owned()),
                RVal::Use(value),
            ));
        }
        self.emit(Stmt::Pack(name));
        Ok(())
    }

    fn destruct_deed_record(
        &mut self,
        init: Node<'a>,
        pattern: Node<'a>,
        item: ItemId,
        binding: u32,
    ) -> R<()> {
        let name = self.name_of(binding, init.span())?;
        self.check_use(&Place::Loc(name.clone()), Use::Change, init.span())?;
        self.emit(Stmt::Destruct(name.clone()));
        let declaration = &self.checked.sigs.adts[&item];
        for field in pattern.children().filter(|n| n.kind() == K::FieldPat) {
            let label = field
                .child(K::Ident)
                .ok_or_else(|| ny(field.span(), "here", "this field"))?;
            let id = label.text(self.text);
            let signature = declaration
                .fields
                .iter()
                .find(|f| f.name == id)
                .ok_or_else(|| ny(label.span(), "here", "this field"))?;
            if signature.logical {
                continue;
            }
            let binding = field_pattern_name(self.resolved, self.file, field)?;
            let field_ty = self
                .body
                .locals
                .get(&binding.index())
                .ok_or_else(|| ny(binding.span(), "here", "the type of this field binding"))?
                .ty;
            let ty = self.core_ty(field_ty, binding.span())?;
            let local = self.declare(binding.index(), binding.text(self.text));
            self.emit(Stmt::Var(local.clone(), ty));
            self.scopes.last_mut().unwrap().push(local.clone());
            let place = Place::Field(name.clone(), id.to_owned());
            let value = if self.tys.copy(field_ty) {
                Operand::Copy(place)
            } else {
                Operand::Move(place)
            };
            self.emit(Stmt::Assign(Place::Loc(local), RVal::Use(value)));
        }
        Ok(())
    }
}

pub(crate) fn field_pattern_name<'source>(
    resolved: &super::Resolved,
    file: super::FileId,
    field: Node<'source>,
) -> R<Node<'source>> {
    if let Some(pattern) = field.child(K::IdentPat) {
        crate::pattern_binding(resolved, file, pattern)
    } else if field.children().all(|part| part.is_token()) {
        field.child(K::Ident)
    } else {
        None
    }
    .ok_or_else(|| {
        ny(
            field.span(),
            "this field",
            "a deed record field without a name binding",
        )
    })
}

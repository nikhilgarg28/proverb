//! Permission-bearing aggregates use a place for the data and transfer
//! permission fields between the place and the erased permission context.
use super::{
    CTy, K, Kind, Lw, Node, Operand, Place, R, RVal, Stmt, Ty, Types, Use, first_expr, ny,
};
use proverb_core::generics::substitute::Substitution;
use proverb_resolve::{Def, ItemId};
use proverb_syntax::{Diagnostic, Span};
use proverb_types::GenericKind;

impl<'a> Lw<'a> {
    pub(super) fn construct_permission_struct(
        &mut self,
        expression: Node<'a>,
        ty: Ty,
        item: ItemId,
    ) -> R<RVal> {
        let declaration = &self.checked.sigs.adts[&item];
        if !declaration.not_discard || declaration.logical || declaration.foreign {
            return Err(ny(
                expression.span(),
                "this struct",
                "storing Alive outside a runtime struct declared `!Discard`",
            ));
        }
        let Kind::Adt(_, args) = self.tys.kind(ty) else {
            unreachable!()
        };
        let Some((types, indices)) = self
            .tys
            .arguments(&declaration.generics, &self.tys.list(args))
        else {
            return Err(ny(
                expression.span(),
                "this struct",
                "a permission field with an undetermined lifetime key",
            ));
        };
        let subst = Substitution {
            types: declaration
                .generics
                .iter()
                .filter(|g| g.kind == GenericKind::Type)
                .map(|g| g.name.clone())
                .zip(types)
                .collect(),
            indices: crate::logical_parameters(&declaration.generics)
                .into_iter()
                .zip(indices)
                .collect(),
        };
        let fields = Types {
            sigs: self.tys.sigs,
            names: self.tys.names,
            local: self.tys.local,
            parameters: &declaration.generics,
            never_type_used: self.tys.never_type_used,
        };
        let name = self.temp(self.core_ty(ty, expression.span())?);
        self.emit(Stmt::Unpack(name.clone()));
        for init in expression.children().filter(|c| c.kind() == K::FieldInit) {
            let token = init
                .child(K::Ident)
                .ok_or_else(|| ny(init.span(), "here", "this field"))?;
            let field = declaration
                .fields
                .iter()
                .find(|field| field.name == token.text(self.text))
                .ok_or_else(|| ny(init.span(), "here", "this field"))?;
            let place = Place::Field(name.clone(), field.name.clone());
            let field_type = fields
                .core_ty(field.ty)
                .map(|ty| subst.ty(&ty))
                .ok_or_else(|| ny(init.span(), "this field", "an unrepresented field type"))?;
            let initializer = first_expr(init);
            if matches!(field_type, CTy::Perm(..)) {
                let permission =
                    self.owned_permission(initializer.unwrap_or(token), &field_type)?;
                self.emit(Stmt::Put(place, permission));
            } else {
                let value = if let Some(initializer) = initializer {
                    self.operand(initializer)?
                } else {
                    let Some(Def::Local(local)) = self.def(token) else {
                        return Err(ny(init.span(), "here", "this field"));
                    };
                    let data = self.name_of(local.decl, token.span())?;
                    let data_type = self
                        .body
                        .locals
                        .get(&local.decl)
                        .map(|local| local.ty)
                        .ok_or_else(|| ny(token.span(), "here", "this field"))?;
                    self.place_operand(Place::Loc(data), data_type, token.span())?
                };
                self.emit(Stmt::Assign(place, RVal::Use(value)));
            }
        }
        self.emit(Stmt::Pack(name.clone()));
        Ok(RVal::Use(Operand::Move(Place::Loc(name))))
    }

    pub(super) fn take_permission_field(
        &mut self,
        place: Place,
        ty: CTy,
        name: String,
        at: Span,
    ) -> R<()> {
        let Place::Field(base, field) = &place else {
            return Err(ny(
                at,
                "this permission",
                "moving a permission from anything other than a direct struct field",
            ));
        };
        self.check_use(&place, Use::Change, at)?;
        if let Some((held, bound)) = self.held_by_shared(&place) {
            return Err(Box::new(crate::codes::moved_from_shared(
                &self.source_name(base),
                &held,
                at,
                bound,
            )));
        }
        if let Some(from) = self
            .opened
            .get(base)
            .and_then(|moved| moved.get(field).or_else(|| moved.get(super::WHOLE)))
        {
            return Err(Box::new(crate::codes::used_moved(
                &format!("{}.{field}", self.source_name(base)),
                at,
                *from,
            )));
        }
        self.open_place(base);
        self.opened
            .get_mut(base)
            .expect("field owner is open")
            .insert(field.clone(), at);
        self.emit(Stmt::Take(name.clone(), place));
        self.record_permission(name, ty);
        Ok(())
    }

    pub(super) fn replace_permission_field(
        &mut self,
        place: Place,
        value: Node<'a>,
        ty: &CTy,
        at: Span,
    ) -> R<()> {
        let Place::Field(base, field) = &place else {
            unreachable!()
        };
        let permission = self.owned_permission(value, ty)?;
        if self
            .opened
            .get_mut(base)
            .and_then(|moved| moved.remove(field))
            .is_none()
        {
            return Err(Box::new(Diagnostic::new(
                crate::codes::DISCARD_REQUIRED,
                "the old permission must be moved out before assigning this field",
                at,
                "assigning here would discard a linear permission",
            )));
        }
        self.emit(Stmt::Put(place, permission));
        Ok(())
    }

    pub(super) fn owned_permission(&mut self, value: Node<'a>, expected: &CTy) -> R<String> {
        if matches!(value.kind(), K::CallExpr | K::WithPerms) {
            let name = self.fresh_name();
            self.bind_permission_call(value, None, name.clone())?;
            if self
                .resource_permissions
                .iter()
                .any(|held| held.name == name && held.ty == *expected)
            {
                self.remove_resource_permission(&name);
                return Ok(name);
            }
        }
        if value.kind() == K::FieldExpr {
            let actual = self.core_ty(self.ty_of(value)?, value.span())?;
            if &actual == expected {
                let place = self.place(value)?;
                let name = self.fresh_name();
                self.take_permission_field(place, actual, name.clone(), value.span())?;
                self.remove_resource_permission(&name);
                return Ok(name);
            }
        }
        let declaration = if value.kind() == K::Ident {
            match self.def(value) {
                Some(Def::Local(local)) => Some(local.decl),
                _ => None,
            }
        } else {
            self.local_of(value)
        };
        let permission = declaration
            .and_then(|decl| self.names.get(&decl))
            .filter(|name| {
                self.resource_permissions.iter().any(|held| {
                    held.name == **name
                        && held.mode == proverb_core::Mode::Val
                        && held.ty == *expected
                }) && !self
                    .aliases
                    .iter()
                    .any(|alias| alias.borrowed_permission.as_ref() == Some(name))
            });
        let Some(name) = permission.cloned() else {
            return Err(Box::new(Diagnostic::new(
                crate::codes::PERMISSION_NOT_IN_SCOPE,
                "this field needs an available owned Alive permission",
                value.span(),
                "no owned permission with the field's lifetime is available here",
            )));
        };
        self.remove_resource_permission(&name);
        Ok(name)
    }
}

//! Source provenance for structural model values. This is declaration metadata,
//! not proof evidence: the projected term still checks against the actual model.
use super::*;

impl Context<'_> {
    /// Model and snapshot annotations retain the source type's generic requirements.
    /// Pure logical bodies bypass runtime expression typing, so check them here.
    pub(super) fn model_requirements(&self, receiver: &Receiver, at: Node<'_>) -> Result<()> {
        let (id, arguments) = match receiver {
            Receiver::Item(id) => (*id, &[][..]),
            Receiver::Applied(id, arguments) => (*id, arguments.as_slice()),
            _ => return Ok(()),
        };
        let Some(declaration) = self.checked.sigs.adts.get(&id) else {
            return Ok(());
        };
        if declaration.generics.len() != arguments.len() {
            return Err(unsupported(
                at,
                "a model type without all declared type arguments",
            ));
        }
        for (parameter, argument) in declaration.generics.iter().zip(arguments) {
            if parameter.kind != proverb_types::GenericKind::Type
                || logical_carrier(self.resolved, declaration.file, parameter)
            {
                return Err(unsupported(
                    at,
                    "this model type's logical or constant parameter",
                ));
            }
            self.model_requirements(argument, at)?;
            self.traits.classes(self, argument, parameter, at)?;
        }
        let substitutions = declaration
            .generics
            .iter()
            .zip(arguments)
            .map(|(p, a)| (p.decl, a.clone()))
            .collect();
        for bound in &declaration.bounds {
            if !bound.arguments.is_empty() || !self.traits.interfaces.contains_key(&bound.interface)
            {
                return Err(unsupported(at, "this model type's trait requirement"));
            }
            let receiver = Receiver::from_type(self.checked, bound.receiver, &declaration.generics)
                .ok_or_else(|| unsupported(at, "this model type's bound receiver"))?
                .substitute(&substitutions);
            self.traits.witness(self, &receiver, bound.interface, at)?;
        }
        Ok(())
    }

    pub(super) fn declared_model(&self, annotation: Node<'_>) -> Option<Receiver> {
        if annotation.kind() != K::PathType {
            return None;
        }
        let segments = annotation
            .children()
            .filter(|n| n.kind() == K::PathSeg)
            .collect::<Vec<_>>();
        let [segment] = segments.as_slice() else {
            return None;
        };
        let token = segment
            .child(K::Ident)
            .or_else(|| segment.child(K::SelfUpper))?;
        let definition = resolved_at(self.resolved, self.file, token.index());
        if definition == Some(Def::SelfType) {
            return self.traits.receiver(self, annotation).ok();
        }
        if let Some(Def::Item(id)) = definition
            && self
                .checked
                .sigs
                .adts
                .get(&id)
                .is_some_and(|adt| adt.logical)
        {
            return self.traits.receiver(self, annotation).ok();
        }
        if !matches!(definition,
            Some(Def::Planned(i)) if proverb_resolve::names::PLANNED[i as usize].0 == "ModelOf")
        {
            return None;
        }
        let arguments = children(segment.child(K::GenericArgs)?);
        let [argument] = arguments.as_slice() else {
            return None;
        };
        self.traits.receiver(self, *argument).ok()
    }

    pub(super) fn remember_model(
        &mut self,
        declaration: u32,
        annotation: Option<Node<'_>>,
        value: Option<Node<'_>>,
    ) {
        if let Some(receiver) = annotation
            .and_then(|n| self.declared_snapshot(n))
            .or_else(|| value.and_then(|n| self.snapshot_value_receiver(n)))
        {
            self.snapshot_values.insert(declaration, receiver);
            return;
        }
        let receiver = annotation
            .and_then(|n| self.declared_model(n))
            .or_else(|| value.and_then(|n| self.model_value_receiver(n)));
        if let Some(receiver) = receiver {
            self.model_values.insert(declaration, receiver);
        }
    }

    fn runtime_type_at(
        &self,
        expression: Node<'_>,
    ) -> Option<(proverb_types::Ty, &proverb_types::Body)> {
        let body = self.checked.bodies[self.current?.0 as usize].as_ref()?;
        let ty = body.exprs.get(&expression.index()).copied().or_else(|| {
            let token = expression
                .child(K::PathSeg)?
                .children()
                .find(|n| matches!(n.kind(), K::Ident | K::SelfLower))?;
            let Def::Local(local) = resolved_at(self.resolved, self.file, token.index())? else {
                return None;
            };
            body.locals.get(&local.decl).map(|local| local.ty)
        })?;
        Some((ty, body))
    }

    pub(super) fn runtime_receiver(&self, expression: Node<'_>) -> Option<Receiver> {
        let (ty, body) = self.runtime_type_at(expression)?;
        Receiver::from_view(
            proverb_types::View {
                global: &self.checked.sigs.interner,
                local: &body.local,
            },
            ty,
            &self.scope()?.generics,
        )
    }

    fn indexed_model_base(
        &self,
        expression: Node<'_>,
    ) -> Option<(proverb_resolve::ItemId, proverb_core::Ty)> {
        let expression = if capture_form(self.resolved, self.file, expression) == Some("model") {
            model_argument(expression).ok()?
        } else {
            expression
        };
        let (ty, body) = self.runtime_type_at(expression)?;
        let view = proverb_types::View {
            global: &self.checked.sigs.interner,
            local: &body.local,
        };
        let proverb_types::Kind::Adt(id, _) = view.kind(ty) else {
            return None;
        };
        let declaration = self.checked.sigs.adts.get(&id)?;
        if declaration.logical
            || !declaration
                .generics
                .iter()
                .any(|p| p.opaque_index.is_some())
        {
            return None;
        }
        let types = crate::lower::Types {
            sigs: &self.checked.sigs,
            names: self.names,
            local: Some(&body.local),
            parameters: &self.scope()?.generics,
            never_type_used: &self.names.never_type_used,
        };
        let core = types.core_ty(ty)?;
        matches!(&core, proverb_core::Ty::Apply(_, _, keys) if !keys.is_empty())
            .then_some((id, core))
    }

    pub(super) fn field_receiver(&self, receiver: &Receiver, name: &str) -> Option<Receiver> {
        let (id, arguments) = match receiver {
            Receiver::Item(id) => (*id, &[][..]),
            Receiver::Applied(id, arguments) => (*id, arguments.as_slice()),
            _ => return None,
        };
        let adt = self.checked.sigs.adts.get(&id)?;
        if adt.generics.len() != arguments.len() {
            return None;
        }
        let field = adt.fields.iter().find(|f| f.name == name && !f.logical)?;
        let receiver = Receiver::from_type(self.checked, field.ty, &adt.generics)?;
        let substitutions = adt
            .generics
            .iter()
            .zip(arguments)
            .map(|(parameter, argument)| (parameter.decl, argument.clone()))
            .collect();
        Some(receiver.substitute(&substitutions))
    }

    pub(super) fn payload_receiver(
        &self,
        receiver: &Receiver,
        variant: usize,
        field: usize,
    ) -> Option<Receiver> {
        let (id, arguments) = match receiver {
            Receiver::Item(id) => (*id, &[][..]),
            Receiver::Applied(id, arguments) => (*id, arguments.as_slice()),
            _ => return None,
        };
        let adt = self.checked.sigs.adts.get(&id)?;
        if adt.generics.len() != arguments.len() {
            return None;
        }
        let ty = *adt.variants.get(variant)?.payload.get(field)?;
        let value = Receiver::from_type(self.checked, ty, &adt.generics)?;
        let substitutions = adt
            .generics
            .iter()
            .zip(arguments)
            .map(|(parameter, argument)| (parameter.decl, argument.clone()))
            .collect();
        Some(value.substitute(&substitutions))
    }

    pub(super) fn model_value_receiver(&self, expression: Node<'_>) -> Option<Receiver> {
        match expression.kind() {
            K::ParenExpr | K::ExprStmt => self.model_value_receiver(one(expression).ok()?),
            K::PathExpr => {
                if let Some((receiver, _)) = self.variant_receiver(expression) {
                    return Some(receiver);
                }
                let token = expression
                    .children()
                    .filter(|n| n.kind() == K::PathSeg)
                    .last()?
                    .children()
                    .find(|n| matches!(n.kind(), K::Ident | K::SelfLower))?;
                if let Some(Def::Local(local)) =
                    resolved_at(self.resolved, self.file, token.index())
                    && let Some(receiver) = self.model_values.get(&local.decl)
                {
                    return Some(receiver.clone());
                }
                self.runtime_receiver(expression)
            }
            K::StructExpr => self
                .traits
                .receiver(self, expression.child(K::PathExpr)?)
                .ok(),
            K::FieldExpr => {
                let base = children(expression).into_iter().next()?;
                let receiver = self.model_value_receiver(base)?;
                let name = expression
                    .children()
                    .skip_while(|n| n.kind() != K::Dot)
                    .find(|n| n.kind() == K::Ident)?;
                self.field_receiver(&receiver, name.text(self.text))
            }
            K::Block => {
                let tail = children(expression).last().copied()?;
                (tail.kind() == K::ExprStmt && tail.child(K::Semi).is_none())
                    .then(|| self.model_value_receiver(tail))?
            }
            K::IfExpr => {
                let nodes = children(expression);
                let [_, yes, no] = nodes.as_slice() else {
                    return None;
                };
                let receiver = self.model_value_receiver(*yes)?;
                (self.model_value_receiver(*no)? == receiver).then_some(receiver)
            }
            K::MatchExpr => {
                let mut arms = expression.children().filter(|n| n.kind() == K::MatchArm);
                let first = self.model_value_receiver(*children(arms.next()?).last()?)?;
                arms.all(|arm| {
                    children(arm)
                        .last()
                        .and_then(|body| self.model_value_receiver(*body))
                        .as_ref()
                        == Some(&first)
                })
                .then_some(first)
            }
            K::ModelExpr => self.model_value_receiver(model_argument(expression).ok()?),
            K::FinalExpr => self.model_value_receiver(final_operand(expression).ok()?),
            K::CallExpr => self.call_model_receiver(expression),
            _ => self.runtime_receiver(expression),
        }
    }

    fn call_model_receiver(&self, call: Node<'_>) -> Option<Receiver> {
        let target = children(call).into_iter().find(|n| n.kind() != K::Args)?;
        match capture_builtin(self.resolved, self.file, target) {
            Some("model") => return self.model_value_receiver(model_argument(call).ok()?),
            Some("final") => return self.model_value_receiver(final_operand(call).ok()?),
            _ => {}
        }
        if target.kind() != K::PathExpr {
            return self.runtime_receiver(call);
        }
        if let Some((receiver, _)) = self.variant_receiver(target) {
            return Some(receiver);
        }
        let segment = target
            .children()
            .filter(|n| n.kind() == K::PathSeg)
            .last()?;
        let token = segment.child(K::Ident)?;
        let Some(Def::Item(item)) = resolved_at(self.resolved, self.file, token.index()) else {
            return self.runtime_receiver(call);
        };
        let id = *self.checked.sigs.fn_of_item.get(&item)?;
        let function = &self.checked.sigs.fns[id.0 as usize];
        if !function.logic || function.owner.is_some() || function.trait_owner.is_some() {
            return self.runtime_receiver(call);
        }
        let declaration = self
            .resolved
            .world
            .file(function.file)
            .parsed
            .tree
            .node(function.node);
        let annotation = one(declaration.child(K::Ret)?).ok()?;
        let arguments = segment
            .child(K::GenericArgs)
            .map(children)
            .unwrap_or_default();
        if arguments.len() != function.generics.len() {
            return None;
        }
        let callee = Context::new(
            self.resolved,
            self.checked,
            self.names,
            self.traits,
            id,
            None,
            CheckedLogicEnv::new(vec![]).ok()?,
        );
        if let Some(receiver) = callee.declared_model(annotation) {
            let substitutions = function
                .generics
                .iter()
                .zip(&arguments)
                .filter_map(|(parameter, argument)| {
                    self.traits
                        .receiver(self, *argument)
                        .ok()
                        .map(|r| (parameter.decl, r))
                })
                .collect();
            // Callee token indices belong to a different source context. An
            // unbound callee parameter must never accidentally name a caller
            // parameter with the same token number.
            fn substitute(
                receiver: &Receiver,
                bindings: &BTreeMap<u32, Receiver>,
            ) -> Option<Receiver> {
                Some(match receiver {
                    Receiver::Local(declaration) => bindings.get(declaration)?.clone(),
                    Receiver::Applied(id, arguments) => Receiver::Applied(
                        *id,
                        arguments
                            .iter()
                            .map(|a| substitute(a, bindings))
                            .collect::<Option<Vec<_>>>()?,
                    ),
                    Receiver::SelfType => return None,
                    _ => receiver.clone(),
                })
            }
            return substitute(&receiver, &substitutions);
        }
        // A pure logical identity may return A with A explicitly instantiated
        // as ModelOf<S>. Use the declared result, never its desired use-site type.
        let token = annotation.child(K::PathSeg)?.child(K::Ident)?;
        let Def::Local(local) = resolved_at(self.resolved, function.file, token.index())? else {
            return None;
        };
        let index = function
            .generics
            .iter()
            .position(|p| p.decl == local.decl)?;
        self.declared_model(arguments[index])
    }

    pub(super) fn model_field(&mut self, expression: Node<'_>) -> Result<Term> {
        let base = children(expression)
            .into_iter()
            .next()
            .ok_or_else(|| unsupported(expression, "this model field"))?;
        let name = expression
            .children()
            .skip_while(|n| n.kind() != K::Dot)
            .find(|n| n.kind() == K::Ident)
            .ok_or_else(|| unsupported(expression, "this model field"))?;
        let shared = self.shared_record(base);
        let snapshot = shared
            .is_none()
            .then(|| self.snapshot_value_receiver(base))
            .flatten();
        let indexed = if shared.is_none() && snapshot.is_none() {
            self.indexed_model_base(base)
        } else {
            None
        };
        let receiver = shared
            .map(|view| Receiver::Item(view.item))
            .or_else(|| snapshot.clone())
            .or_else(|| indexed.as_ref().map(|(id, _)| Receiver::Item(*id)))
            .or_else(|| self.model_value_receiver(base))
            .ok_or_else(|| unsupported(base, "this model field's source type"))?;
        let adt_id = match &receiver {
            Receiver::Item(id) | Receiver::Applied(id, _) => *id,
            _ => return Err(unsupported(base, "this structural model field receiver")),
        };
        let adt = self
            .checked
            .sigs
            .adts
            .get(&adt_id)
            .ok_or_else(|| unsupported(base, "this structural model field receiver"))?;
        let field = adt
            .fields
            .iter()
            .find(|f| f.name == name.text(self.text))
            .ok_or_else(|| unsupported(name, "this structural model field"))?;
        self.visible_model_field(adt, field.vis, name)?;
        if let Some(view) = shared {
            return view
                .fields
                .iter()
                .find(|(label, _)| label == &field.name)
                .map(|(_, value)| {
                    traits::shifted(value, (self.parameters.len() - view.depth) as u32, 0)
                })
                .ok_or_else(|| {
                    unsupported(expression, "a permission field as a pure logical value")
                });
        }
        let value = self.expr(base)?;
        if snapshot.is_some() {
            return self
                .traits
                .snapshot_field(&receiver, value, name.text(self.text))
                .ok_or_else(|| unsupported(expression, "this snapshot field"));
        }
        if let Some(projector) = self.opaque_projector(&receiver) {
            return Ok(app(projector, value));
        }
        if let Some((_, ty)) = indexed {
            let signature = self
                .scope()
                .expect("an indexed runtime model has a source body");
            let models = signature
                .generics
                .iter()
                .filter(|p| p.kind == proverb_types::GenericKind::Type)
                .filter_map(|p| {
                    let receiver = if signature.trait_owner.is_some() && p.name == "Self" {
                        Receiver::SelfType
                    } else {
                        Receiver::Local(p.decl)
                    };
                    Some((p.name.clone(), self.model(&receiver)?))
                })
                .collect();
            return self
                .traits
                .project_field_model(&ty, &models, value, name.text(self.text))
                .ok_or_else(|| unsupported(expression, "this structural model field"));
        }
        let available = self
            .runtime_models
            .iter()
            .map(|(r, position)| {
                (
                    r.clone(),
                    Term::Bound {
                        index: (self.parameters.len() - 1 - position) as u32,
                    },
                )
            })
            .collect::<Vec<_>>();
        self.traits
            .field_model(&receiver, &available, value, name.text(self.text))
            .ok_or_else(|| unsupported(expression, "this structural model field"))
    }

    pub(super) fn visible_model_field(
        &self,
        adt: &proverb_types::AdtSig,
        visibility: proverb_resolve::Vis,
        name: Node<'_>,
    ) -> Result<()> {
        let world = &self.resolved.world;
        if world.visibility_permits(visibility, adt.file, self.file) {
            return Ok(());
        }
        Err(Box::new(
            Diagnostic::new(
                proverb_types::codes::MEMBER_NOT_VISIBLE,
                format!(
                    "the field `{}` of `{}` is visible only in {}",
                    name.text(self.text),
                    adt.name,
                    world.visibility_reach(visibility, adt.file)
                ),
                name.span(),
                "used here, outside it",
            )
            .help("use a public operation or prove a fact about the whole model"),
        ))
    }
}

//! Source provenance for structural model values. This is declaration metadata,
//! not proof evidence: the projected term still checks against the actual model.
use super::*;
use proverb_core::runtime_model;

/// The logical type exposed at source and its conversion from Core's captured value.
pub(super) struct ModelShape {
    pub(super) ty: Term,
    pub(super) conversion: ModelConversion,
}

pub(super) enum ModelConversion {
    Identity,
    Declared(Receiver, Term),
    Record(RecordModel),
    Enum(EnumModel),
}

pub(super) struct RecordModel {
    pub(super) tail_type: Term,
    pub(super) tail_value: Term,
    pub(super) raw_types: Vec<Term>,
    pub(super) names: Vec<String>,
    pub(super) fields: Vec<ModelShape>,
}

pub(super) struct EnumModel {
    pub(super) runtime_ty: proverb_core::Ty,
    pub(super) shape: runtime_model::EnumShape,
    pub(super) raw_types: Vec<Vec<Term>>,
    pub(super) variants: Vec<Vec<ModelShape>>,
}

impl EnumModel {
    pub(super) fn types(&self) -> Vec<Vec<Term>> {
        self.variants
            .iter()
            .map(|fields| fields.iter().map(|field| field.ty.clone()).collect())
            .collect()
    }
}

impl RecordModel {
    pub(super) fn types(&self) -> Vec<Term> {
        self.fields.iter().map(|field| field.ty.clone()).collect()
    }
}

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
        let token = segment.child(K::Ident)?;
        if let Some(Def::Item(id)) = resolved_at(self.resolved, self.file, token.index())
            && self
                .checked
                .sigs
                .adts
                .get(&id)
                .is_some_and(|adt| adt.logical)
        {
            return self.traits.receiver(self, annotation).ok();
        }
        if !matches!(resolved_at(self.resolved, self.file, token.index()),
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

    pub(super) fn runtime_receiver(&self, expression: Node<'_>) -> Option<Receiver> {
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
        Receiver::from_view(
            proverb_types::View {
                global: &self.checked.sigs.interner,
                local: &body.local,
            },
            ty,
            &self.scope()?.generics,
        )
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

    pub(super) fn structural_components_use_declared_models(&self, receiver: &Receiver) -> bool {
        fn visit(
            cx: &Context<'_>,
            receiver: &Receiver,
            seen: &mut Vec<proverb_resolve::ItemId>,
            component: bool,
        ) -> bool {
            if component
                && (cx.traits.has_declared_model(receiver)
                    || cx.traits.model_bound(cx, receiver).is_some())
            {
                return true;
            }
            let (id, arguments) = match receiver {
                Receiver::Item(id) => (*id, &[][..]),
                Receiver::Applied(id, arguments) => (*id, arguments.as_slice()),
                _ => return false,
            };
            if seen.contains(&id) {
                return false;
            }
            let Some(adt) = cx.checked.sigs.adts.get(&id) else {
                return false;
            };
            seen.push(id);
            let fields = adt
                .fields
                .iter()
                .filter_map(|field| cx.field_receiver(receiver, &field.name));
            let payloads = adt
                .variants
                .iter()
                .enumerate()
                .flat_map(|(variant, declaration)| {
                    (0..declaration.payload.len())
                        .filter_map(move |field| cx.payload_receiver(receiver, variant, field))
                });
            let modeled = arguments
                .iter()
                .cloned()
                .chain(fields)
                .chain(payloads)
                .any(|child| visit(cx, &child, seen, true));
            seen.pop();
            modeled
        }
        (self.traits.has_declared_models() || !self.witness_parameters.is_empty())
            && visit(self, receiver, &mut Vec::new(), false)
    }

    pub(super) fn uses_declared_model(&self, receiver: &Receiver) -> bool {
        self.traits.has_declared_model(receiver)
            || self.traits.model_bound(self, receiver).is_some()
            || self.structural_components_use_declared_models(receiver)
    }

    pub(super) fn source_model_shape(
        &self,
        receiver: &Receiver,
        at: Node<'_>,
        raw: Option<&Term>,
    ) -> Result<ModelShape> {
        if let Some(ty) = self.traits.declared_model_member(self, receiver, "M", at)? {
            let model = self
                .traits
                .declared_model_member(self, receiver, "model", at)?
                .ok_or_else(|| unsupported(at, "this declared model conversion"))?;
            return Ok(ModelShape {
                ty,
                conversion: ModelConversion::Declared(receiver.clone(), model),
            });
        }
        if !self.structural_components_use_declared_models(receiver) {
            let ty = raw
                .cloned()
                .or_else(|| self.model(receiver))
                .ok_or_else(|| unsupported(at, "this model type's logical representation"))?;
            return Ok(ModelShape {
                ty,
                conversion: ModelConversion::Identity,
            });
        }
        let unsupported_record =
            || unsupported(at, "a structural model with a custom component model");
        let ty = self
            .traits
            .snapshot_receiver_type(receiver)
            .ok_or_else(unsupported_record)?;
        let program = &self.traits.model_program;
        let is_enum = match receiver {
            Receiver::Item(id) | Receiver::Applied(id, _) => self
                .checked
                .sigs
                .adts
                .get(id)
                .is_some_and(|declaration| declaration.kind == proverb_types::AdtKind::Enum),
            _ => false,
        };
        if is_enum {
            let (shape, raw_types) = runtime_model::enum_model(program, &Default::default(), &ty)
                .map_err(|_| unsupported_record())?;
            let mut variants = Vec::with_capacity(raw_types.len());
            for (variant, fields) in raw_types.iter().enumerate() {
                let mut modeled = Vec::with_capacity(fields.len());
                for (field, raw) in fields.iter().enumerate() {
                    let receiver = self
                        .payload_receiver(receiver, variant, field)
                        .ok_or_else(unsupported_record)?;
                    modeled.push(self.source_model_shape(&receiver, at, Some(raw))?);
                }
                variants.push(modeled);
            }
            let model = EnumModel {
                runtime_ty: ty,
                shape,
                raw_types,
                variants,
            };
            let payload = runtime_model::enum_payload_type(&model.types())
                .map_err(|_| unsupported_record())?;
            let (tail, _) =
                runtime_model::marker(&model.shape.origin).map_err(|_| unsupported_record())?;
            let ty =
                runtime_model::product_type(&[payload], tail).map_err(|_| unsupported_record())?;
            return Ok(ModelShape {
                ty,
                conversion: ModelConversion::Enum(model),
            });
        }
        let (shape, raw_types) = runtime_model::struct_model(program, &Default::default(), &ty)
            .map_err(|_| unsupported_record())?;
        // Preserve the record's nominal origin when changing its field types.
        let (tail_type, tail_value) =
            runtime_model::marker(&shape.origin).map_err(|_| unsupported_record())?;
        let mut fields = Vec::with_capacity(raw_types.len());
        let mut names = Vec::with_capacity(raw_types.len());
        for ((name, _), raw) in shape.fields.into_iter().zip(&raw_types) {
            let field = self
                .field_receiver(receiver, &name)
                .ok_or_else(unsupported_record)?;
            fields.push(self.source_model_shape(&field, at, Some(raw))?);
            names.push(name);
        }
        let record = RecordModel {
            tail_type,
            tail_value,
            raw_types,
            names,
            fields,
        };
        let ty = runtime_model::product_type(&record.types(), record.tail_type.clone())
            .map_err(|_| unsupported_record())?;
        Ok(ModelShape {
            ty,
            conversion: ModelConversion::Record(record),
        })
    }

    pub(super) fn source_enum_model(
        &self,
        receiver: &Receiver,
        at: Node<'_>,
        available: &[(Receiver, Term)],
    ) -> Result<(runtime_model::EnumShape, Vec<Vec<Term>>)> {
        if self.traits.has_declared_model(receiver)
            || self.traits.model_bound(self, receiver).is_some()
        {
            return Err(unsupported(
                at,
                "a structural variant of an enum with a declared model",
            ));
        }
        if self.structural_components_use_declared_models(receiver) {
            if let ModelConversion::Enum(model) =
                self.source_model_shape(receiver, at, None)?.conversion
            {
                let variants = model.types();
                return Ok((model.shape, variants));
            }
            return Err(unsupported(at, "this declared enum model"));
        }
        self.traits
            .enum_model(receiver, available)
            .ok_or_else(|| unsupported(at, "this logical enum representation"))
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
            K::ModelExpr => {
                let place = model_argument(expression).ok()?;
                self.declared_model_receiver(place)
                    .or_else(|| self.model_value_receiver(place))
            }
            K::FinalExpr => {
                let place = final_operand(expression).ok()?;
                self.declared_model_receiver(place)
                    .or_else(|| self.model_value_receiver(place))
            }
            K::CallExpr => self.call_model_receiver(expression),
            _ => self.runtime_receiver(expression),
        }
    }

    fn call_model_receiver(&self, call: Node<'_>) -> Option<Receiver> {
        let target = children(call).into_iter().find(|n| n.kind() != K::Args)?;
        match capture_builtin(self.resolved, self.file, target) {
            Some("model") => {
                let place = model_argument(call).ok()?;
                return self
                    .declared_model_receiver(place)
                    .or_else(|| self.model_value_receiver(place));
            }
            Some("final") => {
                let place = final_operand(call).ok()?;
                return self
                    .declared_model_receiver(place)
                    .or_else(|| self.model_value_receiver(place));
            }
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
        let snapshot = self.snapshot_value_receiver(base);
        let runtime = self.declared_model_receiver(base);
        let receiver = snapshot
            .clone()
            .or_else(|| runtime.clone())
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
        let world = &self.resolved.world;
        let visible = world.visibility_permits(field.vis, adt.file, self.file);
        if !visible {
            return Err(Box::new(
                Diagnostic::new(
                    proverb_types::codes::MEMBER_NOT_VISIBLE,
                    format!(
                        "the field `{}` of `{}` is visible only in {}",
                        field.name,
                        adt.name,
                        world.visibility_reach(field.vis, adt.file)
                    ),
                    name.span(),
                    "used here, outside it",
                )
                .help("use a public operation or prove a fact about the whole model"),
            ));
        }
        let value = if runtime.is_some() {
            self.raw_capture_value(base)?
        } else {
            self.expr(base)?
        };
        if snapshot.is_some() {
            return self
                .traits
                .snapshot_field(
                    &receiver,
                    &self.snapshot_carriers(),
                    value,
                    name.text(self.text),
                )
                .ok_or_else(|| unsupported(expression, "this snapshot field"));
        }
        if runtime.is_none()
            && self.structural_components_use_declared_models(&receiver)
            && let ModelConversion::Record(record) = self
                .source_model_shape(&receiver, expression, None)?
                .conversion
        {
            let index = record
                .names
                .iter()
                .position(|field| field == name.text(self.text))
                .ok_or_else(|| unsupported(expression, "this structural model field"))?;
            return runtime_model::project(&record.types(), &record.tail_type, value, index)
                .map_err(|_| unsupported(expression, "this structural model field"));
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
}

//! Snapshot annotations and checked reads of runtime places.
use super::*;
use proverb_core::{Ty, runtime_model};

/// The finite certificate holds the model value and a proof of its range.
fn integer_snapshot(integer: proverb_types::IntTy, target: proverb_target::Target) -> (Term, Term) {
    proverb_core::runtime_model::integer_snapshot(integer.bits(target), integer.signed())
        .expect("the target and integer declaration determine a supported width")
}

enum SnapshotSource {
    LogicalValue,
    SharedPrimitiveToken,
    Runtime(Receiver),
}

fn product_pair(value: &Term) -> Option<(&Term, &Term)> {
    let (head, fields) = search::spine(value);
    let [_, _, first, second] = fields.as_slice() else {
        return None;
    };
    matches!(head, Term::Constant { name, levels } if name == "PSigma.mk" && levels == &[1, 1])
        .then_some((*first, *second))
}

/// Read the canonical constructor of a checked model. The outer product
/// contains the discriminated payload and a nominal marker. Each true
/// discriminator advances one variant, while false selects its field product.
fn known_enum_payload<'a>(
    value: &'a Term,
    variants: &[(String, Vec<Ty>)],
) -> Option<(usize, Vec<&'a Term>)> {
    let (mut payload, _) = product_pair(value)?;
    for (index, (_, fields)) in variants.iter().enumerate() {
        let (tag, rest) = product_pair(payload)?;
        match tag {
            Term::Constant { name, levels } if name == "Bool.true" && levels.is_empty() => {
                payload = rest;
            }
            Term::Constant { name, levels } if name == "Bool.false" && levels.is_empty() => {
                let mut product = rest;
                let mut values = Vec::with_capacity(fields.len());
                for _ in fields {
                    let (field, remaining) = product_pair(product)?;
                    values.push(field);
                    product = remaining;
                }
                return matches!(product, Term::Constant { name, levels }
                    if name == "PUnit.unit" && levels == &[1])
                .then_some((index, values));
            }
            _ => return None,
        }
    }
    None
}

impl Context<'_> {
    pub(super) fn check_erased_statement(
        &mut self,
        statement: Node<'_>,
        ty: &Term,
    ) -> Result<bool> {
        if snapshot_binding(statement) && self.check(ty.clone(), Term::Sort { level: 1 }) {
            let binding = statement
                .child(K::IdentPat)
                .and_then(|p| p.child(K::Ident))
                .ok_or_else(|| unsupported(statement, "this snapshot binding pattern"))?;
            self.snapshot_bindings.insert(binding.index());
            Ok(true)
        } else if self.check(ty.clone(), Term::Sort { level: 0 }) {
            Ok(false)
        } else {
            Err(unsupported(
                statement,
                "a non-proof binding in erased runtime proof code",
            ))
        }
    }

    pub(super) fn declared_snapshot(&self, annotation: Node<'_>) -> Option<Receiver> {
        if annotation.kind() != K::PathType {
            return None;
        }
        let segment = annotation
            .children()
            .filter(|n| n.kind() == K::PathSeg)
            .last()?;
        let name = segment.child(K::Ident)?;
        if !matches!(resolved_at(self.resolved, self.file, name.index()), Some(Def::Builtin(i))
            if proverb_resolve::names::BUILTIN[i as usize].0 == "Snap")
        {
            return None;
        }
        let receiver = self
            .traits
            .receiver(self, one(segment.child(K::GenericArgs)?).ok()?)
            .ok()?;
        matches!(receiver, Receiver::Item(_) | Receiver::Applied(_, _)).then_some(receiver)
    }

    pub(super) fn snapshot_value_receiver(&self, expression: Node<'_>) -> Option<Receiver> {
        match expression.kind() {
            K::ParenExpr | K::ExprStmt => self.snapshot_value_receiver(one(expression).ok()?),
            K::SnapExpr => {
                let SnapshotSource::Runtime(receiver) =
                    self.snapshot_source(one(expression).ok()?).ok()?
                else {
                    return None;
                };
                Some(receiver)
            }
            K::PathExpr => {
                let token = one(expression).ok()?.child(K::Ident)?;
                let Def::Local(local) = resolved_at(self.resolved, self.file, token.index())?
                else {
                    return None;
                };
                self.snapshot_values.get(&local.decl).cloned()
            }
            K::FieldExpr => {
                let base = one(expression).ok()?;
                let receiver = self.snapshot_value_receiver(base)?;
                let name = expression
                    .children()
                    .skip_while(|n| n.kind() != K::Dot)
                    .find(|n| n.kind() == K::Ident)?;
                self.field_receiver(&receiver, name.text(self.text))
            }
            _ => None,
        }
    }

    pub(super) fn snapshot(&self, receiver: &Receiver) -> Option<Term> {
        if *receiver == Receiver::SelfType
            && let Some(position) = self.self_snapshot_parameter
        {
            return Some(Term::Bound {
                index: (self.parameters.len() - 1 - position) as u32,
            });
        }
        self.traits.snapshot(receiver)
    }
    // Use the declared source type. A runtime u32 also has Nat as its model,
    // but its snapshot requires a range proof.
    pub(super) fn identity_snapshot_type(&self, annotation: Node<'_>) -> bool {
        if annotation.kind() == K::ProofType
            || annotation.kind() == K::TupleType && children(annotation).is_empty()
        {
            return true;
        }
        if annotation.kind() != K::PathType {
            return false;
        }
        let Some(token) = annotation
            .children()
            .filter(|n| n.kind() == K::PathSeg)
            .last()
            .and_then(|segment| {
                segment
                    .child(K::Ident)
                    .or_else(|| segment.child(K::SelfUpper))
            })
        else {
            return false;
        };
        match resolved_at(self.resolved, self.file, token.index()) {
            Some(Def::SelfType) => self.scope().is_some_and(|scope| {
                let owner = scope.trait_owner.or_else(|| {
                    match self.checked.sigs.impls[scope.owner?.0 as usize]
                        .interface
                        .as_ref()?
                        .0
                    {
                        Def::Item(id) => Some(id),
                        _ => None,
                    }
                });
                owner.is_some_and(|id| self.resolved.world.is_std_item(id, "perm", "Fungible"))
            }),
            Some(Def::Builtin(i)) => matches!(
                proverb_resolve::names::BUILTIN[i as usize].0,
                "Nat" | "Int" | "Prop" | "Snap"
            ),
            Some(Def::Local(local)) => self.scope().is_some_and(|scope| {
                scope.generics.iter().any(|p| {
                    p.decl == local.decl && p.copy && logical_carrier(self.resolved, scope.file, p)
                })
            }),
            Some(Def::Item(item)) => self.checked.sigs.adts.get(&item).is_some_and(|adt| {
                adt.logical && adt.copy && !self.names.token_records.contains(&item)
            }),
            _ => false,
        }
    }

    pub(super) fn logical_parameter_annotation<'s>(&self, annotation: Node<'s>) -> Node<'s> {
        if annotation.kind() == K::RefType
            && annotation.child(K::Mut).is_none()
            && let Ok(value) = one(annotation)
            && self.identity_snapshot_type(value)
        {
            value
        } else {
            annotation
        }
    }

    fn snapshot_source(&self, place: Node<'_>) -> Result<SnapshotSource> {
        if capture_form(self.resolved, self.file, place) == Some("final") {
            return match self.snapshot_source(final_operand(place)?)? {
                SnapshotSource::SharedPrimitiveToken => {
                    Err(unsupported(place, "a final snapshot of a shared token"))
                }
                source => Ok(source),
            };
        }
        match place.kind() {
            K::ParenExpr => return self.snapshot_source(one(place)?),
            K::FieldExpr => {
                let base = one(place)?;
                let SnapshotSource::Runtime(receiver) = self.snapshot_source(base)? else {
                    return Err(unsupported(place, "a projected logical snapshot"));
                };
                let name = place
                    .children()
                    .skip_while(|n| n.kind() != K::Dot)
                    .find(|n| n.kind() == K::Ident)
                    .ok_or_else(|| unsupported(place, "this snapshot field"))?;
                return self
                    .field_receiver(&receiver, name.text(self.text))
                    .map(SnapshotSource::Runtime)
                    .ok_or_else(|| unsupported(place, "this snapshot field's source type"));
            }
            K::PathExpr => {}
            _ => {
                return Err(unsupported(
                    place,
                    "a snapshot outside a binding or field place",
                ));
            }
        }
        let mut segments = place.children().filter(|n| n.kind() == K::PathSeg);
        let segment = segments
            .next()
            .ok_or_else(|| unsupported(place, "this snapshot place"))?;
        if segments.next().is_some()
            || place.child(K::ValueArgs).is_some()
            || segment.child(K::GenericArgs).is_some()
            || segment.child(K::ValueArgs).is_some()
        {
            return Err(unsupported(place, "a snapshot outside a plain binding"));
        }
        let name = segment
            .children()
            .find(|n| matches!(n.kind(), K::Ident | K::SelfLower))
            .and_then(|name| resolved_at(self.resolved, self.file, name.index()));
        let Some(Def::Local(local)) = name else {
            return Err(unsupported(place, "a snapshot without a local place"));
        };
        let scope = self
            .scope()
            .ok_or_else(|| unsupported(place, "a snapshot outside a function"))?;
        // Use the source declaration, even when a different type's model
        // happens to have the same logical representation.
        let receiver = if local.kind == proverb_resolve::LocalKind::Result {
            Receiver::from_type(self.checked, scope.ret, &scope.generics)
        } else if let Some(param) = scope.params.iter().find(|p| p.decl == local.decl) {
            if scope.resource_step
                && param.mode == proverb_types::Mode::Shr
                && resource::token(self.checked, param.ty)
            {
                // The typed ledger keeps the shared parameter live throughout
                // the step. A primitive token's snapshot carries only unit.
                return Ok(SnapshotSource::SharedPrimitiveToken);
            }
            if scope.logic
                && self
                    .resolved
                    .world
                    .file(scope.file)
                    .parsed
                    .tree
                    .node(scope.node)
                    .child(K::Params)
                    .into_iter()
                    .flat_map(|params| params.children())
                    .filter(|p| p.kind() == K::Param)
                    .find(|p| p.child(K::Ident).is_some_and(|n| n.index() == param.decl))
                    .and_then(|p| one(p).ok())
                    .is_some_and(|annotation| {
                        self.identity_snapshot_type(self.logical_parameter_annotation(annotation))
                    })
            {
                return Ok(SnapshotSource::LogicalValue);
            }
            Receiver::from_type(self.checked, param.ty, &scope.generics)
        } else {
            self.runtime_receiver(place)
        };
        receiver
            .map(SnapshotSource::Runtime)
            .ok_or_else(|| unsupported(place, "a snapshot of this place type"))
    }
    pub(super) fn snapshot_read(&mut self, at: Node<'_>) -> Result<Term> {
        if let Some((_, position)) = self
            .resource_snapshots
            .iter()
            .find(|(node, _)| *node == at.index())
        {
            return Ok(Term::Bound {
                index: (self.parameters.len() - 1 - position) as u32,
            });
        }
        let place = one(at)?;
        if let Some(record) = self.shared_record(place) {
            let (schema, item, depth) = (record.schema.clone(), record.item, record.depth);
            return schema.snapshot(self, at, item, depth);
        }
        let receiver = match self.snapshot_source(place)? {
            SnapshotSource::LogicalValue => return self.expr(place),
            SnapshotSource::SharedPrimitiveToken => return Ok(cu("PUnit.unit", vec![1])),
            SnapshotSource::Runtime(receiver) => receiver,
        };
        let ty = self
            .traits
            .snapshot_receiver_type(&receiver)
            .ok_or_else(|| unsupported(place, "a snapshot of this place type"))?;
        let value = self.expr(place)?;
        self.snapshot_value(place, &ty, value)
    }

    fn snapshot_value(&mut self, place: Node<'_>, ty: &Ty, value: Term) -> Result<Term> {
        let (width, signed) = match ty {
            Ty::Bool | Ty::Unit => return Ok(value),
            Ty::Int(width) => (*width, false),
            Ty::SInt(width) => (*width, true),
            Ty::Named(_) | Ty::Apply(_, _, _) => {
                if let Ok((shape, variants)) =
                    runtime_model::enum_snapshot(&self.traits.model_program, ty)
                {
                    return self.enum_snapshot(place, ty, &shape, &variants, value);
                }
                return self.record_snapshot(place, ty, value);
            }
            _ => return Err(unsupported(place, "a snapshot of this place type")),
        };
        let (domain, family) = runtime_model::integer_snapshot(width, signed)
            .map_err(|_| unsupported(place, "a snapshot of this integer type"))?;
        let bound = app(family.clone(), value.clone());
        let proof = self.proof(&bound).ok_or_else(|| {
            let reason = if signed {
                "a signed snapshot without range evidence for the current value"
            } else {
                "an unsigned snapshot without range evidence for the current value"
            };
            unsupported(place, reason)
        })?;
        Ok(apps(
            cu("PSigma.mk", vec![1, 0]),
            [domain, family, value, proof],
        ))
    }

    fn enum_snapshot(
        &mut self,
        place: Node<'_>,
        ty: &Ty,
        shape: &runtime_model::EnumShape,
        variants: &[Vec<Term>],
        value: Term,
    ) -> Result<Term> {
        let diagnostic = || unsupported(place, "a snapshot capture of this enum type");
        let payload = runtime_model::enum_payload_type(variants).map_err(|_| diagnostic())?;
        let (marker, tail) = runtime_model::marker(&shape.origin).map_err(|_| diagnostic())?;
        let snapshot = runtime_model::product_type(std::slice::from_ref(&payload), marker.clone())
            .map_err(|_| diagnostic())?;
        if self.check(value.clone(), snapshot.clone()) {
            return Ok(value);
        }

        let pack = |variant, values: &[Term], depth| {
            let shift = |term| traits::shifted(term, depth, 0);
            let types = variants
                .iter()
                .map(|fields| fields.iter().map(shift).collect())
                .collect::<Vec<_>>();
            let contents = runtime_model::enum_payload_value(&types, variant, values)
                .map_err(|_| diagnostic())?;
            runtime_model::product_value(
                &[shift(&payload)],
                shift(&marker),
                &[contents],
                shift(&tail),
            )
            .map_err(|_| diagnostic())
        };
        let representation = self.comparison_form(&value).ok_or_else(diagnostic)?;
        let captured =
            if let Some((variant, fields)) = known_enum_payload(&representation, &shape.variants) {
                let values = shape.variants[variant]
                    .1
                    .iter()
                    .zip(fields)
                    .map(|(ty, field)| self.snapshot_value(place, ty, field.clone()))
                    .collect::<Result<Vec<_>>>()?;
                pack(variant, &values, 0)?
            } else {
                let (model, types) =
                    runtime_model::enum_model(&self.traits.model_program, &Default::default(), ty)
                        .map_err(|_| diagnostic())?;
                let subject = runtime_model::enum_elimination::Observed::new(
                    &types,
                    &model.origin,
                    representation.clone(),
                )
                .map_err(|_| diagnostic())?;
                let parameters = self.parameters.len();
                let locals = self.local_values.len();
                let mut premises = self.visible_proof_parameters();
                premises.extend(self.local_values.iter().map(|(_, value, depth)| {
                    traits::shifted(value, (parameters - depth) as u32, 0)
                }));
                let handlers: Result<Vec<_>> = (|| {
                    let mut handlers = Vec::with_capacity(types.len());
                    for (variant, fields) in types.iter().enumerate() {
                        for (index, domain) in fields.iter().enumerate() {
                            self.parameters
                                .push((u32::MAX, traits::shifted(domain, index as u32, 0)));
                        }
                        let count = fields.len() as u32;
                        let arguments = (0..count)
                            .rev()
                            .map(|index| Term::Bound { index })
                            .collect::<Vec<_>>();
                        let (guard, constructor) = subject
                            .branch(variant, &arguments)
                            .map_err(|_| diagnostic())?;
                        self.parameters.push((u32::MAX, guard));
                        let depth = count + 1;
                        let rule = opening::Rewrite {
                            left: traits::shifted(&representation, depth, 0),
                            right: traits::shifted(&constructor, 1, 0),
                            ty: traits::shifted(&subject.ty, depth, 0),
                            equation: Term::Bound { index: 0 },
                            level: 1,
                            parameters: self.parameters.len(),
                        };
                        for fact in &premises {
                            let fact = traits::shifted(fact, depth, 0);
                            if let Some(proof) = self.snapshot_branch_fact(fact, &rule) {
                                self.local_values
                                    .push((u32::MAX, proof, self.parameters.len()));
                            }
                        }
                        let values = shape.variants[variant]
                            .1
                            .iter()
                            .zip(arguments)
                            .map(|(ty, field)| {
                                self.snapshot_value(place, ty, traits::shifted(&field, 1, 0))
                            })
                            .collect::<Result<Vec<_>>>()?;
                        let captured = pack(variant, &values, depth)?;
                        handlers.push(self.close_from(parameters, captured, true));
                        self.parameters.truncate(parameters);
                        self.local_values.truncate(locals);
                    }
                    Ok(handlers)
                })();
                self.parameters.truncate(parameters);
                self.local_values.truncate(locals);
                subject
                    .finish(1, &snapshot, &handlers?)
                    .map_err(|_| diagnostic())?
            };
        self.check(captured.clone(), snapshot)
            .then_some(captured)
            .ok_or_else(diagnostic)
    }

    fn record_snapshot(&mut self, place: Node<'_>, ty: &Ty, value: Term) -> Result<Term> {
        let program = &self.traits.model_program;
        let diagnostic = || unsupported(place, "a snapshot capture of this aggregate type");
        let (snapshot, types) =
            runtime_model::struct_snapshot(program, ty).map_err(|_| diagnostic())?;
        let (model, fields) = runtime_model::struct_model(program, &Default::default(), ty)
            .map_err(|_| diagnostic())?;
        let (model_tail, _) = runtime_model::marker(&model.origin).map_err(|_| diagnostic())?;
        let mut values = Vec::with_capacity(fields.len());
        for (index, (_, field_ty)) in snapshot.fields.iter().enumerate() {
            let field = runtime_model::project(&fields, &model_tail, value.clone(), index)
                .map_err(|_| diagnostic())?;
            values.push(self.snapshot_value(place, field_ty, field)?);
        }
        let (tail_type, tail) =
            runtime_model::marker(&snapshot.origin).map_err(|_| diagnostic())?;
        runtime_model::product_value(&types, tail_type, &values, tail).map_err(|_| diagnostic())
    }

    /// Translate a snapshot annotation without going through the source type's
    /// replaceable Model implementation.
    pub(super) fn snapshot_type(&mut self, path: Node<'_>, segment: Node<'_>) -> Result<Term> {
        if path.child(K::ValueArgs).is_some()
            || path.children().any(|part| {
                part.child(K::ValueArgs).is_some()
                    || part.index() != segment.index() && part.child(K::GenericArgs).is_some()
            })
        {
            return Err(unsupported(
                path,
                "indices or qualifier arguments on a snapshot type",
            ));
        }
        let arguments = segment
            .child(K::GenericArgs)
            .map(children)
            .unwrap_or_default();
        let [arg] = arguments.as_slice() else {
            return Err(unsupported(path, "a snapshot without one type argument"));
        };
        if resource::token_path(self.resolved, self.file, *arg) {
            resource::token_type(self, *arg)?;
            return Ok(cu("PUnit", vec![1]));
        }
        if arg.kind() == K::ProofType {
            let proposition = self.ty(*arg)?;
            if !self.check(proposition.clone(), Term::Sort { level: 0 }) {
                return Err(self.mismatch(*arg));
            }
            return Ok(proposition);
        }
        let arg_segment = arg.children().filter(|n| n.kind() == K::PathSeg).last();
        let def = arg_segment
            .and_then(|seg| seg.child(K::Ident).or_else(|| seg.child(K::SelfUpper)))
            .and_then(|name| resolved_at(self.resolved, self.file, name.index()));
        match def {
            Some(Def::Builtin(i)) => {
                let name = proverb_resolve::names::BUILTIN[i as usize].0;
                if name == "Snap" {
                    return self.ty(*arg);
                }
                if arg.child(K::ValueArgs).is_none()
                    && !arg.children().any(|part| {
                        part.child(K::GenericArgs).is_some() || part.child(K::ValueArgs).is_some()
                    })
                {
                    if matches!(name, "bool" | "Int" | "Nat" | "Prop") {
                        return self.builtin(*arg, name);
                    }
                    if let Some(integer) = proverb_types::IntTy::from_name(name) {
                        let (domain, family) = integer_snapshot(integer, self.checked.sigs.target);
                        return Ok(apps(cu("PSigma", vec![1, 0]), [domain, family]));
                    }
                }
            }
            Some(Def::Local(_)) if self.identity_snapshot_type(*arg) => {
                return self.ty(*arg);
            }
            Some(Def::SelfType | Def::Item(_)) => {
                let receiver = self.traits.receiver(self, *arg)?;
                self.model_requirements(&receiver, *arg)?;
                return self
                    .snapshot(&receiver)
                    .ok_or_else(|| unsupported(*arg, "this receiver's structural snapshot"));
            }
            _ => {}
        }
        Err(unsupported(*arg, "the structural snapshot of this type"))
    }
}

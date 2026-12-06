//! Snapshot annotations and checked reads of runtime places.
use super::*;
use proverb_core::typed_postcondition::control::{Origin, PointState};
use proverb_core::{EntrySnapshotPlace, Ty, runtime_model};

/// Only the scalar snapshot types have built-in logical equivalence.
pub(super) fn is_bounded_integer_type(ty: &Term) -> bool {
    let (head, arguments) = search::spine(ty);
    let [carrier, family] = arguments.as_slice() else {
        return false;
    };
    if !matches!(head, Term::Constant { name, levels } if name == "PSigma" && levels == &[1, 0]) {
        return false;
    }
    static SNAPSHOTS: std::sync::LazyLock<Vec<(Term, Term)>> = std::sync::LazyLock::new(|| {
        [false, true]
            .into_iter()
            .flat_map(|signed| {
                [8, 16, 32, 64, 128].map(move |width| {
                    runtime_model::integer_snapshot(width, signed).expect("supported integer width")
                })
            })
            .collect()
    });
    SNAPSHOTS
        .iter()
        .any(|(ty, range)| *carrier == ty && *family == range)
}

/// The finite certificate holds the model value and a proof of its range.
fn integer_snapshot(integer: proverb_types::IntTy, target: proverb_target::Target) -> (Term, Term) {
    proverb_core::runtime_model::integer_snapshot(integer.bits(target), integer.signed())
        .expect("the target and integer declaration determine a supported width")
}

enum SnapshotSource {
    LogicalValue,
    Runtime(Receiver),
}

struct SnapshotScope {
    models: runtime_model::Models,
    snapshots: runtime_model::Models,
    receivers: crate::HashMap<String, Receiver>,
}

impl SnapshotScope {
    fn shifted(&self, depth: u32) -> Self {
        let shift = |models: &runtime_model::Models| {
            models
                .iter()
                .map(|(name, ty)| (name.clone(), traits::shifted(ty, depth, 0)))
                .collect()
        };
        Self {
            models: shift(&self.models),
            snapshots: shift(&self.snapshots),
            receivers: self.receivers.clone(),
        }
    }
}

pub(super) struct EntrySnapshotField {
    receiver: Receiver,
    model_projection: Term,
    image: Term,
    depth: usize,
}

struct CallField {
    result: usize,
    snapshot: usize,
    ty: Ty,
    fields: Vec<u32>,
}

pub(super) struct ObservedCallOutputs {
    fields: Vec<CallField>,
    variants: crate::HashMap<usize, EnumSnapshots>,
    models: runtime_model::Models,
    depth: usize,
}

fn guarded_snapshot_carrier(mut domain: &Term, position: usize) -> Option<usize> {
    // The checked witness domain names its carrier below the payload and
    // constructor equation binders, even when other types share a layout.
    let mut parameters = 0;
    while let Term::Pi { body, .. } = domain {
        parameters += 1;
        domain = body;
    }
    let Term::Bound { index } = domain else {
        return None;
    };
    position.checked_sub((*index as usize).checked_sub(parameters)? + 1)
}

#[derive(Clone)]
struct EnumSnapshotWitness {
    variant: usize,
    path: Vec<u32>,
    receiver: Receiver,
    binder: usize,
}

pub(super) struct EnumSnapshots {
    ty: Ty,
    witnesses: Vec<EnumSnapshotWitness>,
}

#[derive(Clone)]
pub(super) struct MatchedEnumSnapshot {
    entry: usize,
    first_payload: usize,
    guard: usize,
    tag: String,
}

fn has_abstract_payload(ty: &Ty) -> bool {
    match ty {
        Ty::Param(_) => true,
        Ty::Apply(_, arguments, _) => arguments.iter().any(has_abstract_payload),
        _ => false,
    }
}

fn requested_snapshot_parameters(
    receiver: &Receiver,
    requested: &mut std::collections::BTreeSet<u32>,
) {
    match receiver {
        Receiver::Local(declaration) => {
            requested.insert(*declaration);
        }
        Receiver::Applied(_, arguments) => {
            for argument in arguments {
                requested_snapshot_parameters(argument, requested);
            }
        }
        _ => {}
    }
}

fn select_call_snapshots(
    function: &proverb_core::FnDecl,
    receivers: &crate::HashMap<&str, Receiver>,
    groups: &[(Receiver, Vec<EntrySnapshotPlace>)],
    requested: &std::collections::BTreeSet<u32>,
    program: &proverb_core::Program,
    post: &mut proverb_core::TypedPostcondition,
) {
    use proverb_core::{Arg, Place, RVal, Stmt};
    let mut types = function
        .params
        .iter()
        .map(|p| (p.name.as_str(), &p.ty))
        .collect::<crate::HashMap<_, _>>();
    let mut destinations = std::collections::BTreeSet::new();
    let mut finals = std::collections::BTreeSet::new();
    for statement in runtime::body_statements(function) {
        match statement {
            Stmt::Var(name, ty) if has_abstract_payload(ty) => {
                types.insert(name.as_str(), ty);
            }
            Stmt::Assign(
                Place::Loc(name),
                RVal::Call(_, args, ..) | RVal::Instance(_, args, ..),
            ) => {
                destinations.insert(name.as_str());
                finals.extend(args.iter().filter_map(|arg| match arg {
                    Arg::Mut(Place::Loc(name)) => Some(name.as_str()),
                    _ => None,
                }));
            }
            _ => {}
        }
    }
    let result_types = &mut post.call_result_snapshot_types;
    result_types.clear();
    post.call_result_snapshots.clear();
    post.call_result_snapshot_fields.clear();
    post.call_result_snapshot_variants.clear();
    post.call_final_snapshots.clear();
    let mut group_for = |parameter: &str| {
        let receiver @ Receiver::Local(declaration) = receivers.get(parameter)? else {
            return None;
        };
        if !requested.contains(declaration) {
            return None;
        }
        let group = groups
            .iter()
            .position(|(r, _)| r == receiver)
            .unwrap_or_else(|| {
                let result_type = Ty::Param(parameter.to_owned());
                groups.len()
                    + result_types
                        .iter()
                        .position(|ty| ty == &result_type)
                        .unwrap_or_else(|| {
                            let index = result_types.len();
                            result_types.push(result_type);
                            index
                        })
            });
        Some(group as u32)
    };
    for name in finals {
        if let Some(Ty::Param(parameter)) = types.get(name)
            && let Some(group) = group_for(parameter)
        {
            post.call_final_snapshots.push((name.to_owned(), group));
        }
    }
    for name in destinations {
        let Some(&ty) = types.get(name) else { continue };
        if let Ty::Param(parameter) = ty {
            if let Some(group) = group_for(parameter) {
                post.call_result_snapshots.push((name.to_owned(), group));
            }
        } else {
            let fields = runtime_model::record_parameter_fields(program, ty)
                .into_iter()
                .filter_map(|(path, parameter)| Some((path, group_for(&parameter)?)))
                .collect::<Vec<_>>();
            if !fields.is_empty() {
                post.call_result_snapshot_fields
                    .push((name.to_owned(), fields));
            }
            let mut variants =
                std::collections::BTreeMap::<u32, proverb_core::CallSnapshotPaths>::new();
            for (variant, fields, parameter) in runtime_model::enum_parameter_fields(program, ty) {
                if let Some(group) = group_for(&parameter) {
                    variants.entry(variant).or_default().push((fields, group));
                }
            }
            if !variants.is_empty() {
                post.call_result_snapshot_variants
                    .push((name.to_owned(), variants.into_iter().collect()));
            }
        }
    }
}

fn product_pair(value: &Term) -> Option<(&Term, &Term)> {
    let (head, fields) = search::spine(value);
    let [_, _, first, second] = fields.as_slice() else {
        return None;
    };
    matches!(head, Term::Constant { name, levels } if name == "PSigma.mk" && levels == &[1, 1])
        .then_some((*first, *second))
}

fn exact_conjunct(ty: &Term, wanted: &Term, proof: Term) -> Option<Term> {
    if ty == wanted {
        return Some(proof);
    }
    let (Term::Constant { name, levels }, fields) = search::spine(ty) else {
        return None;
    };
    let [left, right] = fields.as_slice() else {
        return None;
    };
    if name != "And" || !levels.is_empty() {
        return None;
    }
    for (projection, part) in [("And.left", *left), ("And.right", *right)] {
        let projected = apps(
            c(projection),
            [(*left).clone(), (*right).clone(), proof.clone()],
        );
        if let Some(found) = exact_conjunct(part, wanted, projected) {
            return Some(found);
        }
    }
    None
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
        if captured_value_binding(statement) && self.check(ty.clone(), Term::Sort { level: 1 }) {
            let binding = statement
                .child(K::IdentPat)
                .and_then(|p| p.child(K::Ident))
                .ok_or_else(|| unsupported(statement, "this logical capture binding pattern"))?;
            self.erased_value_bindings.insert(binding.index());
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
        self.traits.snapshot_in(receiver, &self.snapshot_carriers())
    }

    pub(super) fn snapshot_carriers(&self) -> Vec<(Receiver, Term)> {
        self.snapshot_parameters
            .iter()
            .map(|(receiver, position)| {
                (
                    receiver.clone(),
                    Term::Bound {
                        index: (self.parameters.len() - 1 - position) as u32,
                    },
                )
            })
            .collect()
    }
    // Use the declared source type. A runtime u32 also has Nat as its model,
    // but its snapshot requires a range proof.
    fn identity_snapshot_type(&self, annotation: Node<'_>) -> bool {
        if annotation.kind() == K::ProofType {
            return true;
        }
        if annotation.kind() != K::PathType {
            return false;
        }
        let Some(token) = annotation
            .children()
            .filter(|n| n.kind() == K::PathSeg)
            .last()
            .and_then(|segment| segment.child(K::Ident))
        else {
            return false;
        };
        match resolved_at(self.resolved, self.file, token.index()) {
            Some(Def::Builtin(i)) => matches!(
                proverb_resolve::names::BUILTIN[i as usize].0,
                "Nat" | "Int" | "Prop" | "Snap"
            ),
            Some(Def::Local(local)) => self.scope().is_some_and(|scope| {
                scope.generics.iter().any(|p| {
                    p.decl == local.decl && p.copy && logical_carrier(self.resolved, scope.file, p)
                })
            }),
            _ => false,
        }
    }

    fn snapshot_source(&self, place: Node<'_>) -> Result<SnapshotSource> {
        if capture_form(self.resolved, self.file, place) == Some("final") {
            return self.snapshot_source(final_operand(place)?);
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
        if self.model_values.contains_key(&local.decl)
            || self.snapshot_values.contains_key(&local.decl)
        {
            return Ok(SnapshotSource::LogicalValue);
        }
        let scope = self
            .scope()
            .ok_or_else(|| unsupported(place, "a snapshot outside a function"))?;
        // Use the source declaration, even when a different type's model
        // happens to have the same logical representation.
        let receiver = if local.kind == proverb_resolve::LocalKind::Result {
            Receiver::from_type(self.checked, scope.ret, &scope.generics)
        } else if let Some(param) = scope.params.iter().find(|p| p.decl == local.decl) {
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
                    .is_some_and(|annotation| self.identity_snapshot_type(annotation))
            {
                return Ok(SnapshotSource::LogicalValue);
            }
            Receiver::from_type(self.checked, param.ty, &scope.generics)
        } else if scope.receiver.is_some_and(|(_, decl)| decl == local.decl) {
            scope
                .self_ty
                .and_then(|ty| Receiver::from_type(self.checked, ty, &scope.generics))
        } else {
            self.runtime_receiver(place)
        };
        receiver
            .map(SnapshotSource::Runtime)
            .ok_or_else(|| unsupported(place, "a snapshot of this place type"))
    }
    /// A contract model is symbolic. Collect the concrete integer bounds here
    /// before checking the proposition under their common evidence binder.
    pub(super) fn contract_snapshot_ranges(&mut self, node: Node<'_>, ranges: &mut Vec<Term>) {
        let explicit_snapshot = node.kind() == K::SnapExpr;
        let place = if explicit_snapshot {
            one(node).ok()
        } else if !self.traits.has_declared_models() {
            None
        } else if capture_form(self.resolved, self.file, node) == Some("model") {
            model_argument(node).ok()
        } else {
            Some(node)
        };
        if let Some(place) = place
            && let Ok(SnapshotSource::Runtime(receiver)) = self.snapshot_source(place)
            && (explicit_snapshot || self.uses_declared_model(&receiver))
            && let Some(ty) = self.traits.snapshot_receiver_type(&receiver)
        {
            let paths = match &ty {
                Ty::Int(_) | Ty::SInt(_) | Ty::TargetInt(..) => vec![vec![]],
                Ty::Named(_) | Ty::Apply(..) => {
                    runtime_model::record_integer_fields(&self.traits.model_program, &ty)
                }
                _ => vec![],
            };
            let variants = runtime_model::enum_integer_fields(&self.traits.model_program, &ty);
            if (!paths.is_empty() || variants.is_some())
                && let Ok(value) = self.raw_capture_value(place)
            {
                let program = &self.traits.model_program;
                let models = Default::default();
                if let Some(positions) = variants
                    && let Ok(premise) =
                        runtime_model::enum_range(program, &models, &ty, value.clone(), &positions)
                    && !ranges.contains(&premise)
                {
                    ranges.push(premise);
                }
                for path in paths {
                    if let Ok(premise) = runtime_model::integer_range_at_path(
                        Some(program),
                        &models,
                        &ty,
                        value.clone(),
                        &path,
                    ) && !ranges.contains(&premise)
                    {
                        ranges.push(premise);
                    }
                }
            }
            return;
        }
        for child in node.children().filter(|child| !child.is_token()) {
            self.contract_snapshot_ranges(child, ranges);
        }
    }

    pub(super) fn declared_model_receiver(&self, place: Node<'_>) -> Option<Receiver> {
        if self.traits.has_declared_models()
            && self.scope().is_some_and(|function| !function.logic)
            && let Ok(SnapshotSource::Runtime(receiver)) = self.snapshot_source(place)
        {
            Some(receiver)
        } else {
            None
        }
    }

    pub(super) fn apply_declared_model(&mut self, place: Node<'_>, raw: Term) -> Result<Term> {
        if let Some(receiver) = self.declared_model_receiver(place) {
            if let Some(conversion) = self
                .traits
                .declared_model_member(self, &receiver, "model", place)?
            {
                return Ok(app(
                    conversion,
                    self.snapshot_of_runtime_value(place, &receiver, raw)?,
                ));
            }
            if self.structural_components_use_declared_models(&receiver) {
                if self.traits.snapshot_receiver_type(&receiver).is_none() {
                    return Err(unsupported(
                        place,
                        "capturing this abstract structural model",
                    ));
                }
                let shape = self.source_model_shape(&receiver, place, None)?;
                return self.read_model_shape(&shape, place, raw);
            }
        }
        Ok(raw)
    }

    fn read_model_shape(
        &mut self,
        shape: &model_values::ModelShape,
        at: Node<'_>,
        raw: Term,
    ) -> Result<Term> {
        use model_values::ModelConversion;
        match &shape.conversion {
            ModelConversion::Identity => Ok(raw),
            ModelConversion::Declared(receiver, convert) => Ok(app(
                convert.clone(),
                self.snapshot_of_runtime_value(at, receiver, raw)?,
            )),
            ModelConversion::Enum(model) => self.read_enum_model_shape(shape, model, at, raw),
            ModelConversion::Record(record) => {
                let mut fields = Vec::with_capacity(record.fields.len());
                for (index, field) in record.fields.iter().enumerate() {
                    let value = runtime_model::project(
                        &record.raw_types,
                        &record.tail_type,
                        raw.clone(),
                        index,
                    )
                    .map_err(|_| unsupported(at, "this structural model field"))?;
                    fields.push(self.read_model_shape(field, at, value)?);
                }
                runtime_model::product_value(
                    &record.types(),
                    record.tail_type.clone(),
                    &fields,
                    record.tail_value.clone(),
                )
                .map_err(|_| unsupported(at, "this structural model value"))
            }
        }
    }

    fn read_enum_model_shape(
        &mut self,
        shape: &model_values::ModelShape,
        model: &model_values::EnumModel,
        at: Node<'_>,
        raw: Term,
    ) -> Result<Term> {
        let diagnostic = || unsupported(at, "a structural model of this enum");
        let (tail, marker) =
            runtime_model::marker(&model.shape.origin).map_err(|_| diagnostic())?;
        let variants = model.types();
        let modeled_payload =
            runtime_model::enum_payload_type(&variants).map_err(|_| diagnostic())?;
        let pack = |variant, values: &[Term], depth| {
            let shift = |term| traits::shifted(term, depth, 0);
            let types = variants
                .iter()
                .map(|fields| fields.iter().map(shift).collect())
                .collect::<Vec<_>>();
            let value = runtime_model::enum_payload_value(&types, variant, values)
                .map_err(|_| diagnostic())?;
            runtime_model::product_value(
                &[shift(&modeled_payload)],
                shift(&tail),
                &[value],
                shift(&marker),
            )
            .map_err(|_| diagnostic())
        };
        if let Some(value) = self.comparison_form(&raw)
            && let Some((variant, fields)) = known_enum_payload(&value, &model.shape.variants)
        {
            let values = model.variants[variant]
                .iter()
                .zip(fields)
                .map(|(field, raw)| self.read_model_shape(field, at, raw.clone()))
                .collect::<Result<Vec<_>>>()?;
            return pack(variant, &values, 0);
        }
        if let Some(guarded) = self.guarded_enum_transform(
            &model.runtime_ty,
            &shape.ty,
            &raw,
            diagnostic,
            |cx, _, variant, depth| {
                let values = model.variants[variant]
                    .iter()
                    .enumerate()
                    .map(|(i, field)| {
                        cx.read_model_shape(
                            field,
                            at,
                            Term::Bound {
                                index: depth - i as u32,
                            },
                        )
                    })
                    .collect::<Result<Vec<_>>>()?;
                pack(variant, &values, depth + 1)
            },
        ) {
            return guarded;
        }
        let raw_payload =
            runtime_model::enum_payload_type(&model.raw_types).map_err(|_| diagnostic())?;
        let payload = runtime_model::project(std::slice::from_ref(&raw_payload), &tail, raw, 0)
            .map_err(|_| diagnostic())?;
        let motive = lam(raw_payload, traits::shifted(&shape.ty, 1, 0));
        let level = self.parameters.len();
        let handlers: Result<Vec<_>> = (|| {
            let mut handlers = Vec::with_capacity(model.variants.len());
            for (variant, fields) in model.variants.iter().enumerate() {
                let raw_types = &model.raw_types[variant];
                for (i, ty) in raw_types.iter().enumerate() {
                    self.parameters
                        .push((u32::MAX, traits::shifted(ty, i as u32, 0)));
                }
                let values = fields
                    .iter()
                    .enumerate()
                    .map(|(i, field)| {
                        let raw = Term::Bound {
                            index: (fields.len() - 1 - i) as u32,
                        };
                        self.read_model_shape(field, at, raw)
                    })
                    .collect::<Result<Vec<_>>>()?;
                let mut packed = pack(variant, &values, fields.len() as u32)?;
                for (i, ty) in raw_types.iter().enumerate().rev() {
                    packed = lam(traits::shifted(ty, i as u32, 0), packed);
                }
                self.parameters.truncate(level);
                handlers.push(packed);
            }
            Ok(handlers)
        })();
        self.parameters.truncate(level);
        runtime_model::enum_elimination::eliminate(
            1,
            &model.raw_types,
            &motive,
            &handlers?,
            payload,
        )
        .map_err(|_| diagnostic())
    }

    pub(super) fn snapshot_read(&mut self, at: Node<'_>) -> Result<Term> {
        let place = one(at)?;
        let receiver = match self.snapshot_source(place)? {
            SnapshotSource::LogicalValue => return self.expr(place),
            SnapshotSource::Runtime(receiver) => receiver,
        };
        let raw = self.raw_capture_value(place)?;
        self.snapshot_of_runtime_value(place, &receiver, raw)
    }

    fn snapshot_of_runtime_value(
        &mut self,
        place: Node<'_>,
        receiver: &Receiver,
        value: Term,
    ) -> Result<Term> {
        if matches!(receiver, Receiver::Local(_)) {
            return self.abstract_snapshot(place, receiver, value);
        }
        if let Some(ty) = self.traits.snapshot_receiver_type(receiver) {
            return self.snapshot_value(place, &ty, value, None);
        }
        let (ty, scope) = self
            .scoped_snapshot(receiver)
            .ok_or_else(|| unsupported(place, "a snapshot of this place type"))?;
        self.snapshot_value(place, &ty, value, Some(&scope))
    }

    fn scoped_snapshot(&self, receiver: &Receiver) -> Option<(Ty, SnapshotScope)> {
        let available = self.snapshot_carriers();
        let (ty, snapshots) = self.traits.representation_inputs(receiver, &available)?;
        // Assign the same type-parameter keys to both representations. The
        // raw models and snapshots may be different types.
        let mut models = runtime_model::Models::new();
        let mut receivers = crate::HashMap::default();
        for (index, (receiver, _)) in available.into_iter().enumerate() {
            let name = format!("$model{index}");
            models.insert(name.clone(), self.model(&receiver)?);
            receivers.insert(name, receiver);
        }
        Some((
            ty,
            SnapshotScope {
                models,
                snapshots,
                receivers,
            },
        ))
    }

    fn abstract_snapshot(
        &mut self,
        place: Node<'_>,
        receiver: &Receiver,
        value: Term,
    ) -> Result<Term> {
        // Structural computation can expose an entry value inside a known
        // record. Equality facts about a model do not establish its origin.
        let value = if matches!(value, Term::Bound { .. }) {
            value
        } else {
            self.comparison_form(&value).unwrap_or(value)
        };
        if let Term::Bound { index } = value
            && let Some(entry) = self.parameters.len().checked_sub(index as usize + 1)
            && let Some((source, snapshot)) = self.entry_snapshot_values.get(&entry)
            && source == receiver
        {
            return Ok(Term::Bound {
                index: (self.parameters.len() - 1 - snapshot) as u32,
            });
        }
        if let Term::Bound { index } = value
            && let Some(result) = self.parameters.len().checked_sub(index as usize + 1)
            && let Some(&snapshot) = self.call_snapshot_values.get(&result)
        {
            return Ok(Term::Bound {
                index: (self.parameters.len() - 1 - snapshot) as u32,
            });
        }
        if let Some(field) = self.entry_snapshot_fields.iter().find(|field| {
            &field.receiver == receiver
                && field.depth <= self.parameters.len()
                && traits::shifted(
                    &field.model_projection,
                    (self.parameters.len() - field.depth) as u32,
                    0,
                ) == value
        }) {
            return Ok(traits::shifted(
                &field.image,
                (self.parameters.len() - field.depth) as u32,
                0,
            ));
        }
        if let Some(image) = self.call_field_snapshot(&value) {
            return Ok(image);
        }
        for i in (0..self.matched_entry_enums.len()).rev() {
            let matched = self.matched_entry_enums[i].clone();
            if let Some(image) = self.matched_enum_snapshot(&matched, receiver, &value) {
                return Ok(image);
            }
        }
        Err(unsupported(
            place,
            "a snapshot of an abstract value without evidence for this version",
        ))
    }

    pub(super) fn bind_call_snapshots(&mut self, state: &PointState) {
        self.call_snapshot_values.clear();
        self.call_snapshot_outputs = None;
        if self.snapshot_parameters.is_empty() {
            return;
        }
        let mut fields = Vec::new();
        let mut variants = crate::HashMap::<usize, EnumSnapshots>::default();
        for (snapshot, binder) in state.binders.iter().enumerate() {
            let (destination, mutable_final) = match &binder.origin {
                Origin::CallFinalSnapshot(name) => (name, true),
                Origin::CallSnapshot(name)
                | Origin::CallFieldSnapshot(name, ..)
                | Origin::CallVariantSnapshot(name, ..) => (name, false),
                _ => continue,
            };
            // Pair the witness with the matching raw output in this call.
            // A mutable argument and the return may use the same local.
            let previous = state.binders[..snapshot]
                .iter()
                .enumerate()
                .rev()
                .take_while(|(_, prior)| {
                    prior.path == binder.path
                        && matches!(
                            prior.origin,
                            Origin::CallFinal(_)
                                | Origin::CallResult(_)
                                | Origin::CallGuarantee
                                | Origin::CallFinalSnapshot(_)
                                | Origin::CallSnapshot(_)
                                | Origin::CallFieldSnapshot(..)
                                | Origin::CallVariantSnapshot(..)
                        )
                })
                .find(|(_, prior)| match &prior.origin {
                    Origin::CallFinal(name) => mutable_final && name == destination,
                    Origin::CallResult(name) => !mutable_final && name == destination,
                    _ => false,
                });
            if let Some((result, _)) = previous {
                match &binder.origin {
                    Origin::CallVariantSnapshot(_, ty, variant, path) => {
                        let Some(carrier) = guarded_snapshot_carrier(&binder.domain, snapshot)
                        else {
                            continue;
                        };
                        let Some((receiver, _)) = self
                            .snapshot_parameters
                            .iter()
                            .find(|(_, position)| *position == carrier)
                        else {
                            continue;
                        };
                        variants
                            .entry(result)
                            .or_insert_with(|| EnumSnapshots {
                                ty: ty.clone(),
                                witnesses: Vec::new(),
                            })
                            .witnesses
                            .push(EnumSnapshotWitness {
                                variant: *variant as usize,
                                path: path.clone(),
                                receiver: receiver.clone(),
                                binder: snapshot,
                            });
                    }
                    Origin::CallFieldSnapshot(_, ty, path) => fields.push(CallField {
                        result,
                        snapshot,
                        ty: ty.clone(),
                        fields: path.clone(),
                    }),
                    _ => {
                        self.call_snapshot_values.insert(result, snapshot);
                    }
                }
            }
        }
        if !fields.is_empty() || !variants.is_empty() {
            self.call_snapshot_outputs = Some(std::sync::Arc::new(ObservedCallOutputs {
                fields,
                variants,
                models: state
                    .models
                    .iter()
                    .map(|(name, model)| (name.clone(), model.clone()))
                    .collect(),
                depth: state.binders.len(),
            }));
        }
    }

    fn call_field_snapshot(&mut self, value: &Term) -> Option<Term> {
        let observed = self.call_snapshot_outputs.clone()?;
        if observed.fields.is_empty() {
            return None;
        }
        let depth = self.parameters.len();
        let extra = u32::try_from(depth.checked_sub(observed.depth)?).ok()?;
        let models = observed
            .models
            .iter()
            .map(|(name, model)| (name.clone(), traits::shifted(model, extra, 0)))
            .collect();
        for field in &observed.fields {
            let raw = Term::Bound {
                index: u32::try_from(depth.checked_sub(field.result + 1)?).ok()?,
            };
            let Some(projected) = Self::record_projection(
                &self.traits.model_program,
                &models,
                &field.ty,
                raw,
                &field.fields,
            ) else {
                continue;
            };
            if self.comparison_form(&projected).as_ref() == Some(value) {
                return Some(Term::Bound {
                    index: u32::try_from(depth.checked_sub(field.snapshot + 1)?).ok()?,
                });
            }
        }
        None
    }

    pub(super) fn bind_matched_enums(&mut self, state: &PointState) {
        self.matched_entry_enums.clear();
        if self.entry_enum_snapshots.is_empty()
            && self
                .call_snapshot_outputs
                .as_ref()
                .is_none_or(|output| output.variants.is_empty())
        {
            return;
        }
        for (guard, binder) in state.binders.iter().enumerate() {
            let Origin::EnumGuard(tag) = &binder.origin else {
                continue;
            };
            let (head, args) = search::spine(&binder.domain);
            let [_, Term::Bound { index }, _] = args.as_slice() else {
                continue;
            };
            let Some(entry) = guard.checked_sub(*index as usize + 1) else {
                continue;
            };
            if *head != cu("Eq", vec![1]) || self.enum_witnesses(entry).is_none() {
                continue;
            }
            // The payloads are the actual binders introduced at this split.
            // An equality proved by source code supplies no capture origin.
            let count = state.binders[..guard].iter().rev().take_while(|field| {
                field.path == binder.path && matches!(&field.origin, Origin::EnumPayload { variant, .. } if variant == tag)
            }).count();
            if count > 0 {
                self.matched_entry_enums.push(MatchedEnumSnapshot {
                    entry,
                    first_payload: guard - count,
                    guard,
                    tag: tag.clone(),
                });
            }
        }
    }

    fn enum_witnesses(
        &self,
        subject: usize,
    ) -> Option<(&EnumSnapshots, usize, &runtime_model::Models)> {
        if let (Some(entry), Some((depth, models))) = (
            self.entry_enum_snapshots.get(&subject),
            self.entry_enum_models.as_ref(),
        ) {
            return Some((entry, *depth, models));
        }
        let output = self.call_snapshot_outputs.as_ref()?;
        Some((output.variants.get(&subject)?, output.depth, &output.models))
    }

    fn matched_enum_snapshot(
        &mut self,
        matched: &MatchedEnumSnapshot,
        receiver: &Receiver,
        value: &Term,
    ) -> Option<Term> {
        let depth = self.parameters.len();
        if matched.guard >= depth {
            return None;
        }
        let bound = |position: usize| Term::Bound {
            index: (depth - 1 - position) as u32,
        };
        let (entry, model_depth, raw_models) = self.enum_witnesses(matched.entry)?;
        let model_shift = depth.checked_sub(model_depth)? as u32;
        let models = raw_models
            .iter()
            .map(|(name, ty)| (name.clone(), traits::shifted(ty, model_shift, 0)))
            .collect();
        let program = &self.traits.model_program;
        let (shape, variants) = runtime_model::enum_model(program, &models, &entry.ty).ok()?;
        let variant = shape
            .variants
            .iter()
            .position(|(tag, _)| tag == &matched.tag)?;
        let fields = &shape.variants[variant].1;
        let arguments = (matched.first_payload..matched.guard)
            .map(bound)
            .collect::<Vec<_>>();
        if arguments.len() != fields.len() {
            return None;
        }
        let candidates = entry
            .witnesses
            .iter()
            .filter(|witness| witness.variant == variant && &witness.receiver == receiver)
            .cloned()
            .collect::<Vec<_>>();
        let selected = candidates.iter().find(|witness| {
            let Some((&field, path)) = witness.path.split_first() else {
                return false;
            };
            let field = field as usize;
            let Some(projection) = Self::record_projection(
                &self.traits.model_program,
                &models,
                &fields[field],
                arguments[field].clone(),
                path,
            ) else {
                return false;
            };
            projection == *value || self.comparison_form(&projection).as_ref() == Some(value)
        })?;
        let root = bound(matched.entry);
        let observed =
            runtime_model::enum_elimination::Observed::new(&variants, &shape.origin, root.clone())
                .ok()?;
        let guard = observed.guard_for(variant, &arguments).ok()?;
        let equation = traits::shifted(
            &self.parameters.get(matched.guard)?.1,
            (depth - matched.guard) as u32,
            0,
        );
        let (_, parts) = search::spine(&equation);
        let [model, left, right] = parts.as_slice() else {
            return None;
        };
        if **left != root {
            return None;
        }
        // A runtime match describes the canonical constructor. The witness
        // keeps the nominal marker of the original value in its equation.
        // After substitution of the canonical constructor its marker reduces,
        // so reflexivity gives the base case of this transport.
        let rewrite = opening::Rewrite {
            left: (*left).clone(),
            right: (*right).clone(),
            ty: (*model).clone(),
            equation: bound(matched.guard),
            level: 1,
            parameters: depth,
        };
        let refl = apps(cu("Eq.refl", vec![1]), [(*model).clone(), (*right).clone()]);
        let observed_guard = rewrite.fold(&guard, refl, 0);
        Some(apps(
            bound(selected.binder),
            arguments.into_iter().chain([observed_guard]),
        ))
    }

    pub(super) fn bind_entry_snapshots(
        &mut self,
        body: Node<'_>,
        function: &proverb_core::FnDecl,
        post: &mut proverb_core::TypedPostcondition,
        generic: &[proverb_core::TypeParameter],
        entry_model_start: usize,
    ) -> Result<()> {
        if generic.is_empty() {
            return Ok(());
        }
        let mut requested = std::collections::BTreeSet::new();
        any_descendant(body, &mut |node| {
            let snapshot = node.kind() == K::SnapExpr;
            let place = if snapshot {
                one(node)
            } else if capture_form(self.resolved, self.file, node) == Some("model") {
                model_argument(node)
            } else {
                return false;
            };
            if let Ok(place) = place
                && let Ok(SnapshotSource::Runtime(receiver)) = self.snapshot_source(place)
                && (snapshot
                    || self.uses_declared_model(&receiver)
                    || self.structural_components_use_declared_models(&receiver))
            {
                requested_snapshot_parameters(&receiver, &mut requested);
            }
            false
        });
        if requested.is_empty() {
            return Ok(());
        }
        // The model telescope starts with one type per generic parameter.
        // Include every represented field of a requested type. A later
        // read may see any of their entry values through a different place.
        let receivers = generic
            .iter()
            .zip(&self.runtime_models)
            .map(|(parameter, (receiver, _))| (parameter.name.as_str(), receiver.clone()))
            .collect::<crate::HashMap<_, _>>();
        let program = &self.traits.model_program;
        let mut groups = Vec::<(Receiver, Vec<EntrySnapshotPlace>)>::new();
        for (index, parameter) in function.params.iter().enumerate() {
            if !has_abstract_payload(&parameter.ty) {
                continue;
            }
            let record_places = runtime_model::record_parameter_fields(program, &parameter.ty)
                .into_iter()
                .map(|(path, name)| (None, path, name));
            let enum_places = runtime_model::enum_parameter_fields(program, &parameter.ty)
                .into_iter()
                .map(|(variant, path, name)| (Some(variant), path, name));
            for (variant, path, name) in record_places.chain(enum_places) {
                let Some(receiver @ Receiver::Local(declaration)) = receivers.get(name.as_str())
                else {
                    continue;
                };
                if !requested.contains(declaration) {
                    continue;
                }
                let entry = if let Some(variant) = variant {
                    EntrySnapshotPlace::VariantField(index as u32, variant, path)
                } else if path.is_empty() {
                    EntrySnapshotPlace::Parameter(index as u32)
                } else {
                    EntrySnapshotPlace::Field(index as u32, path)
                };
                if let Some((_, members)) = groups.iter_mut().find(|(r, _)| r == receiver) {
                    members.push(entry);
                } else {
                    groups.push((receiver.clone(), vec![entry]));
                }
            }
        }
        post.entry_snapshot_groups = groups.iter().map(|(_, members)| members.clone()).collect();
        select_call_snapshots(function, &receivers, &groups, &requested, program, post);
        let model_depth = entry_model_start + function.params.len();
        let known_types = generic
            .iter()
            .filter_map(|parameter| {
                let receiver = receivers.get(parameter.name.as_str())?;
                let (_, binder) = self
                    .snapshot_parameters
                    .iter()
                    .find(|(r, _)| r == receiver)?;
                Some((
                    parameter.name.clone(),
                    Term::Bound {
                        index: (model_depth - 1 - binder) as u32,
                    },
                ))
            })
            .collect::<runtime_model::Models>();
        let known_receiver =
            |receiver: &Receiver| self.snapshot_parameters.iter().any(|(r, _)| r == receiver);
        post.known_snapshot_groups = groups
            .iter()
            .map(|(receiver, _)| known_receiver(receiver))
            .chain(
                post.call_result_snapshot_types
                    .iter()
                    .map(|ty| matches!(ty, Ty::Param(name) if known_types.contains_key(name))),
            )
            .enumerate()
            .filter_map(|(group, known)| known.then_some(group as u32))
            .collect();
        let models = generic
            .iter()
            .zip(&self.runtime_models)
            .map(|(parameter, (_, binder))| {
                (
                    parameter.name.clone(),
                    Term::Bound {
                        index: (model_depth - 1 - binder) as u32,
                    },
                )
            })
            .collect();
        let domains = proverb_core::typed_postcondition::entry_snapshot_domains(
            Some(program),
            &models,
            &known_types,
            &function.params,
            post,
            self.parameters.len() > model_depth,
        )
        .map_err(|e| Box::new(codes::core_rejected(body.span(), &e)))?;
        let mut domains = domains.into_iter();
        let group_count = groups.len();
        let known_groups = &post.known_snapshot_groups;
        for (index, (receiver, group)) in groups.into_iter().enumerate() {
            if known_groups.binary_search(&(index as u32)).is_err() {
                self.snapshot_parameters
                    .push((receiver.clone(), self.parameters.len()));
                self.parameters
                    .push((u32::MAX, domains.next().expect("snapshot carrier")));
            }
            for place in group {
                let (index, variant, path) = place.position();
                let entry = entry_model_start + index as usize;
                let snapshot = self.parameters.len();
                if let Some(variant) = variant {
                    self.entry_enum_snapshots
                        .entry(entry)
                        .or_insert_with(|| EnumSnapshots {
                            ty: function.params[index as usize].ty.clone(),
                            witnesses: Vec::new(),
                        })
                        .witnesses
                        .push(EnumSnapshotWitness {
                            variant: variant as usize,
                            path: path.to_vec(),
                            receiver: receiver.clone(),
                            binder: snapshot,
                        });
                } else if path.is_empty() {
                    self.entry_snapshot_values
                        .insert(entry, (receiver.clone(), snapshot));
                } else {
                    let model_projection = self
                        .entry_field_projection(
                            &receivers,
                            &function.params[index as usize].ty,
                            entry,
                            path,
                        )
                        .ok_or_else(|| {
                            unsupported(body, "the model projection of an entry snapshot field")
                        })?;
                    self.entry_snapshot_fields.push(EntrySnapshotField {
                        receiver: receiver.clone(),
                        model_projection: traits::shifted(&model_projection, 1, 0),
                        image: Term::Bound { index: 0 },
                        depth: snapshot + 1,
                    });
                }
                self.parameters
                    .push((u32::MAX, domains.next().expect("entry snapshot value")));
            }
        }
        for (index, ty) in post.call_result_snapshot_types.iter().enumerate() {
            if known_groups
                .binary_search(&((group_count + index) as u32))
                .is_ok()
            {
                continue;
            }
            let Ty::Param(name) = ty else {
                unreachable!("the elaborator selects result carriers for abstract parameters")
            };
            self.snapshot_parameters
                .push((receivers[name.as_str()].clone(), self.parameters.len()));
            self.parameters
                .push((u32::MAX, domains.next().expect("result snapshot carrier")));
        }
        if !self.entry_enum_snapshots.is_empty() {
            self.entry_enum_models = Some((model_depth, models));
        }
        Ok(())
    }

    fn entry_field_projection(
        &mut self,
        receivers: &crate::HashMap<&str, Receiver>,
        ty: &Ty,
        entry: usize,
        path: &[u32],
    ) -> Option<Term> {
        let program = &self.traits.model_program;
        let mut models = runtime_model::Models::new();
        for (&name, receiver) in receivers {
            models.insert(name.to_owned(), self.model(receiver)?);
        }
        let value = Term::Bound {
            index: (self.parameters.len() - 1 - entry) as u32,
        };
        let value = Self::record_projection(program, &models, ty, value, path)?;
        self.comparison_form(&value)
    }

    fn record_projection(
        program: &proverb_core::Program,
        models: &runtime_model::Models,
        ty: &Ty,
        mut value: Term,
        path: &[u32],
    ) -> Option<Term> {
        if path.is_empty() {
            return Some(value);
        }
        let mut parent = ty.clone();
        for index in path.iter().map(|index| *index as usize) {
            let (shape, types) = runtime_model::struct_model(program, models, &parent).ok()?;
            let (tail, _) = runtime_model::marker(&shape.origin).ok()?;
            value = runtime_model::project(&types, &tail, value, index).ok()?;
            parent = shape.fields.get(index)?.1.clone();
        }
        Some(value)
    }

    fn snapshot_value(
        &mut self,
        place: Node<'_>,
        ty: &Ty,
        value: Term,
        scope: Option<&SnapshotScope>,
    ) -> Result<Term> {
        let (width, signed) = match ty {
            Ty::Bool | Ty::Unit => return Ok(value),
            Ty::Int(width) => (*width, false),
            Ty::SInt(width) => (*width, true),
            Ty::TargetInt(width @ (32 | 64), signed) => (*width, *signed),
            Ty::Param(name) => {
                let receiver = scope
                    .and_then(|scope| scope.receivers.get(name))
                    .ok_or_else(|| unsupported(place, "this abstract snapshot type"))?;
                return self.abstract_snapshot(place, receiver, value);
            }
            Ty::Named(_) | Ty::Apply(_, _, _) => {
                let scope = scope.filter(|_| has_abstract_payload(ty));
                let program = &self.traits.model_program;
                let snapshot = match scope {
                    Some(scope) => runtime_model::enum_snapshot_in(program, &scope.snapshots, ty),
                    None => runtime_model::enum_snapshot(program, ty),
                };
                if let Ok((shape, variants)) = snapshot {
                    return self.enum_snapshot(place, ty, (&shape, &variants), value, scope);
                }
                return self.record_snapshot(place, ty, value, scope);
            }
            _ => return Err(unsupported(place, "a snapshot of this place type")),
        };
        let (domain, family) = runtime_model::integer_snapshot(width, signed)
            .map_err(|_| unsupported(place, "a snapshot of this integer type"))?;
        let bound = app(family.clone(), value.clone());
        let proof = self
            .snapshot_range_fact(&bound)
            .or_else(|| self.proof(&bound))
            .ok_or_else(|| {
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

    fn snapshot_range_fact(&mut self, bound: &Term) -> Option<Term> {
        let wanted = runtime::substitute_binders(bound);
        // Physical range binders already contain exact proofs for each
        // field. Project those before invoking general proof search.
        self.visible_proof_parameters()
            .into_iter()
            .find_map(|proof| {
                if !matches!(proof, Term::Bound { .. }) {
                    return None;
                }
                let ty = self.fact_type(&proof)?;
                exact_conjunct(&ty, &wanted, proof)
            })
    }

    fn enum_snapshot(
        &mut self,
        place: Node<'_>,
        ty: &Ty,
        (shape, variants): (&runtime_model::EnumShape, &[Vec<Term>]),
        value: Term,
        scope: Option<&SnapshotScope>,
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
        let entry_witnesses = match &representation {
            Term::Bound { index } if scope.is_some() => self
                .parameters
                .len()
                .checked_sub(*index as usize + 1)
                .and_then(|entry| self.enum_witnesses(entry))
                .map(|(entry, _, _)| entry.witnesses.clone()),
            _ => None,
        };
        let captured = if let Some((variant, fields)) =
            known_enum_payload(&representation, &shape.variants)
        {
            let values = shape.variants[variant]
                .1
                .iter()
                .zip(fields)
                .map(|(ty, field)| self.snapshot_value(place, ty, field.clone(), scope))
                .collect::<Result<Vec<_>>>()?;
            pack(variant, &values, 0)?
        } else if scope.is_some() && entry_witnesses.is_none() {
            return Err(unsupported(
                place,
                "an abstract enum snapshot without a known constructor",
            ));
        } else if scope.is_none()
            && let Some(guarded) = self.guarded_enum_snapshot(place, ty, &snapshot, &value, &pack)
        {
            guarded?
        } else {
            let empty = Default::default();
            let models = scope.map_or(&empty, |scope| &scope.models);
            let (model, types) = runtime_model::enum_model(&self.traits.model_program, models, ty)
                .map_err(|_| diagnostic())?;
            let subject = runtime_model::enum_elimination::Observed::new(
                &types,
                &model.origin,
                representation.clone(),
            )
            .map_err(|_| diagnostic())?;
            let parameters = self.parameters.len();
            let locals = self.local_values.len();
            let entry_fields = self.entry_snapshot_fields.len();
            let mut premises = self.visible_proof_parameters();
            premises.extend(
                self.local_values.iter().map(|(_, value, depth)| {
                    traits::shifted(value, (parameters - depth) as u32, 0)
                }),
            );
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
                    let branch_scope = scope.map(|scope| scope.shifted(depth));
                    let arguments = arguments
                        .iter()
                        .map(|term| traits::shifted(term, 1, 0))
                        .collect::<Vec<_>>();
                    if let (Some(witnesses), Some(scope)) = (&entry_witnesses, &branch_scope) {
                        for witness in witnesses
                            .iter()
                            .filter(|witness| witness.variant == variant)
                        {
                            let (field, path) =
                                witness.path.split_first().ok_or_else(diagnostic)?;
                            let field = *field as usize;
                            let projection = Self::record_projection(
                                &self.traits.model_program,
                                &scope.models,
                                &shape.variants[variant].1[field],
                                arguments[field].clone(),
                                path,
                            )
                            .ok_or_else(diagnostic)?;
                            let model_projection =
                                self.comparison_form(&projection).ok_or_else(diagnostic)?;
                            let function = Term::Bound {
                                index: (self.parameters.len() - 1 - witness.binder) as u32,
                            };
                            let image = apps(
                                function,
                                arguments.iter().cloned().chain([Term::Bound { index: 0 }]),
                            );
                            self.entry_snapshot_fields.push(EntrySnapshotField {
                                receiver: witness.receiver.clone(),
                                model_projection,
                                image,
                                depth: self.parameters.len(),
                            });
                        }
                    }
                    if fields != &variants[variant] {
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
                    }
                    let values = shape.variants[variant]
                        .1
                        .iter()
                        .zip(arguments)
                        .map(|(ty, field)| {
                            self.snapshot_value(place, ty, field, branch_scope.as_ref())
                        })
                        .collect::<Result<Vec<_>>>()?;
                    let captured = pack(variant, &values, depth)?;
                    handlers.push(self.close_from(parameters, captured, true));
                    self.parameters.truncate(parameters);
                    self.local_values.truncate(locals);
                    self.entry_snapshot_fields.truncate(entry_fields);
                }
                Ok(handlers)
            })();
            self.parameters.truncate(parameters);
            self.local_values.truncate(locals);
            self.entry_snapshot_fields.truncate(entry_fields);
            subject
                .finish(1, &snapshot, &handlers?)
                .map_err(|_| diagnostic())?
        };
        self.check(captured.clone(), snapshot)
            .then_some(captured)
            .ok_or_else(diagnostic)
    }

    fn guarded_enum_snapshot(
        &mut self,
        place: Node<'_>,
        ty: &Ty,
        snapshot: &Term,
        value: &Term,
        pack: &impl Fn(usize, &[Term], u32) -> Result<Term>,
    ) -> Option<Result<Term>> {
        self.guarded_enum_transform(
            ty,
            snapshot,
            value,
            || unsupported(place, "a snapshot capture of this enum type"),
            |cx, model, variant, depth| {
                let values = model.variants[variant]
                    .1
                    .iter()
                    .enumerate()
                    .map(|(i, ty)| {
                        cx.snapshot_value(
                            place,
                            ty,
                            Term::Bound {
                                index: depth - i as u32,
                            },
                            None,
                        )
                    })
                    .collect::<Result<Vec<_>>>()?;
                pack(variant, &values, depth + 1)
            },
        )
    }

    /// Each handler receives the checked ranges of its actual constructor's fields.
    fn guarded_enum_transform(
        &mut self,
        ty: &Ty,
        result: &Term,
        value: &Term,
        diagnostic: impl Fn() -> Box<Diagnostic>,
        mut branch: impl FnMut(&mut Self, &runtime_model::EnumShape, usize, u32) -> Result<Term>,
    ) -> Option<Result<Term>> {
        let program = &self.traits.model_program;
        let models = Default::default();
        let positions = runtime_model::enum_integer_fields(program, ty)?;
        let (model, variants) = runtime_model::enum_model(program, &models, ty).ok()?;
        let ranges =
            runtime_model::enum_range_handlers(program, &models, &model, &variants, &positions)
                .ok()?;
        let payload_type = runtime_model::enum_payload_type(&variants).ok()?;
        let (marker, _) = runtime_model::marker(&model.origin).ok()?;
        let payload = runtime_model::project(
            std::slice::from_ref(&payload_type),
            &marker,
            value.clone(),
            0,
        )
        .ok()?;
        let premise =
            runtime_model::enum_payload_range(&variants, &ranges, payload.clone()).ok()?;
        let evidence = self.snapshot_range_fact(&premise)?;
        let lifted_variants = variants
            .iter()
            .map(|fields| fields.iter().map(|t| traits::shifted(t, 1, 0)).collect())
            .collect::<Vec<_>>();
        let lifted_ranges = ranges
            .iter()
            .map(|t| traits::shifted(t, 1, 0))
            .collect::<Vec<_>>();
        let motive = lam(
            payload_type,
            pi(
                runtime_model::enum_payload_range(
                    &lifted_variants,
                    &lifted_ranges,
                    Term::Bound { index: 0 },
                )
                .ok()?,
                traits::shifted(result, 2, 0),
            ),
        );
        let count = self.parameters.len();
        let handlers = (|| -> Result<Vec<Term>> {
            let mut handlers = Vec::with_capacity(variants.len());
            for (variant, (fields, range)) in variants.iter().zip(ranges).enumerate() {
                for (index, domain) in fields.iter().enumerate() {
                    self.parameters
                        .push((u32::MAX, traits::shifted(domain, index as u32, 0)));
                }
                let depth = fields.len() as u32;
                let fields = (0..depth).rev().map(|index| Term::Bound { index });
                let guard = apps(traits::shifted(&range, depth, 0), fields);
                self.parameters
                    .push((u32::MAX, runtime::substitute_binders(&guard)));
                let converted = branch(self, &model, variant, depth)?;
                handlers.push(self.close_from(count, converted, true));
                self.parameters.truncate(count);
            }
            Ok(handlers)
        })();
        self.parameters.truncate(count);
        Some(handlers.and_then(|handlers| {
            runtime_model::enum_elimination::eliminate(1, &variants, &motive, &handlers, payload)
                .map(|convert| app(convert, evidence))
                .map_err(|_| diagnostic())
        }))
    }

    fn record_snapshot(
        &mut self,
        place: Node<'_>,
        ty: &Ty,
        value: Term,
        scope: Option<&SnapshotScope>,
    ) -> Result<Term> {
        let program = &self.traits.model_program;
        let diagnostic = || unsupported(place, "a snapshot capture of this aggregate type");
        let snapshot = match scope {
            Some(scope) => runtime_model::struct_snapshot_in(program, &scope.snapshots, ty),
            None => runtime_model::struct_snapshot(program, ty),
        };
        let (snapshot, types) = snapshot.map_err(|_| diagnostic())?;
        let empty = Default::default();
        let models = scope.map_or(&empty, |scope| &scope.models);
        let (model, fields) =
            runtime_model::struct_model(program, models, ty).map_err(|_| diagnostic())?;
        let (model_tail, _) = runtime_model::marker(&model.origin).map_err(|_| diagnostic())?;
        let mut values = Vec::with_capacity(fields.len());
        for (index, (_, field_ty)) in snapshot.fields.iter().enumerate() {
            let field = runtime_model::project(&fields, &model_tail, value.clone(), index)
                .map_err(|_| diagnostic())?;
            values.push(self.snapshot_value(place, field_ty, field, scope)?);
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
            Some(Def::SelfType | Def::Item(_) | Def::Local(_)) => {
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

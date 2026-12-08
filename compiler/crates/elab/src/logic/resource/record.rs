//! Elaboration of the erased fields of a local token record.
use super::*;
use crate::lower::token_records::field_pattern_name;
use proverb_core::generics::substitute::Substitution;
use proverb_core::typed_postcondition::join::substitute;
use proverb_core::{PermissionRecordLayout, TokenRecordStep};
use proverb_resolve::ItemId;
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

#[derive(Clone)]
enum Field {
    Value(Term),
    Token(TokenType),
}

pub(super) struct LocalRecord {
    fields: Vec<(String, Field)>,
    indices: Vec<Term>,
    depth: usize,
    pub mode: Mode,
    linear_logical: bool,
    permission: Option<Ty>,
}

#[derive(Clone, Default)]
pub(super) struct Records {
    locals: BTreeMap<u32, Rc<LocalRecord>>,
    aliases: BTreeMap<u32, u32>,
    anonymous: u32,
}

impl Records {
    pub fn insert(&mut self, binding: u32, record: Rc<LocalRecord>) {
        self.locals.insert(binding, record);
    }

    pub fn bind_output(
        &mut self,
        cx: &mut Context<'_>,
        at: Node<'_>,
        binding: Option<u32>,
        layout: &LocalRecord,
        result: proverb_core::RecordCallResult,
    ) -> Result<u32> {
        let binding = if let Some(binding) = binding {
            binding
        } else {
            // Syntax nodes are allocated from the start of the arena.
            // Unnamed contract outputs need a separate, internal binding.
            self.anonymous += 1;
            let binding = u32::MAX - self.anonymous;
            let tree = &cx.resolved.world.file(cx.file).parsed.tree;
            if binding < tree.root().end_index() {
                return Err(unsupported(at, "more implicit permission bindings"));
            }
            binding
        };
        let (_, mut local) = layout.result(cx, binding, result.fields, 0, &[], &[]);
        local.permission = Some(result.permission);
        self.insert(binding, Rc::new(local));
        Ok(binding)
    }

    pub fn alias(&mut self, source: u32, destination: u32, at: Node<'_>) -> Result<()> {
        let (root, record) = self
            .read(source)
            .ok_or_else(|| unsupported(at, "this token record alias"))?;
        if record.mode == Mode::Mut {
            return Err(unsupported(
                at,
                "a named alias of an exclusively borrowed permission record",
            ));
        }
        self.aliases.insert(destination, root);
        Ok(())
    }

    pub fn read(&self, binding: u32) -> Option<(u32, &Rc<LocalRecord>)> {
        let root = self.aliases.get(&binding).copied().unwrap_or(binding);
        self.locals.get(&root).map(|record| (root, record))
    }

    pub fn select(
        &self,
        cx: &Context<'_>,
        bound: &Bindings,
        expected: &Ty,
        mode: Mode,
        loans: &Loans,
        reserved: &BTreeMap<u32, Mode>,
    ) -> Option<u32> {
        let live = bound.live.as_ref()?;
        let borrowed: BTreeSet<&str> = live
            .values()
            .filter(|binding| mode != Mode::Shr || binding.mode == Mode::Mut)
            .filter_map(|binding| binding.record_owner.as_deref())
            .collect();
        // Nominal layouts name the original ledger binders for their keys.
        // A source alias of a logical key retains that binder.
        self.locals
            .iter()
            .filter(|&(root, record)| {
                record.permission.as_ref() == Some(expected)
                    && record.allows(cx, *root, mode)
                    && reserved
                        .get(root)
                        .is_none_or(|held| mode == Mode::Shr && *held == Mode::Shr)
                    && !loans.bindings.keys().any(|(binding, _, exclusive)| {
                        binding == root && (mode == Mode::Val || *exclusive)
                    })
            })
            .filter_map(|(&root, _)| {
                let owner = name(root);
                if borrowed.contains(owner.as_str()) {
                    return None;
                }
                let binding = live.get(&owner)?;
                Some(((binding.unnamed, binding.order), root))
            })
            .max_by_key(|(rank, _)| *rank)
            .map(|(_, root)| root)
    }

    pub fn owned(&self, binding: u32, at: Node<'_>) -> Result<&Rc<LocalRecord>> {
        if self.aliases.contains_key(&binding) {
            return Err(shared_record_move(at));
        }
        let record = self
            .locals
            .get(&binding)
            .ok_or_else(|| unsupported(at, "this token record binding"))?;
        record.require_owned(at)?;
        Ok(record)
    }

    pub fn append_outputs(
        &self,
        cx: &Context<'_>,
        at: Node<'_>,
        header: &Header,
        bound: &Bindings,
        values: &[Term],
        names: &mut Vec<String>,
    ) -> Result<()> {
        let contract = header
            .declaration
            .definition
            .token_contract
            .as_ref()
            .unwrap();
        if contract.record_gives.is_empty() {
            return Ok(());
        }
        let mut reserved = BTreeMap::new();
        let loans = Loans::default();
        let substitution = if contract.record_result_indices.is_empty() {
            None
        } else {
            let indices = contract
                .record_result_indices
                .iter()
                .map(|(name, position)| {
                    let value = values.get(*position).ok_or_else(|| cx.mismatch(at))?;
                    Ok((
                        name.clone(),
                        resource_index_argument(Some(header), cx, at, value)?,
                    ))
                })
                .collect::<Result<_>>()?;
            Some(Substitution {
                indices,
                ..Substitution::default()
            })
        };
        for expected in &contract.record_gives {
            let substituted = substitution.as_ref().map(|subst| subst.ty(expected));
            let expected = substituted.as_ref().unwrap_or(expected);
            let root = self
                .select(cx, bound, expected, Mode::Val, &loans, &reserved)
                .ok_or_else(|| {
                    Box::new(Diagnostic::new(
                        codes::PERMISSION_NOT_IN_SCOPE,
                        "this return needs a live owned permission record",
                        at.span(),
                        "no available record matches the declared permission",
                    ))
                })?;
            reserved.insert(root, Mode::Val);
            names.push(name(root));
        }
        Ok(())
    }
}

pub(in crate::logic) struct Schema {
    fields: Vec<(String, Field)>,
    domains: Vec<Term>,
    index_domains: Vec<(Term, bool)>,
    indices: Vec<Term>,
    outer_depth: usize,
    models: Vec<usize>,
    witnesses: Vec<(usize, ItemId)>,
    snapshot_models: Vec<Term>,
    snapshot_indices: Vec<(Term, Term)>,
    linear_logical: bool,
}

#[derive(Default)]
pub(super) struct Schemas {
    loaded: RefCell<HashMap<ItemId, Rc<Schema>>>,
    nominal: Option<RefCell<BTreeSet<u32>>>,
    pub shared_ports: bool,
}

#[derive(Default)]
pub(super) struct Transfer {
    pub steps: Vec<Stmt>,
    pub logical: Vec<Term>,
    pub tokens: Vec<String>,
}

pub(super) struct Parameter {
    pub position: usize,
    pub binding: u32,
    pub layout: Rc<LocalRecord>,
}

pub(super) enum SignaturePort<'a> {
    Fields,
    PreferPacked,
    Contract(&'a [String]),
}

/// Temporary ledger names for the fields borrowed by a single source action.
/// Repeated shared arguments reuse the same token instead of duplicating it.
#[derive(Default)]
pub(super) struct Loans {
    steps: Vec<Stmt>,
    bindings: BTreeMap<(u32, String, bool), String>,
}

impl Loans {
    fn token(
        &mut self,
        binding: u32,
        field: &str,
        record: &LocalRecord,
        mode: Mode,
        site: u32,
    ) -> String {
        if record.mode != Mode::Val && record.permission.is_none() {
            return token_name(binding, field);
        }
        let exclusive = mode == Mode::Mut;
        self.bindings
            .entry((binding, field.to_owned(), exclusive))
            .or_insert_with(|| {
                let loan = if exclusive { "exclusive loan" } else { "loan" };
                let token = format!("$token record {loan} {site} {binding} {field}");
                let step = record.borrow_field(binding, field, &token, mode);
                self.steps.push(operation(step));
                token
            })
            .clone()
    }

    pub fn append(self, steps: &mut Vec<Stmt>, action: Stmt) {
        steps.extend(self.steps);
        steps.push(action);
        steps.extend(
            self.bindings
                .into_values()
                .map(|loan| operation(TokenRecordStep::Release(loan))),
        );
    }

    pub fn is_empty(&self) -> bool {
        self.steps.is_empty()
    }

    pub fn arguments(
        &mut self,
        cx: &Context<'_>,
        expression: Node<'_>,
        records: &Records,
        tokens: &mut Bindings,
    ) -> Result<()> {
        if records.locals.is_empty() {
            return Ok(());
        }
        let call = if expression.kind() == K::WithPerms {
            expression.child(K::CallExpr)
        } else {
            Some(expression)
        };
        for arg in call
            .and_then(|call| call.child(K::Args))
            .into_iter()
            .chain(
                expression
                    .child(K::Args)
                    .filter(|_| expression.kind() == K::WithPerms),
            )
            .flat_map(children)
            .chain(
                expression
                    .child(K::NamedPerms)
                    .into_iter()
                    .flat_map(children)
                    .filter_map(|entry| entry.children().find(|part| !part.is_token())),
            )
        {
            if arg.kind() != K::RefExpr {
                continue;
            }
            let Some(field) = arg.children().find(|n| n.kind() == K::FieldExpr) else {
                continue;
            };
            let Some((binding, record, label, ty)) = projected_field(cx, field, records) else {
                continue;
            };
            let mode = if arg.child(K::Mut).is_some() {
                Mode::Mut
            } else {
                Mode::Shr
            };
            if mode == Mode::Mut
                && !field
                    .child(K::PathExpr)
                    .and_then(|base| local_binding(cx, base).ok())
                    .is_some_and(|source| mutable_token_place(cx, source))
            {
                return Err(immutable_token_place(field));
            }
            let name = self.token(binding, label, record, mode, expression.index());
            tokens.field_arguments.insert(
                field.index(),
                BoundToken {
                    name,
                    ty: Some(ty.clone()),
                    depth: record.depth,
                },
            );
        }
        Ok(())
    }
}

fn projected_field<'r>(
    cx: &Context<'_>,
    field: Node<'_>,
    records: &'r Records,
) -> Option<(u32, &'r LocalRecord, &'r str, &'r TokenType)> {
    if field.kind() != K::FieldExpr {
        return None;
    }
    let base = field.children().find(|n| n.kind() == K::PathExpr)?;
    let binding = local_binding(cx, base).ok()?;
    let (binding, record) = records.read(binding)?;
    let label = field
        .children()
        .skip_while(|n| n.kind() != K::Dot)
        .find(|n| n.kind() == K::Ident)?
        .text(cx.text);
    let (label, Field::Token(ty)) = record.fields.iter().find(|(name, _)| name == label)? else {
        return None;
    };
    Some((binding, record, label, ty))
}

pub(super) fn field_alias(
    cx: &Context<'_>,
    records: &Records,
    tokens: &Bindings,
    source: Node<'_>,
    destination: u32,
) -> Result<(BoundToken, Option<Stmt>)> {
    if let Some((root, record, label, ty)) = projected_field(cx, source, records) {
        if record.mode == Mode::Mut {
            return Err(unsupported(
                source,
                "a named field alias of an exclusively borrowed permission record",
            ));
        }
        let (token, start) = if record.mode == Mode::Shr && record.permission.is_none() {
            (token_name(root, label), None)
        } else {
            let token = format!("$token field alias {destination}");
            let start = operation(record.borrow_field(root, label, &token, Mode::Shr));
            (token, Some(start))
        };
        return Ok((
            BoundToken {
                name: token,
                ty: Some(ty.clone()),
                depth: record.depth,
            },
            start,
        ));
    }
    let binding = local_binding(cx, source)?;
    let token = tokens
        .get(&binding)
        .ok_or_else(|| unsupported(source, "this borrowed token binding"))?;
    Ok((token.clone(), None))
}

pub(super) fn release_field_alias(token: String) -> Stmt {
    operation(TokenRecordStep::Release(token))
}

pub(super) fn name(binding: u32) -> String {
    format!("$token record {binding}")
}

fn operation(step: TokenRecordStep) -> Stmt {
    Stmt::TokenStep(Box::new(TokenStep::Record(step)))
}

pub(super) fn relocate(source: u32, destination: u32) -> Stmt {
    operation(TokenRecordStep::Move(name(source), name(destination)))
}

pub(crate) fn end(binding: u32) -> Stmt {
    operation(TokenRecordStep::End(name(binding)))
}

pub(crate) fn item(checked: &Checked, names: &Names, ty: proverb_types::Ty) -> Option<ItemId> {
    match checked.sigs.interner.global_kind(ty) {
        Kind::Adt(item, _) if names.token_records.contains(&item) => Some(item),
        _ => None,
    }
}

fn fields<'a>(
    cx: &Context<'a>,
    at: Node<'_>,
    item: ItemId,
) -> Result<Vec<(Node<'a>, Node<'a>, bool)>> {
    let declaration = cx.resolved.world.item(item);
    let declarations = cx
        .resolved
        .world
        .file(declaration.file)
        .parsed
        .tree
        .node(declaration.node)
        .child(K::FieldList)
        .ok_or_else(|| unsupported(at, "this token record layout"))?;
    let signature = &cx.checked.sigs.adts[&item];
    let mut result = Vec::new();
    for field in declarations
        .children()
        .filter(|field| field.kind() == K::Field)
    {
        let label = field
            .child(K::Ident)
            .ok_or_else(|| unsupported(field, "this token record field"))?;
        let slot = signature
            .fields
            .iter()
            .find(|slot| slot.name == label.text(cx.text))
            .ok_or_else(|| unsupported(field, "this token record field"))?;
        if slot.logical {
            let annotation = field
                .child(K::PathType)
                .or_else(|| field.child(K::ProofType))
                .ok_or_else(|| unsupported(field, "this logical field type"))?;
            result.push((label, annotation, token(cx.checked, slot.ty)));
        }
    }
    Ok(result)
}

/// Check the erased fields over the declaration's resource bounds and logical siblings.
fn schema(cx: &mut Context<'_>, at: Node<'_>, item: ItemId) -> Result<Schema> {
    let fields = fields(cx, at, item)?;
    let record = &cx.checked.sigs.adts[&item];
    let mut witnesses = Vec::new();
    for bound in &record.bounds {
        let Kind::Param(index) = cx.checked.sigs.interner.global_kind(bound.receiver) else {
            return Err(unsupported(
                at,
                "a resource bound on a composite record type parameter",
            ));
        };
        if !bound.arguments.is_empty()
            || !cx
                .resolved
                .world
                .is_std_item(bound.interface, "perm", "Resource")
        {
            return Err(unsupported(at, "this token record bound"));
        }
        let bound = (index as usize, bound.interface);
        if !witnesses.contains(&bound) {
            witnesses.push(bound);
        }
    }
    let mut models = witnesses.iter().map(|(i, _)| *i).collect::<Vec<_>>();
    models.sort_unstable();
    models.dedup();
    for &index in &models {
        cx.bind_model(Receiver::Local(record.generics[index].decl));
    }
    for &(index, interface) in &witnesses {
        cx.bind_witness(Receiver::Local(record.generics[index].decl), interface, at)?;
    }
    let witnesses_end = cx.parameters.len();
    for parameter in at.child(K::Params).into_iter().flat_map(children) {
        let binding = parameter
            .child(K::Ident)
            .ok_or_else(|| unsupported(parameter, "this token record index"))?;
        let annotation = one(parameter)?;
        let ty = cx.ty(annotation)?;
        cx.remember_model(binding.index(), Some(annotation), None);
        cx.parameters.push((binding.index(), ty));
    }
    let prefix = cx.parameters.len();
    for &(label, annotation, is_token) in &fields {
        if !is_token {
            let domain = cx.ty(annotation)?;
            cx.parameters.push((u32::MAX, domain));
            cx.remember_model(label.index(), Some(annotation), None);
            cx.local_values
                .push((label.index(), Term::Bound { index: 0 }, cx.parameters.len()));
        }
    }
    let depth = cx.parameters.len();
    let mut layout = Vec::with_capacity(fields.len());
    let mut value_index = 0;
    for (label, annotation, is_token) in fields {
        let field = if is_token {
            Field::Token(token_type(cx, annotation)?)
        } else {
            value_index += 1;
            Field::Value(Term::Bound {
                index: (depth - prefix - value_index) as u32,
            })
        };
        layout.push((label.text(cx.text).to_owned(), field));
    }
    // A direct location is already checked by the token ports. A distinct
    // index still needs equality evidence even if all token types match.
    let index_domains = cx.parameters[witnesses_end..prefix]
        .iter()
        .enumerate()
        .map(|(position, (_, domain))| {
            let index = (depth - 1 - witnesses_end - position) as u32;
            let location = layout.iter().any(|(_, field)| {
                matches!(field, Field::Token(ty) if ty.location == (Term::Bound { index }))
            });
            (domain.clone(), !location)
        })
        .collect();
    Ok(Schema {
        fields: layout,
        domains: cx.parameters.drain(prefix..).map(|(_, ty)| ty).collect(),
        index_domains,
        indices: vec![],
        outer_depth: 0,
        models,
        witnesses,
        snapshot_models: vec![],
        snapshot_indices: vec![],
        linear_logical: record.logical && record.not_discard,
    })
}

impl Schema {
    pub(super) fn stable_indices(&self, depth: usize) -> impl Iterator<Item = Term> + '_ {
        let shift = (depth - self.outer_depth) as u32;
        self.snapshot_indices
            .iter()
            .map(move |(_, index)| traits::shifted(index, shift, 0))
    }

    pub(in crate::logic) fn snapshot(
        &self,
        cx: &mut Context<'_>,
        at: Node<'_>,
        item: ItemId,
        record_depth: usize,
    ) -> Result<Term> {
        let declaration = &cx.checked.sigs.adts[&item];
        if !declaration.logical
            || declaration.fields.iter().any(|field| !field.logical)
            || declaration.generics.len() != self.snapshot_models.len()
        {
            return Err(unsupported(
                at,
                "a snapshot without a complete logical record type",
            ));
        }
        let mismatch = || unsupported(at, "this permission record snapshot");
        let depth = cx.parameters.len();
        let shift_outer = (depth - self.outer_depth) as u32;
        let mut identity = self
            .snapshot_models
            .iter()
            .map(|model| traits::shifted(model, shift_outer, 0))
            .collect::<Vec<_>>();
        for (domain, value) in &self.snapshot_indices {
            let domain = traits::shifted(domain, shift_outer, 0);
            let value = traits::shifted(value, shift_outer, 0);
            let Term::Sort { level } = cx.infer(domain.clone(), at)? else {
                return Err(mismatch());
            };
            identity.push(apps(cu("Eq", vec![level]), [domain, value.clone(), value]));
        }
        let origin = proverb_core::ModelOrigin {
            name: format!("permission snapshot {}", cx.names.items[&item]),
            arguments: identity,
        };
        let (tag_type, tag) =
            proverb_core::runtime_model::marker(&origin).map_err(|_| mismatch())?;
        let first_value = record_depth - self.domains.len() - self.indices.len() * 2;
        let outer_images = (0..self.outer_depth).map(|position| Term::Bound {
            index: (depth - 1 - position) as u32,
        });
        let mut abstract_images = outer_images.clone().collect::<Vec<_>>();
        let mut value_images = outer_images.collect::<Vec<_>>();
        let mut members = Vec::with_capacity(self.fields.len() + 1);
        let mut values = Vec::with_capacity(self.fields.len() + 1);
        let mut domains = self.domains.iter().enumerate();
        for (label, field) in &self.fields {
            let (ty, level, value) = match field {
                Field::Token(_) => (cu("PUnit", vec![1]), 1, cu("PUnit.unit", vec![1])),
                Field::Value(_) => {
                    let (offset, domain) = domains.next().expect("one domain per logical field");
                    let ty = substitute(&abstract_images, domain).map_err(|_| mismatch())?;
                    let actual_ty = substitute(&value_images, domain).map_err(|_| mismatch())?;
                    let Term::Sort { level } = cx.infer(actual_ty, at)? else {
                        return Err(mismatch());
                    };
                    let value = Term::Bound {
                        index: (depth - 1 - first_value - offset) as u32,
                    };
                    value_images.push(value.clone());
                    (ty, level, value)
                }
            };
            for image in &mut abstract_images {
                *image = traits::shifted(image, 1, 0);
            }
            if matches!(field, Field::Value(_)) {
                abstract_images.push(Term::Bound { index: 0 });
            }
            members.push(traits::Member {
                function: None,
                name: label.clone(),
                ty,
                level,
            });
            values.push(value);
        }
        members.push(traits::Member {
            function: None,
            name: String::new(),
            ty: traits::shifted(&tag_type, members.len() as u32, 0),
            level: 1,
        });
        values.push(tag);
        Ok(traits::tuple_value(&members, &values))
    }

    fn field_arguments(&self) -> Vec<Term> {
        let mut arguments = Vec::with_capacity(self.outer_depth + self.domains.len());
        arguments.extend(
            (0..self.outer_depth as u32)
                .rev()
                .map(|index| Term::Bound { index }),
        );
        arguments
    }

    /// Replace the type models, evidence and stable indices. Logical siblings
    /// remain binders for later record initialization or transfer.
    fn instantiate(
        &self,
        cx: &mut Context<'_>,
        at: Node<'_>,
        item: ItemId,
        view: proverb_types::View<'_>,
        arguments: proverb_types::List,
        index_arguments: Option<Node<'_>>,
    ) -> Result<Self> {
        let record = &cx.checked.sigs.adts[&item];
        let arguments = view.list(arguments);
        let (parameters, _) = cx.generic_signature();
        let mut receivers = Vec::with_capacity(self.models.len());
        let mut substitution = Substitution::default();
        let mut images =
            Vec::with_capacity(self.models.len() + self.witnesses.len() + self.index_domains.len());
        for &index in &self.models {
            let argument = *arguments.get(index).ok_or_else(|| cx.mismatch(at))?;
            let receiver = Receiver::from_view(view, argument, parameters)
                .ok_or_else(|| unsupported(at, "this token record's resource argument"))?;
            let carrier = carrier(cx, &receiver)
                .ok_or_else(|| unsupported(at, "this token record's ordinary carrier"))?;
            substitution
                .types
                .insert(record.generics[index].name.clone(), carrier);
            images.push(
                cx.model(&receiver)
                    .ok_or_else(|| unsupported(at, "this token record carrier's model"))?,
            );
            receivers.push(receiver);
        }
        let snapshot_models = images.clone();
        for &(index, interface) in &self.witnesses {
            let position = self
                .models
                .binary_search(&index)
                .expect("a bound has a model binder");
            images.push(cx.traits.witness(cx, &receivers[position], interface, at)?);
        }
        let written = index_arguments.map(children).unwrap_or_default();
        if written.len() != self.index_domains.len() {
            return Err(unsupported(
                at,
                "a token record without its explicit logical indices",
            ));
        }
        let mut indices = vec![];
        let mut snapshot_indices = Vec::with_capacity(written.len());
        for (value, (domain, needs_equality)) in written.into_iter().zip(&self.index_domains) {
            let expected = substitute(&images, domain).map_err(|_| cx.mismatch(value))?;
            let actual = cx.expr(value)?;
            if !cx.check(actual.clone(), expected.clone()) {
                return Err(cx.mismatch(value));
            }
            if *needs_equality {
                indices.push(actual.clone());
            }
            snapshot_indices.push((expected, actual.clone()));
            images.push(actual);
        }
        let prefix = |siblings: usize| -> Vec<Term> {
            let depth = siblings as u32;
            images
                .iter()
                .map(|term| traits::shifted(term, depth, 0))
                .chain((0..depth).rev().map(|index| Term::Bound { index }))
                .collect()
        };
        let domains = self
            .domains
            .iter()
            .enumerate()
            .map(|(index, domain)| substitute(&prefix(index), domain).map_err(|_| cx.mismatch(at)))
            .collect::<Result<Vec<_>>>()?;
        let images = prefix(domains.len());
        let fields = self
            .fields
            .iter()
            .map(|(label, field)| {
                let instantiated = match field {
                    Field::Value(value) => Field::Value(value.clone()),
                    Field::Token(ty) => Field::Token(TokenType {
                        carrier: substitution.ty(&ty.carrier),
                        location: substitute(&images, &ty.location).map_err(|_| cx.mismatch(at))?,
                        contribution: substitute(&images, &ty.contribution)
                            .map_err(|_| cx.mismatch(at))?,
                    }),
                };
                Ok((label.clone(), instantiated))
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(Self {
            fields,
            domains,
            index_domains: vec![],
            indices,
            outer_depth: cx.parameters.len(),
            models: vec![],
            witnesses: vec![],
            snapshot_models,
            snapshot_indices,
            linear_logical: self.linear_logical,
        })
    }
}

pub(super) fn instantiate_token_type(
    cx: &Context<'_>,
    at: Node<'_>,
    declared: &TokenType,
    arguments: &[Term],
) -> Result<TokenType> {
    Ok(TokenType {
        carrier: declared.carrier.clone(),
        location: substitute(arguments, &declared.location).map_err(|_| cx.mismatch(at))?,
        contribution: substitute(arguments, &declared.contribution).map_err(|_| cx.mismatch(at))?,
    })
}

impl Schemas {
    pub(super) fn for_bodies(shared_ports: bool) -> Self {
        Self {
            nominal: Some(RefCell::default()),
            shared_ports,
            ..Self::default()
        }
    }

    pub fn nominal_item(names: &Names, id: ItemId) -> bool {
        names.erased_permission_heads.contains(&id) && names.permission_layouts.contains_key(&id)
    }

    pub fn has_nominal_layout(&self, cx: &Context<'_>, item: ItemId) -> bool {
        self.nominal.is_some() && Self::nominal_item(cx.names, item)
    }

    fn permission(
        &self,
        cx: &Context<'_>,
        view: proverb_types::View<'_>,
        ty: proverb_types::Ty,
        schema: &Schema,
        input_indices: &[String],
    ) -> Option<Ty> {
        let Kind::Adt(item, arguments) = view.kind(ty) else {
            return None;
        };
        let nominal = self.nominal.as_ref()?;
        cx.names.permission_layouts.get(&item)?;
        let indices = schema
            .stable_indices(cx.parameters.len())
            .map(|term| {
                let Term::Bound { index } = term else {
                    return None;
                };
                let position = cx.parameters.len().checked_sub(index as usize + 1)?;
                let (binding, _) = &cx.parameters[position];
                let name = cx.resource_index_sources.get(binding).or_else(|| {
                    cx.scope()?
                        .generics
                        .iter()
                        .find(|parameter| {
                            parameter.decl == *binding && input_indices.contains(&parameter.name)
                        })
                        .map(|parameter| &parameter.name)
                })?;
                Some(proverb_core::Term::Var(name.clone()))
            })
            .collect::<Option<Vec<_>>>()?;
        let (parameters, _) = cx.generic_signature();
        let types = view
            .list(arguments)
            .iter()
            .map(|ty| {
                let receiver = Receiver::from_view(view, *ty, parameters)?;
                carrier(cx, &receiver)
            })
            .collect::<Option<Vec<_>>>()?;
        nominal.borrow_mut().insert(item.0);
        Some(Ty::Apply(cx.names.items[&item].clone(), types, indices))
    }

    pub(super) fn attach_layouts(&self, program: &mut Program, names: &Names) {
        let Some(nominal) = &self.nominal else { return };
        let loaded = self.loaded.borrow();
        for &id in nominal.borrow().iter() {
            let item = ItemId(id);
            let Some(declaration) = program
                .generics
                .permissions
                .iter_mut()
                .find(|decl| decl.name == names.items[&item])
            else {
                continue;
            };
            let schema = &loaded[&item];
            let mut values = Vec::with_capacity(schema.domains.len());
            let mut fields = Vec::new();
            let mut domains = schema.domains.iter();
            for (name, field) in &schema.fields {
                match field {
                    Field::Value(_) => {
                        let domain = domains.next().expect("one domain per logical field");
                        values.push((name.clone(), domain.clone()));
                    }
                    Field::Token(token) => fields.push((name.clone(), token.clone())),
                }
            }
            declaration.layout = Some(PermissionRecordLayout {
                indices: schema
                    .index_domains
                    .iter()
                    .map(|(domain, _)| domain.clone())
                    .collect(),
                values,
                fields,
            });
        }
    }

    fn get(&self, cx: &mut Context<'_>, at: Node<'_>, item: ItemId) -> Result<Rc<Schema>> {
        if let Some(checked) = self.loaded.borrow().get(&item) {
            return Ok(checked.clone());
        }
        let declaration = cx.resolved.world.item(item);
        let at_declaration = cx
            .resolved
            .world
            .file(declaration.file)
            .parsed
            .tree
            .node(declaration.node);
        let environment = std::mem::replace(
            &mut cx.environment,
            CheckedLogicEnv::new(vec![]).expect("the empty logical environment is valid"),
        );
        let mut defining = Context::at_file(
            cx.resolved,
            cx.checked,
            cx.names,
            cx.traits,
            declaration.file,
            environment,
        );
        defining.record = Some(item);
        let result = schema(&mut defining, at_declaration, item);
        cx.environment = defining.environment;
        let checked = Rc::new(result.map_err(|error| {
            if declaration.file == cx.file {
                error
            } else {
                Box::new(codes::core_rejected(
                    at.span(),
                    &format!(
                        "cannot check the declared token record `{}`: {}",
                        declaration.name, error.message
                    ),
                ))
            }
        })?);
        self.loaded.borrow_mut().insert(item, checked.clone());
        Ok(checked)
    }

    pub fn signature(
        &self,
        cx: &mut Context<'_>,
        at: Node<'_>,
        ty: proverb_types::Ty,
        mode: Mode,
        port: SignaturePort<'_>,
    ) -> Result<(LocalRecord, Rc<Schema>)> {
        let indices = at.child(K::ValueArgs).or_else(|| self_indices(cx, at, ty));
        let mut schema = self.for_type(cx, at, ty, false, indices)?;
        let input_indices = match port {
            SignaturePort::PreferPacked if schema.indices.is_empty() => Some(&[][..]),
            SignaturePort::Contract(indices) => Some(indices),
            _ => None,
        };
        let permission = input_indices.and_then(|indices| {
            let global = &cx.checked.sigs.interner;
            self.permission(
                cx,
                proverb_types::View {
                    global,
                    local: global,
                },
                ty,
                &schema,
                indices,
            )
        });
        if permission.is_some() && !schema.indices.is_empty() {
            // The nominal port checks these indices as part of the permission
            // type. The separate equality arguments belong to flattened ports.
            Rc::get_mut(&mut schema)
                .expect("indexed record signature has its own instantiated layout")
                .indices
                .clear();
        }
        cx.parameters.extend(
            schema
                .domains
                .iter()
                .cloned()
                .map(|domain| (u32::MAX, domain)),
        );
        let field_depth = cx.parameters.len();
        for index in &schema.indices {
            let expected =
                traits::shifted(index, (cx.parameters.len() - schema.outer_depth) as u32, 0);
            let domain = cx.infer(expected.clone(), at)?;
            let Term::Sort { level } = cx.infer(domain.clone(), at)? else {
                return Err(cx.mismatch(at));
            };
            cx.parameters.push((u32::MAX, domain.clone()));
            let same = apps(
                cu("Eq", vec![level]),
                [
                    traits::shifted(&domain, 1, 0),
                    traits::shifted(&expected, 1, 0),
                    Term::Bound { index: 0 },
                ],
            );
            cx.parameters.push((u32::MAX, same));
        }
        let depth = cx.parameters.len();
        let mut fields = schema.fields.clone();
        if depth != field_depth {
            let shift = (depth - field_depth) as u32;
            for (_, field) in &mut fields {
                match field {
                    Field::Value(value) => *value = traits::shifted(value, shift, 0),
                    Field::Token(ty) => {
                        ty.location = traits::shifted(&ty.location, shift, 0);
                        ty.contribution = traits::shifted(&ty.contribution, shift, 0);
                    }
                }
            }
        }
        Ok((
            LocalRecord {
                fields,
                indices: schema
                    .indices
                    .iter()
                    .map(|term| traits::shifted(term, (depth - schema.outer_depth) as u32, 0))
                    .collect(),
                depth,
                mode,
                linear_logical: schema.linear_logical,
                permission,
            },
            schema,
        ))
    }

    fn for_type(
        &self,
        cx: &mut Context<'_>,
        at: Node<'_>,
        ty: proverb_types::Ty,
        in_body: bool,
        index_arguments: Option<Node<'_>>,
    ) -> Result<Rc<Schema>> {
        let global = &cx.checked.sigs.interner;
        let local = if in_body {
            &cx.checked.bodies[cx.function_id().0 as usize]
                .as_ref()
                .expect("checked record body")
                .local
        } else {
            global
        };
        let view = proverb_types::View { global, local };
        let Kind::Adt(item, arguments) = view.kind(ty) else {
            return Err(cx.mismatch(at));
        };
        let template = self.get(cx, at, item)?;
        if template.witnesses.is_empty() && template.index_domains.is_empty() {
            return Ok(template);
        }
        Ok(Rc::new(template.instantiate(
            cx,
            at,
            item,
            view,
            arguments,
            index_arguments,
        )?))
    }
}

fn self_indices<'a>(cx: &Context<'a>, at: Node<'a>, ty: proverb_types::Ty) -> Option<Node<'a>> {
    let mut segments = at.children().filter(|part| part.kind() == K::PathSeg);
    segments.next()?.child(K::SelfUpper)?;
    if segments.next().is_some() {
        return None;
    }
    let owner = &cx.checked.sigs.impls[cx.scope()?.owner?.0 as usize];
    if owner.self_ty != ty || owner.file != cx.file {
        return None;
    }
    let receiver = cx
        .resolved
        .world
        .file(owner.file)
        .parsed
        .tree
        .node(owner.node)
        .children()
        .filter(|part| part.kind().is_type_node())
        .nth(usize::from(owner.interface.is_some()))?;
    let name = receiver
        .children()
        .filter(|part| part.kind() == K::PathSeg)
        .last()?
        .child(K::Ident)?;
    let record = item(cx.checked, cx.names, ty)?;
    if resolved_at(cx.resolved, cx.file, name.index()) != Some(Def::Item(record)) {
        return None;
    }
    receiver.child(K::ValueArgs)
}

fn token_name(binding: u32, field: &str) -> String {
    format!("$token record port {binding} {field}")
}

impl LocalRecord {
    pub fn allows(&self, cx: &Context<'_>, source: u32, mode: Mode) -> bool {
        match (mode, self.mode) {
            (Mode::Shr, _) | (Mode::Mut, Mode::Mut) | (Mode::Val, Mode::Val) => true,
            (Mode::Mut, Mode::Val) => mutable_token_place(cx, source),
            _ => false,
        }
    }

    pub fn permission(&self) -> Option<&Ty> {
        self.permission.as_ref()
    }

    pub fn shared_permission(&self) -> Option<&Ty> {
        self.permission.as_ref().filter(|_| self.mode == Mode::Shr)
    }

    pub fn shared_arguments(
        &self,
        root: u32,
        depth: usize,
    ) -> (LArg, impl Iterator<Item = Term> + '_) {
        self.arguments(root, depth, Mode::Shr)
    }

    pub fn arguments(
        &self,
        root: u32,
        depth: usize,
        mode: Mode,
    ) -> (LArg, impl Iterator<Item = Term> + '_) {
        let argument = match mode {
            Mode::Val => LArg::Own(name(root)),
            Mode::Shr => LArg::Shr(name(root)),
            Mode::Mut => LArg::Mut(name(root)),
        };
        (argument, self.values(depth))
    }

    fn values(&self, depth: usize) -> impl Iterator<Item = Term> + '_ {
        self.fields
            .iter()
            .filter_map(move |(_, field)| match field {
                Field::Value(value) => Some(traits::shifted(value, (depth - self.depth) as u32, 0)),
                Field::Token(_) => None,
            })
    }

    fn borrow_field(
        &self,
        root: u32,
        field: &str,
        destination: &str,
        mode: Mode,
    ) -> TokenRecordStep {
        if let Some(permission) = &self.permission {
            TokenRecordStep::BorrowAs(
                name(root),
                permission.clone(),
                field.to_owned(),
                destination.to_owned(),
                mode,
            )
        } else if mode == Mode::Mut {
            TokenRecordStep::BorrowMut(name(root), field.to_owned(), destination.to_owned())
        } else {
            TokenRecordStep::Borrow(name(root), field.to_owned(), destination.to_owned())
        }
    }
    pub(super) fn shared_values(&self, item: ItemId, schema: Rc<Schema>) -> SharedRecordValues {
        SharedRecordValues {
            item,
            depth: self.depth,
            schema,
            fields: self
                .fields
                .iter()
                .filter_map(|(name, field)| match field {
                    Field::Value(value) => Some((name.clone(), value.clone())),
                    Field::Token(_) => None,
                })
                .collect(),
        }
    }

    pub fn require_owned(&self, at: Node<'_>) -> Result<()> {
        match self.mode {
            Mode::Val => Ok(()),
            Mode::Shr => Err(shared_record_move(at)),
            Mode::Mut => Err(Box::new(
                Diagnostic::new(
                    proverb_types::codes::WRONG_MODE,
                    "cannot move an exclusively borrowed token record",
                    at.span(),
                    "this record is held by `&mut`",
                )
                .help("reborrow the record or move it from its owner"),
            )),
        }
    }

    pub fn types(&self, depth: usize) -> impl Iterator<Item = (&str, TokenType)> {
        let shift = (depth - self.depth) as u32;
        self.fields.iter().filter_map(move |(label, field)| {
            let Field::Token(ty) = field else { return None };
            Some((
                label.as_str(),
                TokenType {
                    carrier: ty.carrier.clone(),
                    location: traits::shifted(&ty.location, shift, 0),
                    contribution: traits::shifted(&ty.contribution, shift, 0),
                },
            ))
        })
    }

    pub fn indices_at(&self, depth: usize) -> impl Iterator<Item = Term> {
        self.indices
            .iter()
            .map(move |term| traits::shifted(term, (depth - self.depth) as u32, 0))
    }

    pub fn store(&self, binding: u32, depth: usize) -> Vec<Stmt> {
        let record = name(binding);
        let types: Vec<_> = self
            .types(depth)
            .map(|(label, ty)| (label.to_owned(), ty))
            .collect();
        let mut code = Vec::with_capacity(types.len() + 2);
        code.push(declare_record(record.clone(), types, self.linear_logical));
        for (label, field) in &self.fields {
            if matches!(field, Field::Token(_)) {
                code.push(operation(TokenRecordStep::Put(
                    record.clone(),
                    label.clone(),
                    token_name(binding, label),
                )));
            }
        }
        let pack = if let Some(permission) = &self.permission {
            TokenRecordStep::PackAs(
                record,
                permission.clone(),
                self.values(depth).collect(),
                vec![],
            )
        } else {
            TokenRecordStep::Pack(record, vec![])
        };
        code.push(operation(pack));
        code
    }

    /// Move fields from a whole owned record to the checked call or return
    /// telescope. The runtime operand consumes the enclosing value.
    pub fn extract(&self, source: u32, at: Node<'_>, depth: usize, transfer: &mut Transfer) {
        let site = at.index();
        let record = name(source);
        transfer
            .steps
            .push(operation(TokenRecordStep::Unpack(record.clone())));
        for (label, field) in &self.fields {
            match field {
                Field::Value(value) => {
                    transfer
                        .logical
                        .push(traits::shifted(value, (depth - self.depth) as u32, 0))
                }
                Field::Token(_) => {
                    let token = format!("$token record field {site} {label}");
                    transfer.steps.push(operation(TokenRecordStep::Take(
                        record.clone(),
                        label.clone(),
                        token.clone(),
                    )));
                    transfer.tokens.push(token);
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub fn borrow(
        &self,
        source: u32,
        site: u32,
        depth: usize,
        mode: Mode,
        loans: &mut Loans,
        logical: &mut Vec<Term>,
        tokens: &mut Vec<LArg>,
    ) {
        for (label, field) in &self.fields {
            match field {
                Field::Value(value) => {
                    logical.push(traits::shifted(value, (depth - self.depth) as u32, 0))
                }
                Field::Token(_) => {
                    let loan = loans.token(source, label, self, mode, site);
                    tokens.push(if mode == Mode::Mut {
                        LArg::Mut(loan)
                    } else {
                        LArg::Shr(loan)
                    });
                }
            }
        }
    }

    pub fn result(
        &self,
        cx: &mut Context<'_>,
        binding: u32,
        types: TokenCallResults,
        trailing_logical: usize,
        parameters: &[proverb_core::TypeParameter],
        arguments: &[Ty],
    ) -> (Vec<String>, LocalRecord) {
        let logical_count = types.logical.len();
        let scope_size = logical_count + trailing_logical;
        let depth = cx.parameters.len() + scope_size;
        let mut values = types.logical.into_iter().enumerate();
        let mut logical_names = Vec::new();
        let mut token_names = Vec::new();
        let mut tokens = types.tokens.into_iter();
        let mut fields = Vec::with_capacity(self.fields.len());
        for (label, field) in &self.fields {
            let port = token_name(binding, label);
            let value = match field {
                Field::Value(_) => {
                    let (index, domain) = values.next().expect("checked record result telescope");
                    cx.parameters.push((u32::MAX, domain));
                    logical_names.push(port);
                    Field::Value(Term::Bound {
                        index: (scope_size - 1 - index) as u32,
                    })
                }
                Field::Token(_) => {
                    token_names.push(port);
                    Field::Token(tokens.next().expect("checked record result token types"))
                }
            };
            fields.push((label.clone(), value));
        }
        let mut indices = Vec::with_capacity(self.indices.len());
        for index in 0..self.indices.len() {
            let (_, domain) = values.next().expect("checked record index result");
            cx.parameters.push((u32::MAX, domain));
            logical_names.push(format!("$token record index {binding} {index}"));
            let (position, equality) = values.next().expect("checked record index equality");
            let (head, arguments) = search::spine(&equality);
            let (Term::Constant { name, .. }, [_, declared, Term::Bound { index: 0 }]) =
                (head, arguments.as_slice())
            else {
                unreachable!("a record index result proves equality with its declared value");
            };
            debug_assert_eq!(name, "Eq");
            // Token results are already instantiated at the declared index.
            // Keep that same value for subsequent calls that infer the index
            // from this record. The additional binder carries the checked
            // equality from the returned index back to this declared value.
            indices.push(traits::shifted(declared, (scope_size - position) as u32, 0));
            cx.parameters.push((u32::MAX, equality));
            logical_names.push(format!("$token record index equality {binding} {index}"));
        }
        logical_names.extend(token_names);
        (
            logical_names,
            LocalRecord {
                fields,
                indices,
                depth,
                mode: Mode::Val,
                linear_logical: self.linear_logical,
                permission: self.permission.as_ref().map(|permission| {
                    let substitution = Substitution {
                        types: parameters
                            .iter()
                            .map(|p| p.name.clone())
                            .zip(arguments.iter().cloned())
                            .collect(),
                        ..Substitution::default()
                    };
                    substitution.ty(permission)
                }),
            },
        )
    }
}

fn shared_record_move(at: Node<'_>) -> Box<Diagnostic> {
    Box::new(
        Diagnostic::new(
            proverb_types::codes::WRONG_MODE,
            "cannot move a shared token record",
            at.span(),
            "this record is available through a shared borrow",
        )
        .help("borrow the record or move it from its owner"),
    )
}

pub(super) fn infer_record_indices(
    cx: &mut Context<'_>,
    header: &super::Header,
    arguments: &[Node<'_>],
    explicit: &[Option<Node<'_>>],
    records: &Records,
    values: &mut [Option<Term>],
) -> Result<()> {
    let signature = header
        .declaration
        .definition
        .token_contract
        .as_ref()
        .unwrap();
    let ordinary = header
        .record_parameters
        .iter()
        .map(|parameter| (parameter, arguments[parameter.position]));
    let provided = header
        .record_needs
        .iter()
        .filter_map(|parameter| explicit[parameter.position].map(|argument| (parameter, argument)));
    for (parameter, argument) in ordinary.chain(provided) {
        let place = if argument.kind() == K::RefExpr {
            one(argument)?
        } else {
            argument
        };
        let binding = local_binding(cx, place)?;
        let (_, actual) = records.read(binding).ok_or_else(|| cx.mismatch(argument))?;
        if let (Some(Ty::Apply(expected, _, formal)), Some(Ty::Apply(chosen, _, supplied))) =
            (parameter.layout.permission(), actual.permission())
            && expected == chosen
        {
            for (formal, supplied) in formal.iter().zip(supplied) {
                let (proverb_core::Term::Var(formal), proverb_core::Term::Var(supplied)) =
                    (formal, supplied)
                else {
                    continue;
                };
                if let Some(position) = signature
                    .index_inputs
                    .iter()
                    .position(|name| name == formal)
                    && let Some(evidence) = super::named_resource_index(cx, supplied)
                {
                    super::assign_argument_index(cx, argument, position, evidence, values)?;
                }
            }
        }
        let depth = parameter.layout.depth - header.witness_depth;
        for (formal, evidence) in parameter
            .layout
            .indices
            .iter()
            .zip(actual.indices_at(cx.parameters.len()))
        {
            super::infer_argument_index(cx, argument, depth, formal, evidence, values)?;
        }
        // Direct locations already have a token port, so they need no extra equality port.
        for ((name, formal), (actual_name, evidence)) in parameter
            .layout
            .types(parameter.layout.depth)
            .zip(actual.types(cx.parameters.len()))
        {
            if name != actual_name {
                return Err(cx.mismatch(argument));
            }
            super::infer_argument_index(
                cx,
                argument,
                depth,
                &formal.location,
                evidence.location,
                values,
            )?;
            super::infer_argument_index(
                cx,
                argument,
                depth,
                &formal.contribution,
                evidence.contribution,
                values,
            )?;
        }
    }
    Ok(())
}

pub(super) fn ports(parameter: &Parameter, depth: usize) -> impl Iterator<Item = TokenParam> {
    parameter.layout.types(depth).map(|(label, ty)| TokenParam {
        name: token_name(parameter.binding, label),
        mode: parameter.layout.mode,
        ty,
    })
}

pub(super) fn return_transfer(
    cx: &mut Context<'_>,
    entry: &Header,
    records: &Records,
    value: Node<'_>,
    logical: Vec<Term>,
    tokens: Vec<String>,
) -> Result<Transfer> {
    let record = entry.record_result.as_ref().expect("a record result");
    let field = if matches!(value.kind(), K::CallExpr | K::WithPerms) {
        value
    } else {
        returned_parts(cx, value, entry.outputs.len())?[record.position]
    };
    let binding = if matches!(field.kind(), K::CallExpr | K::WithPerms) {
        field.index()
    } else {
        local_binding(cx, field)?
    };
    let local = records.owned(binding, field)?;
    let mut transfer = Transfer {
        logical,
        tokens,
        ..Default::default()
    };
    local.extract(binding, field, cx.parameters.len(), &mut transfer);
    append_return_indices(cx, entry, field, local, &mut transfer.logical)?;
    Ok(transfer)
}

fn append_return_indices(
    cx: &mut Context<'_>,
    entry: &Header,
    at: Node<'_>,
    local: &LocalRecord,
    logical: &mut Vec<Term>,
) -> Result<()> {
    if local.indices.is_empty() {
        return Ok(());
    }
    let contract = entry
        .declaration
        .definition
        .token_contract
        .as_ref()
        .unwrap();
    let depth = cx.parameters.len();
    let mut images: Vec<_> = (0..entry.witness_depth + contract.domains.len())
        .map(|slot| Term::Bound {
            index: (depth - 1 - slot) as u32,
        })
        .chain(logical.iter().cloned())
        .collect();
    for index in local.indices_at(depth) {
        logical.push(index.clone());
        images.push(index);
        let expected = contract
            .results
            .get(logical.len())
            .ok_or_else(|| cx.mismatch(at))?;
        let expected = substitute(&images, expected).map_err(|_| cx.mismatch(at))?;
        let proof = prove_index_equality(cx, at, &expected)?;
        images.push(proof.clone());
        logical.push(proof);
    }
    Ok(())
}

pub(super) fn local_binding(cx: &Context<'_>, value: Node<'_>) -> Result<u32> {
    let mut segments = value.children().filter(|node| node.kind() == K::PathSeg);
    if value.kind() == K::PathExpr
        && let Some(segment) = segments.next()
        && segments.next().is_none()
        && let Some(name) = segment.child(K::Ident)
        && let Some(Def::Local(local)) = resolved_at(cx.resolved, cx.file, name.index())
    {
        return Ok(local.decl);
    }
    Err(unsupported(
        value,
        "a token record argument or result without a local binding",
    ))
}

fn initializer(cx: &mut Context<'_>, value: Node<'_>) -> Result<Term> {
    if value.kind() != K::Ident {
        return cx.expr(value);
    }
    let Some(Def::Local(local)) = resolved_at(cx.resolved, cx.file, value.index()) else {
        return Err(unsupported(value, "this logical field initializer"));
    };
    if let Some((_, term, depth)) = cx
        .local_values
        .iter()
        .rev()
        .find(|(id, _, _)| *id == local.decl)
    {
        return Ok(traits::shifted(
            term,
            (cx.parameters.len() - depth) as u32,
            0,
        ));
    }
    cx.parameters
        .iter()
        .rev()
        .position(|(id, _)| *id == local.decl)
        .map(|index| Term::Bound {
            index: index as u32,
        })
        .ok_or_else(|| unsupported(value, "this logical field initializer"))
}

pub(super) fn construct(
    cx: &mut Context<'_>,
    schemas: &Schemas,
    tokens: &Bindings,
    statement: Node<'_>,
    binding: u32,
) -> Result<(Stmt, LocalRecord)> {
    let init = statement
        .child(K::StructExpr)
        .ok_or_else(|| unsupported(statement, "this token record initializer"))?;
    let body = cx.checked.bodies[cx.function_id().0 as usize]
        .as_ref()
        .ok_or_else(|| cx.mismatch(init))?;
    let ty = body
        .exprs
        .get(&init.index())
        .copied()
        .ok_or_else(|| cx.mismatch(init))?;
    let indices = statement
        .child(K::PathType)
        .and_then(|annotation| annotation.child(K::ValueArgs));
    let schema = schemas.for_type(cx, init, ty, true, indices)?;
    let view = proverb_types::View {
        global: &cx.checked.sigs.interner,
        local: &body.local,
    };
    let permission = schemas.permission(cx, view, ty, &schema, &[]);
    let mut fields = Vec::with_capacity(schema.fields.len());
    // Preserve the caller's models and evidence while replacing the sibling binders.
    let mut arguments = schema.field_arguments();
    for (label, field) in &schema.fields {
        let value = init
            .children()
            .filter(|f| f.kind() == K::FieldInit)
            .find(|f| {
                f.child(K::Ident)
                    .is_some_and(|name| name.text(cx.text) == label)
            })
            .ok_or_else(|| unsupported(init, "a missing logical field initializer"))?;
        let value = children(value)
            .into_iter()
            .next()
            .unwrap_or_else(|| value.child(K::Ident).unwrap());
        let pure = if matches!(field, Field::Value(_)) {
            let domain = substitute(
                &arguments,
                &schema.domains[arguments.len() - schema.outer_depth],
            )
            .map_err(|_| cx.mismatch(value))?;
            let pure = initializer(cx, value)?;
            if !cx.check(pure.clone(), domain) {
                return Err(cx.mismatch(value));
            }
            arguments.push(pure.clone());
            Some(pure)
        } else {
            None
        };
        fields.push((label, field, value, pure));
    }

    let depth = cx.parameters.len();
    let record = name(binding);
    let mut logical = Vec::with_capacity(fields.len());
    let mut types = vec![];
    let mut stores = vec![];
    let mut equalities = vec![];
    for (label, field, value, pure) in fields {
        let field = if let Field::Token(declared) = field {
            let expected = instantiate_token_type(cx, value, declared, &arguments)?;
            let original = argument(cx, value, Mode::Val, tokens)?;
            if original.ty.is_none() {
                return Err(cx.mismatch(value));
            }
            let proofs = prove_indices(cx, &original.type_at(depth), &expected, value, value)?;
            if proofs.location.is_some() || proofs.contribution.is_some() {
                equalities.push((label.clone(), proofs));
            }
            types.push((label.clone(), expected.clone()));
            stores.push(operation(TokenRecordStep::Put(
                record.clone(),
                label.clone(),
                original.name.clone(),
            )));
            Field::Token(expected)
        } else {
            Field::Value(pure.expect("logical initializer was checked"))
        };
        logical.push((label.clone(), field));
    }
    let mut code = vec![declare_record(record.clone(), types, schema.linear_logical)];
    code.extend(stores);
    let pack = if let Some(ty) = &permission {
        let values = logical
            .iter()
            .filter_map(|(_, field)| match field {
                Field::Value(value) => Some(value.clone()),
                Field::Token(_) => None,
            })
            .collect();
        TokenRecordStep::PackAs(record, ty.clone(), values, equalities)
    } else {
        TokenRecordStep::Pack(record, equalities)
    };
    code.push(operation(pack));
    Ok((
        Stmt::Block(code),
        LocalRecord {
            fields: logical,
            indices: schema.indices.clone(),
            depth,
            mode: Mode::Val,
            linear_logical: schema.linear_logical,
            permission,
        },
    ))
}

pub(super) fn ascribe(
    cx: &mut Context<'_>,
    schemas: &Schemas,
    annotation: Node<'_>,
    statement: Node<'_>,
    local: &LocalRecord,
    source: u32,
    destination: u32,
) -> Result<(Stmt, LocalRecord)> {
    let body = cx.checked.bodies[cx.function_id().0 as usize]
        .as_ref()
        .expect("checked record body");
    let ty = body.locals[&destination].ty;
    let schema = schemas.for_type(cx, annotation, ty, true, annotation.child(K::ValueArgs))?;
    if !schema.indices.is_empty() {
        return Err(unsupported(
            annotation,
            "an ascription of a separate permission index",
        ));
    }
    let depth = cx.parameters.len();
    let mut transfer = Transfer::default();
    local.extract(source, statement, depth, &mut transfer);
    let mut arguments = schema.field_arguments();
    if schema.domains.len() != transfer.logical.len() {
        return Err(cx.mismatch(annotation));
    }
    for (domain, value) in schema.domains.iter().zip(&transfer.logical) {
        let expected = substitute(&arguments, domain).map_err(|_| cx.mismatch(annotation))?;
        if !cx.check(value.clone(), expected) {
            return Err(cx.mismatch(annotation));
        }
        arguments.push(value.clone());
    }
    let record = name(destination);
    let mut values = transfer.logical.into_iter();
    let mut tokens = local.types(depth).zip(transfer.tokens);
    let mut fields = Vec::with_capacity(schema.fields.len());
    let mut declarations = vec![];
    let mut stores = vec![];
    let mut equalities = vec![];
    let input = children(statement)
        .last()
        .copied()
        .ok_or_else(|| cx.mismatch(statement))?;
    for (label, field) in &schema.fields {
        let field = match field {
            Field::Value(_) => Field::Value(values.next().expect("checked logical field count")),
            Field::Token(ty) => {
                let ((was, actual), token) =
                    tokens.next().ok_or_else(|| cx.mismatch(annotation))?;
                if was != label {
                    return Err(cx.mismatch(annotation));
                }
                let expected = instantiate_token_type(cx, annotation, ty, &arguments)?;
                let proof = prove_indices(cx, &actual, &expected, input, annotation)?;
                if proof.location.is_some() || proof.contribution.is_some() {
                    equalities.push((label.clone(), proof));
                }
                declarations.push((label.clone(), expected.clone()));
                stores.push(operation(TokenRecordStep::Put(
                    record.clone(),
                    label.clone(),
                    token,
                )));
                Field::Token(expected)
            }
        };
        fields.push((label.clone(), field));
    }
    if tokens.next().is_some() {
        return Err(cx.mismatch(annotation));
    }
    transfer.steps.push(declare_record(
        record.clone(),
        declarations,
        schema.linear_logical,
    ));
    transfer.steps.extend(stores);
    transfer
        .steps
        .push(operation(TokenRecordStep::Pack(record, equalities)));
    Ok((
        Stmt::Block(transfer.steps),
        LocalRecord {
            fields,
            indices: vec![],
            depth,
            mode: Mode::Val,
            linear_logical: schema.linear_logical,
            permission: None,
        },
    ))
}

fn declare_record(name: String, fields: Vec<(String, TokenType)>, linear: bool) -> Stmt {
    operation(if linear {
        TokenRecordStep::DeclareLinear(name, fields)
    } else {
        TokenRecordStep::Declare(name, fields)
    })
}

pub(super) fn destruct(
    cx: &mut Context<'_>,
    tokens: &mut Bindings,
    statement: Node<'_>,
    binding: u32,
    local: &LocalRecord,
) -> Result<Stmt> {
    let pattern = statement
        .child(K::StructPat)
        .ok_or_else(|| unsupported(statement, "this token record pattern"))?;
    let record = name(binding);
    let mut steps = vec![operation(TokenRecordStep::Unpack(record.clone()))];
    for field in pattern.children().filter(|n| n.kind() == K::FieldPat) {
        let Some(label) = field.child(K::Ident) else {
            continue;
        };
        let Some((_, value)) = local
            .fields
            .iter()
            .find(|(name, _)| name == label.text(cx.text))
        else {
            continue;
        };
        let dest = field_pattern_name(cx.resolved, cx.file, field)?.index();
        match value {
            Field::Value(value) => cx.local_values.push((dest, value.clone(), local.depth)),
            Field::Token(ty) => {
                let name = format!("$resource field {dest}");
                steps.push(operation(TokenRecordStep::Take(
                    record.clone(),
                    label.text(cx.text).to_owned(),
                    name.clone(),
                )));
                tokens.insert(
                    dest,
                    BoundToken {
                        name,
                        ty: Some(ty.clone()),
                        depth: local.depth,
                    },
                );
            }
        }
    }
    Ok(Stmt::Block(steps))
}

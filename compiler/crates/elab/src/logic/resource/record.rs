//! Elaboration of the erased fields of a local token record.
use super::*;
use crate::lower::token_records::field_pattern_name;
use proverb_core::TokenRecordStep;
use proverb_resolve::ItemId;
use std::rc::Rc;

enum Field {
    Value(Term),
    Token(TokenType),
}

pub(super) struct LocalRecord {
    fields: Vec<(String, Field)>,
    depth: usize,
}

pub(super) type Records = BTreeMap<u32, Rc<LocalRecord>>;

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

fn name(binding: u32) -> String {
    format!("$token record {binding}")
}

fn operation(step: TokenRecordStep) -> Stmt {
    Stmt::TokenStep(Box::new(TokenStep::Record(step)))
}

pub(super) fn relocate(source: u32, destination: u32) -> Stmt {
    operation(TokenRecordStep::Move(name(source), name(destination)))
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
    if declaration.file != cx.file {
        return Err(unsupported(at, "a token record declared in another file"));
    }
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
                .ok_or_else(|| unsupported(field, "this logical field type"))?;
            result.push((label, annotation, token(cx.checked, slot.ty)));
        }
    }
    Ok(result)
}

/// Add the logical siblings to the signature telescope. A token field
/// describes the contribution at the resulting depth, after those siblings.
pub(super) fn signature(cx: &mut Context<'_>, at: Node<'_>, item: ItemId) -> Result<LocalRecord> {
    let fields = fields(cx, at, item)?;
    let locals = cx.local_values.len();
    let result = (|| {
        for &(label, annotation, is_token) in &fields {
            if !is_token {
                let domain = cx.ty(annotation)?;
                cx.parameters.push((u32::MAX, domain));
                cx.local_values.push((
                    label.index(),
                    Term::Bound { index: 0 },
                    cx.parameters.len(),
                ));
            }
        }
        let depth = cx.parameters.len();
        let mut layout = Vec::with_capacity(fields.len());
        for (label, annotation, is_token) in fields {
            let field = if is_token {
                Field::Token(token_type(cx, annotation)?)
            } else {
                let (_, _, bound_at) = cx.local_values[locals..]
                    .iter()
                    .find(|(binding, _, _)| *binding == label.index())
                    .expect("the logical field has a signature binder");
                Field::Value(Term::Bound {
                    index: (depth - bound_at) as u32,
                })
            };
            layout.push((label.text(cx.text).to_owned(), field));
        }
        Ok(LocalRecord {
            fields: layout,
            depth,
        })
    })();
    cx.local_values.truncate(locals);
    result
}

fn token_name(binding: u32, field: &str) -> String {
    format!("$token record port {binding} {field}")
}

impl LocalRecord {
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

    pub fn store(&self, binding: u32, depth: usize) -> Vec<Stmt> {
        let record = name(binding);
        let types: Vec<_> = self
            .types(depth)
            .map(|(label, ty)| (label.to_owned(), ty))
            .collect();
        let mut code = Vec::with_capacity(types.len() + 2);
        code.push(operation(TokenRecordStep::Declare(record.clone(), types)));
        for (label, field) in &self.fields {
            if matches!(field, Field::Token(_)) {
                code.push(operation(TokenRecordStep::Put(
                    record.clone(),
                    label.clone(),
                    token_name(binding, label),
                )));
            }
        }
        code.push(operation(TokenRecordStep::Pack(record, vec![])));
        code
    }

    /// Move fields from a whole owned record to the checked call or return
    /// telescope. The runtime operand consumes the enclosing value.
    pub fn extract(&self, source: u32, site: u32, depth: usize, transfer: &mut Transfer) {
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

    pub fn result(
        &self,
        cx: &mut Context<'_>,
        binding: u32,
        types: TokenCallResults,
    ) -> (Vec<String>, LocalRecord) {
        let logical_count = types.logical.len();
        let depth = cx.parameters.len() + logical_count;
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
                        index: (logical_count - 1 - index) as u32,
                    })
                }
                Field::Token(_) => {
                    token_names.push(port);
                    Field::Token(tokens.next().expect("checked record result token types"))
                }
            };
            fields.push((label.clone(), value));
        }
        logical_names.extend(token_names);
        (logical_names, LocalRecord { fields, depth })
    }
}

pub(super) fn ports(parameter: &Parameter, depth: usize) -> impl Iterator<Item = TokenParam> {
    parameter.layout.types(depth).map(|(label, ty)| TokenParam {
        name: token_name(parameter.binding, label),
        mode: Mode::Val,
        ty,
    })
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
    tokens: &Bindings,
    statement: Node<'_>,
    item: ItemId,
    binding: u32,
) -> Result<(Stmt, LocalRecord)> {
    let init = statement
        .child(K::StructExpr)
        .ok_or_else(|| unsupported(statement, "this token record initializer"))?;
    let mut fields = Vec::new();
    for (label, annotation, is_token) in self::fields(cx, statement, item)? {
        let id = label.text(cx.text);
        let value = init
            .children()
            .filter(|f| f.kind() == K::FieldInit)
            .find(|f| {
                f.child(K::Ident)
                    .is_some_and(|label| label.text(cx.text) == id)
            })
            .ok_or_else(|| unsupported(init, "a missing logical field initializer"))?;
        let value = children(value)
            .into_iter()
            .next()
            .unwrap_or_else(|| value.child(K::Ident).unwrap());
        let pure = (!is_token).then(|| initializer(cx, value)).transpose()?;
        fields.push((label, annotation, value, pure));
    }

    let depth = cx.parameters.len();
    let locals = cx.local_values.len();
    cx.local_values.extend(
        fields.iter().filter_map(|(label, _, _, value)| {
            value.clone().map(|term| (label.index(), term, depth))
        }),
    );
    let result = (|| {
        let record = name(binding);
        let mut logical = Vec::with_capacity(fields.len());
        let mut types = vec![];
        let mut stores = vec![];
        let mut equalities = vec![];
        for (label, annotation, value, pure) in fields {
            let label = label.text(cx.text).to_owned();
            let field = if let Some(pure) = pure {
                let domain = cx.ty(annotation)?;
                if !cx.check(pure.clone(), domain) {
                    return Err(cx.mismatch(value));
                }
                Field::Value(pure)
            } else {
                let expected = token_type(cx, annotation)?;
                let original = argument(cx, value, Mode::Val, tokens)?;
                if original.ty.is_none() {
                    return Err(cx.mismatch(value));
                }
                let proofs =
                    prove_indices(cx, &original.type_at(depth), &expected, value, annotation)?;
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
            };
            logical.push((label, field));
        }
        let mut code = vec![operation(TokenRecordStep::Declare(record.clone(), types))];
        code.extend(stores);
        code.push(operation(TokenRecordStep::Pack(record, equalities)));
        Ok((
            Stmt::Block(code),
            LocalRecord {
                fields: logical,
                depth,
            },
        ))
    })();
    cx.local_values.truncate(locals);
    result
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

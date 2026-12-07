//! Elaboration of the erased fields of a local token record.
use super::*;
use crate::lower::token_records::field_pattern_name;
use proverb_core::TokenRecordStep;
use proverb_resolve::ItemId;

enum Field {
    Value(Term),
    Token(TokenType),
}

pub(super) struct LocalRecord {
    fields: BTreeMap<String, Field>,
    depth: usize,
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
    let declaration = cx.resolved.world.item(item);
    if declaration.file != cx.file {
        return Err(unsupported(
            statement,
            "a token record declared in another file",
        ));
    }
    let declarations = cx
        .resolved
        .world
        .file(declaration.file)
        .parsed
        .tree
        .node(declaration.node)
        .child(K::FieldList)
        .ok_or_else(|| unsupported(statement, "this token record layout"))?;
    let init = statement
        .child(K::StructExpr)
        .ok_or_else(|| unsupported(statement, "this token record initializer"))?;
    let mut fields = Vec::new();
    for field in declarations
        .children()
        .filter(|field| field.kind() == K::Field)
    {
        let label = field
            .child(K::Ident)
            .ok_or_else(|| unsupported(field, "this token record field"))?;
        let id = label.text(cx.text);
        let signature = cx.checked.sigs.adts[&item]
            .fields
            .iter()
            .find(|field| field.name == id)
            .ok_or_else(|| unsupported(field, "this token record field"))?;
        if !signature.logical {
            continue;
        }
        let annotation = field
            .child(K::PathType)
            .ok_or_else(|| unsupported(field, "this logical field type"))?;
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
        let pure = (!token(cx.checked, signature.ty))
            .then(|| initializer(cx, value))
            .transpose()?;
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
        let mut logical = BTreeMap::new();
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
            logical.insert(label, field);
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
        let Some(value) = local.fields.get(label.text(cx.text)) else {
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

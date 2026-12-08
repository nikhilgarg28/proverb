//! Lower lifetime capability signatures. The sealed Alive view
//! denotes the exclusive Token contribution at this lifetime's location.
use crate::codes;
use proverb_core::{Intrinsic, Mode, Param, Term};
use proverb_resolve::{Def, Resolved};
use proverb_syntax::{Diagnostic, Kind as K, Node};
use proverb_types::FnSig;

pub(crate) use proverb_core::intrinsics::TOKEN;

pub(crate) fn contract_labels<'a>(
    list: Node<'a>,
    text: &str,
    declared: &[Option<&str>],
) -> Result<Vec<Option<Node<'a>>>, Box<Diagnostic>> {
    use proverb_types::items::ContractLabelError;
    proverb_types::items::contract_labels(list, text, declared).map_err(|err| {
        let (label, message, note) = match err {
            ContractLabelError::Missing(entry) => (
                entry,
                "this contract entry has no name",
                "write a contract entry name",
            ),
            ContractLabelError::Unknown(label) => (
                label,
                "the called function has no contract entry of this name",
                "use a name from the matching contract clause",
            ),
            ContractLabelError::Repeated(label) => (
                label,
                "the same contract entry is supplied twice",
                "remove one use of this entry name",
            ),
        };
        Box::new(Diagnostic::new(
            codes::PERMISSION_NOT_IN_SCOPE,
            message,
            label.span(),
            note,
        ))
    })
}

fn last_token(path: Node<'_>) -> Option<Node<'_>> {
    path.children()
        .filter(|n| n.kind() == K::PathSeg)
        .last()?
        .child(K::Ident)
}

pub(crate) fn scope_key(node: u32) -> String {
    format!("$scope key {node}")
}

pub(crate) fn alive_item(resolved: &Resolved, id: proverb_resolve::ItemId) -> bool {
    resolved.world.is_std_item(id, "lifetime", "Alive")
}

// Only a shared, unconditional input can be split. A named tuple needs a
// representation for the aggregate binding before its components can be used.
fn shared_tuple(clause: K, item: Node<'_>) -> Option<Node<'_>> {
    if clause != K::Needs || item.child(K::Ident).is_some() || item.child(K::If).is_some() {
        return None;
    }
    let reference = item.child(K::RefType)?;
    if reference.child(K::Mut).is_some() {
        return None;
    }
    reference.child(K::TupleType)
}

fn is_alive_path(resolved: &Resolved, file: proverb_resolve::FileId, path: Node<'_>) -> bool {
    matches!(last_token(path).and_then(|name| crate::logic::resolved_at(resolved, file, name.index())),
        Some(Def::Item(id)) if path.kind() == K::PathType && alive_item(resolved, id))
}

fn tuple_leaves(tuple: Node<'_>) -> Vec<Node<'_>> {
    let mut leaves = Vec::new();
    let mut pending = vec![tuple];
    while let Some(node) = pending.pop() {
        if node.kind() == K::TupleType {
            let start = pending.len();
            pending.extend(node.children().filter(|n| !n.is_token()));
            pending[start..].reverse();
        } else {
            leaves.push(node);
        }
    }
    leaves
}

/// Every returned leaf is a resolved standard Alive application. An empty
/// list denotes a represented unit need. An unsupported leaf blocks the
/// whole tuple so a mixed requirement cannot silently lose a component.
fn permission_paths<'a>(
    resolved: &Resolved,
    file: proverb_resolve::FileId,
    clause: K,
    item: Node<'a>,
) -> Result<Option<Vec<Node<'a>>>, Node<'a>> {
    if let Some(tuple) = shared_tuple(clause, item) {
        let leaves = tuple_leaves(tuple);
        if let Some(&path) = leaves.iter().find(|p| !is_alive_path(resolved, file, **p)) {
            return Err(path);
        }
        return Ok(Some(leaves));
    }
    let path = item
        .child(K::PathType)
        .or_else(|| item.child(K::RefType)?.child(K::PathType));
    Ok(path
        .filter(|p| is_alive_path(resolved, file, *p))
        .map(|path| vec![path]))
}

pub(crate) fn permission_contract_item(
    resolved: &Resolved,
    file: proverb_resolve::FileId,
    clause: K,
    item: Node<'_>,
) -> bool {
    matches!(permission_paths(resolved, file, clause, item), Ok(Some(_)))
}

pub(crate) fn lifetime_key(ty: &proverb_core::Ty) -> Option<&str> {
    if let proverb_core::Ty::Perm(_, Term::App(_, key)) = ty
        && let Term::Var(name) = &**key
    {
        return Some(name);
    }
    None
}

pub(crate) fn contract(
    resolved: &Resolved,
    signature: &FnSig,
    clause: K,
    binding: Option<Intrinsic>,
) -> Result<Vec<Param>, Box<Diagnostic>> {
    let file = resolved.world.file(signature.file);
    let declaration = file.parsed.tree.node(signature.node);
    let Some(needs) = declaration.child(clause) else {
        return Ok(vec![]);
    };
    let uses = &resolved.files[signature.file.0 as usize].uses;
    let def = |name: Node<'_>| {
        uses.binary_search_by_key(&name.index(), |use_| use_.at)
            .ok()
            .map(|index| uses[index].def)
    };
    let mut out = Vec::new();
    for item in needs.children().filter(|n| n.kind() == K::ContractItem) {
        let Some(paths) =
            permission_paths(resolved, signature.file, clause, item).map_err(|path| {
                Box::new(codes::not_yet(
                    path.span(),
                    "this tuple component",
                    "this permission type in a shared tuple",
                ))
            })?
        else {
            continue;
        };
        let mode = match item.child(K::RefType) {
            Some(reference) if reference.child(K::Mut).is_none() => Mode::Shr,
            Some(_) => Mode::Mut,
            None => Mode::Val,
        };
        let supported = match (clause, binding) {
            (K::Gives, Some(binding)) if binding.lifetime_entry() => mode == Mode::Val,
            (K::Needs, Some(binding)) if binding.lifetime_exit() => mode == Mode::Val,
            (K::Gives, None) => mode == Mode::Val,
            (K::Needs, None) => true,
            (K::Needs, _) => mode == Mode::Shr,
            _ => false,
        };
        if item.child(K::If).is_some() || !supported {
            return Err(Box::new(codes::not_yet(
                item.span(),
                "this lifetime permission",
                "this form of Alive permission transfer",
            )));
        }
        for path in paths {
            let args: Vec<_> = path
                .child(K::ValueArgs)
                .into_iter()
                .flat_map(|n| n.children())
                .filter(|n| !n.is_token())
                .collect();
            let [arg] = args.as_slice() else {
                return Err(Box::new(codes::not_yet(
                    item.span(),
                    "this lifetime permission",
                    "an Alive need without one key",
                )));
            };
            let parameter = last_token(*arg).and_then(def).and_then(|d| match d {
                Def::Local(local) if arg.kind() == K::PathExpr => signature
                    .generics
                    .iter()
                    .chain(&signature.logical_results)
                    .find(|g| {
                        g.decl == local.decl
                            && g.opaque_index.is_some_and(|ty| {
                                resolved.world.is_std_item(ty, "lifetime", "Lifetime")
                            })
                    }),
                _ => None,
            });
            let Some(parameter) = parameter else {
                return Err(Box::new(Diagnostic::new(
                    proverb_syntax::Code(200),
                    "Alive requires a Lifetime key",
                    arg.span(),
                    "expected a logical parameter of type Lifetime",
                )));
            };
            out.push(Param {
                name: item
                    .child(K::Ident)
                    .map(|n| n.text(&file.text).to_owned())
                    .unwrap_or_else(|| {
                        format!(
                            "$alive {}",
                            if shared_tuple(clause, item).is_some() {
                                path.index()
                            } else {
                                item.index()
                            }
                        )
                    }),
                mode,
                ty: proverb_core::intrinsics::alive(Term::Var(parameter.name.clone())),
            });
        }
    }
    Ok(out)
}

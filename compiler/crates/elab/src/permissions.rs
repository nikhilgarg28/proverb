//! Lower the explicit borrowed lifetime capability. The sealed Alive view
//! denotes the exclusive Token contribution at this lifetime's location.
use crate::codes;
use proverb_core::{Intrinsic, Mode, Param, Term};
use proverb_resolve::{Def, Resolved};
use proverb_syntax::{Diagnostic, Kind as K, Node};
use proverb_types::FnSig;

pub(crate) use proverb_core::intrinsics::TOKEN;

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

/// True only for a source contract item whose permission is represented by
/// the independently checked Core permission channel.
pub(crate) fn alive_contract_item(
    resolved: &Resolved,
    file: proverb_resolve::FileId,
    item: Node<'_>,
) -> bool {
    let path = item
        .child(K::PathType)
        .or_else(|| item.child(K::RefType)?.child(K::PathType));
    let Some(name) = path.and_then(last_token) else {
        return false;
    };
    matches!(crate::logic::resolved_at(resolved, file, name.index()), Some(Def::Item(id)) if alive_item(resolved, id))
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
        let path = item
            .child(K::PathType)
            .or_else(|| item.child(K::RefType).and_then(|r| r.child(K::PathType)));
        let Some(path) = path else { continue };
        let Some(Def::Item(id)) = last_token(path).and_then(def) else {
            continue;
        };
        if !alive_item(resolved, id) {
            continue;
        }
        let mode = match item.child(K::RefType) {
            Some(reference) if reference.child(K::Mut).is_none() => Mode::Shr,
            Some(_) => Mode::Mut,
            None => Mode::Val,
        };
        let supported = match (clause, binding) {
            (K::Gives, Some(binding)) if binding.lifetime_entry() => mode == Mode::Val,
            (K::Needs, Some(binding)) if binding.lifetime_exit() => mode == Mode::Val,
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
                .unwrap_or_else(|| format!("$alive {}", item.index())),
            mode,
            ty: proverb_core::intrinsics::alive(Term::Var(parameter.name.clone())),
        });
    }
    Ok(out)
}

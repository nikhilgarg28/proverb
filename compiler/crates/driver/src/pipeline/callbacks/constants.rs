//! Constants and statics of a block that a closure in it uses. The code of a
//! closure becomes a declaration of the module, where the names of the block
//! are not in scope, so these become declarations of the module before it.
use super::{Edit, K, Node, Round, Tokens};
use proverb_resolve::Def;
use proverb_syntax::quote;
use proverb_types::FnSig;
use std::collections::BTreeMap;

/// The names in `n`, a part of the function `f`, that stand for constants and
/// statics of a block, each with the declaration.
fn named<'a>(round: Round<'a>, f: &FnSig, n: Node<'_>) -> impl Iterator<Item = (u32, u32)> + 'a {
    let names = &round.resolved.files[f.file.0 as usize];
    let nodes = match names.local_constants.is_empty() {
        true => 0..0,
        false => n.index()..n.end_index(),
    };
    names.uses.within(nodes).iter().filter_map(move |u| {
        let Def::Item(id) = u.def else { return None };
        let item = round.resolved.world.item(id);
        item.local.then_some((u.at, item.node))
    })
}

/// The declarations outside `n` among those that it names.
fn outside<'a>(round: Round<'a>, f: &FnSig, n: Node<'_>) -> impl Iterator<Item = u32> + 'a {
    let nodes = n.index()..n.end_index();
    let declarations = named(round, f, n).map(|(_, item)| item);
    declarations.filter(move |item| !nodes.contains(item))
}

/// Whether the code of the closure `c` names one of a block around it, so
/// that it cannot stand anywhere else.
pub(super) fn holds(round: Round<'_>, f: &FnSig, c: Node<'_>) -> bool {
    outside(round, f, c).next().is_some()
}

/// Move those that the closures of a function use, with the constants that
/// their own values use, from its blocks to the module.
pub(super) fn lower(round: Round<'_>, f: &FnSig) -> Option<Edit> {
    let Round {
        resolved,
        checked,
        names,
        ..
    } = round;
    let file = resolved.world.file(f.file);
    let (tree, src) = (&file.parsed.tree, &file.input(f.file));
    let body = tree.node(f.node).child(K::Block)?;
    if named(round, f, body).next().is_none() {
        return None;
    }
    let closures = body.subtree().filter(|n| n.kind() == K::ClosureExpr);
    let used = closures.flat_map(|c| outside(round, f, c));
    let mut used = used.collect::<Vec<_>>();
    let mut moved = BTreeMap::new();
    while let Some(item) = used.pop() {
        if moved.contains_key(&item) {
            continue;
        }
        let name = tree.node(item).child(K::Ident)?;
        let fresh = names.fresh("ProverbConstant", f, item);
        moved.insert(item, Tokens::invented(fresh, name, src));
        used.extend(outside(round, f, tree.node(item)));
    }
    if moved.is_empty() {
        return None;
    }
    // `Self` in one is a single type, the one that the `impl` is written for.
    let owner = f.owner.map(|id| &checked.sigs.impls[id.0 as usize]);
    let owner = owner.and_then(|i| proverb_types::implemented(tree.node(i.node)));
    let plain =
        |t: &Node<'_>| t.kind() == K::PathType && !t.subtree().any(|n| n.kind() == K::GenericArgs);
    let written = owner.filter(plain).map(|t| Tokens::capture(t, src));
    let mut replaced = BTreeMap::new();
    for (&item, fresh) in &moved {
        let item = tree.node(item);
        replaced.insert(item.child(K::Ident)?.index(), fresh);
        for this in item.subtree().filter(|n| n.kind() == K::SelfUpper) {
            replaced.insert(this.index(), written.as_ref()?);
        }
    }
    let names = named(round, f, body);
    replaced.extend(names.filter_map(|(at, item)| Some((at, moved.get(&item)?))));
    let replace = |at| replaced.get(&at).map(|&with| quote!([with]));
    let mut declarations = Tokens::default();
    for &item in moved.keys() {
        declarations.splice(&Tokens::capture_with(tree.node(item), src, replace));
    }
    let left = Tokens::capture_with(body, src, |at| match moved.contains_key(&at) {
        true => Some(Tokens::default()),
        false => replace(at),
    });
    Some((body.index(), left, declarations))
}

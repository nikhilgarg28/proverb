//! What each call of a closure supplies: its `needs` (`fn.closure.needs`).
use super::{K, Mode, Node};
use proverb_resolve::ItemId;
use proverb_types::{Body, FnSig, Kind, Ty, View, items::contract_entries};
use std::collections::HashMap;

/// An entry of a closure's `needs`.
#[derive(Clone, Copy)]
pub(super) struct Need<'a> {
    entry: Node<'a>,
    /// its type as it is written, without the mode
    pub written: Node<'a>,
    pub ty: Ty,
    pub mode: Mode,
}

impl<'a> Need<'a> {
    pub fn name(&self) -> Option<Node<'a>> {
        self.entry.child(K::Ident)
    }

    /// Whether the body may lend what it takes by value by `&mut`.
    pub fn mutable(&self) -> bool {
        self.entry.child(K::Mut).is_some()
    }
}

/// The mode that a type begins with, and the type after it.
pub(super) fn mode_of(written: Node<'_>) -> Option<(Mode, Node<'_>)> {
    if written.kind() != K::RefType {
        return Some((Mode::Val, written));
    }
    let mode = match written.child(K::Mut) {
        Some(_) => Mode::Mut,
        None => Mode::Shr,
    };
    Some((mode, written.children().find(|n| !n.is_token())?))
}

/// The modes that a closure's entries have.
pub(super) fn modes(closure: Node<'_>) -> impl Iterator<Item = (Mode, Node<'_>)> {
    let entries = contract_entries(closure, K::Needs);
    let types = entries.filter(|e| e.proof_annotation().is_none());
    types.filter_map(|entry| {
        let written = entry.children().find(|n| n.kind().is_type_node())?;
        Some((mode_of(written)?.0, entry))
    })
}

/// The entries of `closure` with their types. `None` where one has an error.
pub(super) fn of<'a>(closure: Node<'a>, body: &Body) -> Option<Vec<Need<'a>>> {
    let entries = contract_entries(closure, K::Needs).map(|entry| {
        let written = entry.children().find(|n| n.kind().is_type_node())?;
        let (mode, written) = mode_of(written)?;
        let ty = *body.exprs.get(&written.index())?;
        Some(Need {
            entry,
            written,
            ty,
            mode,
        })
    });
    entries.collect()
}

/// What the checker knows each of the `count` parameters of its method by in
/// the body of `closure` (`fn.closure.generics`).
pub(super) fn keys(closure: Node<'_>, count: usize) -> Vec<u32> {
    match closure.child(K::Generics) {
        Some(list) => (list.children())
            .filter_map(|p| p.child(K::Ident))
            .map(|name| name.index())
            .collect(),
        None => (closure.index()..).take(count).collect(),
    }
}

/// The entry of the `needs` of `method` itself that a closure's entry, `ty`
/// in `mode`, repeats to name it (`fn.closure.needs.method`). The trait's
/// arguments are `inputs`.
pub(super) fn repeated(
    view: &View<'_>,
    method: &FnSig,
    inputs: &[Ty],
    keys: &[u32],
    mode: Mode,
    ty: Ty,
) -> Option<u32> {
    fn same(view: &View<'_>, inputs: &[Ty], keys: &[u32], stated: Ty, ty: Ty) -> bool {
        match (view.kind(stated), view.kind(ty)) {
            (Kind::Param(0), _) => false,
            (Kind::Param(i), kind) => match (inputs.get(i as usize - 1), kind) {
                (Some(&input), kind) => input == ty || view.kind(input) == kind,
                (None, Kind::ScopedIndex(key, _)) => {
                    keys.get(i as usize - 1 - inputs.len()) == Some(&key)
                }
                (None, _) => false,
            },
            (Kind::Adt(a, x), Kind::Adt(b, y)) => {
                let (x, y) = (view.list(x), view.list(y));
                let mut parts = x.iter().zip(y);
                a == b && x.len() == y.len() && parts.all(|(&x, &y)| same(view, inputs, keys, x, y))
            }
            (a, b) => stated == ty || a == b,
        }
    }
    let slots = method.needs.iter().filter_map(|slot| slot.permission);
    let mut entries = slots.filter_map(|i| method.contract_tys.get(i));
    let found = entries.find(|e| e.mode == mode && same(view, inputs, keys, e.ty, ty));
    found.map(|e| e.node)
}

/// An associated type through which the one method of a trait takes what a
/// closure needs (`fn.closure.needs.type`).
#[derive(Clone, Copy, PartialEq)]
pub(super) struct Member {
    /// where the trait declares it
    pub token: u32,
    pub mode: Mode,
}

/// The members of `interface` through which `method` takes entries, and the
/// entries of its own `needs` that take them, each with the member's place.
pub(super) fn members(
    view: &View<'_>,
    interface: ItemId,
    method: &FnSig,
) -> (Vec<Member>, HashMap<u32, usize>) {
    let mut members = Vec::new();
    let mut taken = HashMap::new();
    for slot in &method.needs {
        let Some(entry) = slot.permission.and_then(|i| method.contract_tys.get(i)) else {
            continue;
        };
        let Kind::Associated(owner, token, arguments, _) = view.kind(entry.ty) else {
            continue;
        };
        let receiver = view.list(arguments).first();
        if owner != interface || !receiver.is_some_and(|&t| view.kind(t) == Kind::Param(0)) {
            continue;
        }
        let member = Member {
            token,
            mode: entry.mode,
        };
        let at = members.iter().position(|m| *m == member);
        let at = at.unwrap_or_else(|| {
            members.push(member);
            members.len() - 1
        });
        taken.insert(entry.node, at);
    }
    (members, taken)
}

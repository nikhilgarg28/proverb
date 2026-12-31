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
fn mode_of(written: Node<'_>) -> Option<(Mode, Node<'_>)> {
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

//! Source declarations of `std` used by this compilation.
use proverb_resolve::{Def, FileId, ItemId, ItemKind, Resolved};
use proverb_syntax::Kind as K;
use proverb_types::{Checked, FnId};
use std::collections::HashSet;

pub(crate) struct Selection {
    pub functions: Vec<bool>,
    pub types: HashSet<ItemId>,
    pub logical_traits: HashSet<ItemId>,
    pub logical_props: HashSet<ItemId>,
}

enum Dependency {
    Function(FnId),
    Proposition(ItemId),
}

pub(crate) fn select(resolved: &Resolved, checked: &Checked) -> Selection {
    let sigs = &checked.sigs;
    let mut selected = Selection {
        functions: vec![false; sigs.fns.len()],
        types: HashSet::new(),
        logical_traits: HashSet::new(),
        logical_props: HashSet::new(),
    };
    if resolved.world.std.is_none() {
        return selected;
    }
    let w = &resolved.world;
    let mut observe =
        |file: FileId, def: Def, out: &mut Vec<Dependency>| match def {
            Def::Item(id) | Def::Variant(id, _)
                if w.item(id).kind == ItemKind::Prop && w.in_std(w.item(id).module) =>
            {
                if selected.logical_props.insert(id) {
                    out.push(Dependency::Proposition(id));
                }
            }
            Def::Item(id) if w.in_std(w.item(id).module) => {
                if sigs.traits.contains_key(&id) && w.is_std_item(id, "perm", "Resource") {
                    selected.logical_traits.insert(id);
                }
                if sigs.adts.get(&id).is_some_and(|a| {
                    a.logical || a.generics.iter().any(|p| p.opaque_index.is_some())
                }) {
                    selected.types.insert(id);
                }
                out.extend(sigs.fn_of_item.get(&id).copied().map(Dependency::Function));
            }
            Def::Local(local) if w.in_std(w.file(file).module) => {
                out.extend(
                    sigs.local_fns
                        .get(&(file, local.decl))
                        .copied()
                        .map(Dependency::Function),
                );
            }
            _ => {}
        };
    let mut pending = Vec::new();
    for (i, file) in w.files.iter().enumerate() {
        if w.in_std(file.module) {
            continue;
        }
        let mut uses = resolved.files[i].uses.iter().peekable();
        for n in file.parsed.tree.root().children() {
            while let Some(use_) = uses.next_if(|u| u.at < n.end_index()) {
                if n.kind() != K::UseItem {
                    observe(FileId(i as u32), use_.def, &mut pending);
                }
            }
        }
    }
    let source_reference_method = |id: FnId| {
        let f = &sigs.fns[id.0 as usize];
        f.owner.is_some_and(|i| {
            let owner = &sigs.impls[i.0 as usize];
            owner.interface.is_none()
                && matches!(sigs.interner.global_kind(owner.self_ty),
                    proverb_types::Kind::Adt(item, _) if w.is_std_item(item, "lifetime", "Ref")
                        || w.is_std_item(item, "lifetime", "RefMut"))
        })
    };
    for body in checked.bodies.iter().flatten() {
        pending.extend(body.calls.values().filter_map(|call| {
            source_reference_method(call.function).then_some(Dependency::Function(call.function))
        }));
    }
    let mut shared = false;
    let mut mutable = false;
    for lend in checked
        .bodies
        .iter()
        .flatten()
        .flat_map(|body| body.lends.values())
    {
        shared |= lend.mode == proverb_types::Mode::Shr;
        mutable |= lend.mode == proverb_types::Mode::Mut;
    }
    if shared || mutable {
        pending.extend(sigs.fn_of_item.iter().filter_map(|(&item, &function)| {
            ((shared
                && ["begin_shared", "end_shared"]
                    .into_iter()
                    .any(|name| w.is_std_item(item, "lifetime", name)))
                || (mutable
                    && ["begin_mutable", "end_mutable"]
                        .into_iter()
                        .any(|name| w.is_std_item(item, "lifetime", name))))
            .then_some(Dependency::Function(function))
        }));
    }
    let runtime_assert = sigs
        .fn_of_item
        .iter()
        .find_map(|(&item, &f)| w.is_std_item(item, "ops", "assert").then_some(f));
    while let Some(dependency) = pending.pop() {
        let (file_id, declaration) = match dependency {
            Dependency::Proposition(id) => {
                let item = w.item(id);
                (item.file, w.file(item.file).parsed.tree.node(item.node))
            }
            Dependency::Function(id) => {
                let f = &sigs.fns[id.0 as usize];
                let file = w.file(f.file);
                if selected.functions[id.0 as usize]
                    || !w.in_std(file.module)
                    || f.owner.is_some() && !source_reference_method(id)
                    || f.trait_owner.is_some()
                    || Some(id) == runtime_assert
                {
                    continue;
                }
                let declaration = file.parsed.tree.node(f.node);
                if declaration.child(K::Extern).is_some()
                    || declaration
                        .child(K::Block)
                        .is_none_or(proverb_resolve::to_come)
                        && declaration.child(K::TrustedNote).is_none()
                {
                    continue;
                }
                selected.functions[id.0 as usize] = true;
                (f.file, declaration)
            }
        };
        let uses = &resolved.files[file_id.0 as usize].uses;
        let start = uses.partition_point(|u| u.at < declaration.index());
        for use_ in uses[start..]
            .iter()
            .take_while(|u| u.at < declaration.end_index())
        {
            observe(file_id, use_.def, &mut pending);
        }
    }
    selected
}

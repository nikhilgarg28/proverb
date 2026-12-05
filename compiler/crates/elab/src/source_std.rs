//! Source-backed, free functions of `std` used by this compilation.
use proverb_resolve::{Def, FileId, ItemId, Resolved};
use proverb_syntax::Kind as K;
use proverb_types::{Checked, FnId};
use std::collections::HashSet;

pub(crate) struct Selection {
    pub functions: Vec<bool>,
    pub types: HashSet<ItemId>,
    pub logical_traits: HashSet<ItemId>,
    pub logical_props: HashSet<ItemId>,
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
    // std types seen so far whose declarations have not been walked
    let mut type_queue: Vec<ItemId> = Vec::new();
    let mut observe =
        |file: FileId, def: Def, out: &mut Vec<FnId>, types: &mut Vec<ItemId>| match def {
            Def::Variant(id, _) if w.in_std(w.item(id).module) => {
                if sigs.adts.get(&id).is_some_and(|a| !a.foreign) && selected.types.insert(id) {
                    types.push(id);
                }
            }
            Def::Item(id) if w.in_std(w.item(id).module) => {
                if sigs.traits.contains_key(&id) && w.is_std_item(id, "perm", "Resource") {
                    selected.logical_traits.insert(id);
                }
                if w.is_std_item(id, "lifetime", "Dead") {
                    selected.logical_props.insert(id);
                }
                // every std struct and enum a selected declaration names,
                // with the types its own declaration names
                if sigs.adts.get(&id).is_some_and(|a| !a.foreign) && selected.types.insert(id) {
                    types.push(id);
                }
                out.extend(sigs.fn_of_item.get(&id).copied());
            }
            Def::Local(local) if w.in_std(w.file(file).module) => {
                out.extend(sigs.local_fns.get(&(file, local.decl)).copied());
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
                    observe(FileId(i as u32), use_.def, &mut pending, &mut type_queue);
                }
            }
        }
    }
    // an inherent method of a std struct or enum (`Ref`, `Option`, ...)
    let source_reference_method = |id: FnId| {
        let f = &sigs.fns[id.0 as usize];
        f.owner.is_some_and(|i| {
            let owner = &sigs.impls[i.0 as usize];
            owner.interface.is_none()
                && matches!(sigs.interner.global_kind(owner.self_ty),
                    proverb_types::Kind::Adt(item, _) if w.in_std(w.item(item).module))
        })
    };
    // methods the program calls; a selected std body's calls follow below
    for (i, body) in checked.bodies.iter().enumerate() {
        let Some(body) = body else { continue };
        if w.in_std(w.file(sigs.fns[i].file).module) {
            continue;
        }
        pending.extend(
            body.calls
                .values()
                .filter_map(|call| source_reference_method(call.function).then_some(call.function)),
        );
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
            .then_some(function)
        }));
    }
    let runtime_assert = sigs
        .fn_of_item
        .iter()
        .find_map(|(&item, &f)| w.is_std_item(item, "ops", "assert").then_some(f));
    loop {
        while let Some(item) = type_queue.pop() {
            let it = w.item(item);
            let declaration = w.file(it.file).parsed.tree.node(it.node);
            let uses = &resolved.files[it.file.0 as usize].uses;
            let start = uses.partition_point(|u| u.at < declaration.index());
            for use_ in uses[start..]
                .iter()
                .take_while(|u| u.at < declaration.end_index())
            {
                observe(it.file, use_.def, &mut pending, &mut type_queue);
            }
        }
        let Some(id) = pending.pop() else { break };
        {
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
            if let Some(body) = &checked.bodies[id.0 as usize] {
                pending.extend(body.calls.values().filter_map(|call| {
                    source_reference_method(call.function).then_some(call.function)
                }));
            }
            let uses = &resolved.files[f.file.0 as usize].uses;
            let start = uses.partition_point(|u| u.at < declaration.index());
            for use_ in uses[start..]
                .iter()
                .take_while(|u| u.at < declaration.end_index())
            {
                observe(f.file, use_.def, &mut pending, &mut type_queue);
            }
        }
    }
    selected
}

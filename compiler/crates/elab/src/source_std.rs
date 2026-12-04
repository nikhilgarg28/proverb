//! Source-backed, free functions of `std` used by this compilation.
use proverb_resolve::{Def, FileId, ItemId, Resolved};
use proverb_syntax::Kind as K;
use proverb_types::{FnId, Sigs};
use std::collections::HashSet;

pub(crate) struct Selection {
    pub functions: Vec<bool>,
    pub logical_types: HashSet<ItemId>,
}

pub(crate) fn select(resolved: &Resolved, sigs: &Sigs) -> Selection {
    let mut selected = Selection {
        functions: vec![false; sigs.fns.len()],
        logical_types: HashSet::new(),
    };
    if resolved.world.std.is_none() {
        return selected;
    }
    let w = &resolved.world;
    let mut observe = |file: FileId, def: Def, out: &mut Vec<FnId>| match def {
        Def::Item(id) if w.in_std(w.item(id).module) => {
            if sigs.adts.get(&id).is_some_and(|a| a.logical) {
                selected.logical_types.insert(id);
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
                    observe(FileId(i as u32), use_.def, &mut pending);
                }
            }
        }
    }
    let runtime_assert = sigs
        .fn_of_item
        .iter()
        .find_map(|(&item, &f)| w.is_std_item(item, "ops", "assert").then_some(f));
    while let Some(id) = pending.pop() {
        let f = &sigs.fns[id.0 as usize];
        let file = w.file(f.file);
        if selected.functions[id.0 as usize]
            || !w.in_std(file.module)
            || f.owner.is_some()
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
        {
            continue;
        }
        selected.functions[id.0 as usize] = true;
        let uses = &resolved.files[f.file.0 as usize].uses;
        let start = uses.partition_point(|u| u.at < declaration.index());
        for use_ in uses[start..]
            .iter()
            .take_while(|u| u.at < declaration.end_index())
        {
            observe(f.file, use_.def, &mut pending);
        }
    }
    selected
}

//! Dependency exposure through declaration signatures of a manifest library.

use crate::{FileId, FileNames, ItemId, Vis, World, codes};
use proverb_syntax::{Diagnostic, Span};
use std::collections::{HashMap, HashSet, VecDeque};

pub(crate) struct SignatureUse {
    pub owner: ItemId,
    pub target: ItemId,
    pub span: Span,
    pub via_impl: bool,
}

pub(crate) fn report(world: &World, files: &mut [FileNames]) {
    if !world.crate_edges.iter().any(|edges| edges.library) {
        return;
    }
    let mut by_owner = HashMap::<ItemId, Vec<(FileId, SignatureUse)>>::new();
    for (file, names) in files.iter_mut().enumerate() {
        for reference in std::mem::take(&mut names.signature_uses) {
            by_owner
                .entry(reference.owner)
                .or_default()
                .push((FileId(file as u32), reference));
        }
    }

    let mut pending: VecDeque<_> = world
        .items
        .iter()
        .enumerate()
        .filter_map(|(index, item)| {
            let id = ItemId(index as u32);
            let krate = world.module(item.module).package;
            (item.vis == Vis::Public
                && world
                    .crate_edges
                    .get(krate.0 as usize)
                    .is_some_and(|edges| edges.library)
                && (world.imports.public_modules.contains(&item.module)
                    || world.imports.public_items.contains(&id)))
            .then_some(id)
        })
        .collect();
    let mut seen = HashSet::new();
    let mut authorization = HashMap::new();
    let mut reported = HashSet::new();
    while let Some(id) = pending.pop_front() {
        if !seen.insert(id) {
            continue;
        }
        let owner = world.item(id);
        let origin = world.module(owner.module).package;
        for (file, reference) in by_owner.remove(&id).into_iter().flatten() {
            let target = world.item(reference.target);
            let dependency = world.module(target.module).package;
            if dependency == origin {
                pending.push_back(reference.target);
                continue;
            }
            // A foreign crate checks its own exported surface. If it exposes
            // another crate, its public edge must extend this crate's path.
            let allowed = authorization
                .entry((origin, dependency))
                .or_insert_with(|| world.public_path(origin, dependency));
            if !*allowed
                && reported.insert((file, reference.owner, reference.target, reference.via_impl))
            {
                let subject = if reference.via_impl {
                    format!("the public implementation for `{}`", owner.name)
                } else {
                    format!("`{}`", owner.name)
                };
                files[file.0 as usize].diags.push(
                    Diagnostic::new(
                        codes::SIGNATURE_EXPOSES,
                        format!(
                            "{subject} exposes `{}` from a private dependency",
                            target.name
                        ),
                        reference.span,
                        "this declaration is reachable from the public API",
                    )
                    .help("Use a public dependency path to this crate or narrow the API."),
                );
            }
        }
    }
}

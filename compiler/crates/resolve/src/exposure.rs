//! Dependency exposure through declarations of a library and published C APIs.

use crate::{FileId, FileNames, ItemId, PackageId, Vis, World, codes};
use proverb_syntax::hash::{FastMap, FastSet};
use proverb_syntax::{Diagnostic, Kind, Span};
use std::collections::VecDeque;

#[derive(serde::Serialize, serde::Deserialize, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Owner {
    Item(ItemId),
    Impl(FileId, u32),
    ForeignMethod(FileId, u32),
}

#[derive(serde::Serialize, serde::Deserialize, Clone)]
pub(crate) struct SignatureUse {
    pub owner: Owner,
    pub target: ItemId,
    pub span: Span,
    pub source: bool,
    pub foreign: bool,
}

#[derive(serde::Serialize, serde::Deserialize, Clone)]
pub(crate) struct Implementation {
    pub owner: Owner,
    pub local_inputs: Vec<ItemId>,
    pub receiver: Option<ItemId>,
    pub trait_impl: bool,
}

fn library(world: &World, krate: PackageId) -> bool {
    world.edges(krate).is_some_and(|edge| edge.library)
}

pub(crate) fn report(world: &World, files: &mut [FileNames]) {
    if !world.has_manifests() {
        return;
    }
    let mut by_owner = FastMap::<Owner, Vec<(FileId, SignatureUse)>>::default();
    let mut implementations = Vec::new();
    let mut foreign = VecDeque::new();
    for (index, names) in files.iter_mut().enumerate() {
        for reference in std::mem::take(&mut names.signature_uses) {
            by_owner
                .entry(reference.owner)
                .or_default()
                .push((FileId(index as u32), reference));
        }
        implementations.append(&mut names.public_impls);
        let file = FileId(index as u32);
        let krate = world.module(world.file(file).module).package;
        for method in std::mem::take(&mut names.foreign_methods) {
            foreign.push_back((krate, "signature", Owner::ForeignMethod(file, method)));
        }
    }

    let mut surface = VecDeque::new();
    for (index, item) in world.items.iter().enumerate() {
        let krate = world.module(item.module).package;
        if item.vis != Vis::Public || world.edges(krate).is_none() {
            continue;
        }
        let id = ItemId(index as u32);
        if library(world, krate)
            && (world.imports.public_modules.contains(&item.module)
                || world.imports.public_items.contains(&id))
        {
            surface.push_back(Owner::Item(id));
        }
        let decl = world.file(item.file).parsed.tree.node(item.node);
        if is_foreign_signature(decl.kind()) && decl.child(Kind::Extern).is_some() {
            let kind = if item.kind == crate::ItemKind::Fn {
                "signature"
            } else {
                "layout"
            };
            foreign.push_back((krate, kind, Owner::Item(id)));
        }
    }

    let mut waiting = FastMap::<ItemId, Vec<usize>>::default();
    let mut by_impl = FastMap::default();
    let mut remaining = Vec::new();
    for (index, implementation) in implementations.iter().enumerate() {
        by_impl.insert(implementation.owner, implementation);
        remaining.push(implementation.local_inputs.len());
        if implementation.local_inputs.is_empty() {
            surface.push_back(implementation.owner);
        }
        for &item in &implementation.local_inputs {
            waiting.entry(item).or_default().push(index);
        }
    }

    let mut authorization = FastMap::default();
    let mut reported = FastSet::default();
    let mut seen = FastSet::default();
    while let Some((origin, kind, owner)) = foreign.pop_front() {
        if !seen.insert((origin, owner)) {
            continue;
        }
        for (file, reference) in by_owner.get(&owner).into_iter().flatten() {
            if !reference.foreign {
                continue;
            }
            let dependency = world.module(world.item(reference.target).module).package;
            if *authorization
                .entry((origin, dependency))
                .or_insert_with(|| world.public_path(origin, dependency))
            {
                foreign.push_back((origin, kind, Owner::Item(reference.target)));
            } else if reported.insert((*file, owner, reference.target)) {
                let name = world.crate_display_name(dependency);
                files[file.0 as usize].diags.push(exposure_error(
                    world,
                    origin,
                    dependency,
                    reference.span,
                    format!("published C {kind} mentions private dependency {name}"),
                ));
            }
        }
    }
    let mut seen = FastSet::default();
    while let Some(owner) = surface.pop_front() {
        if !seen.insert(owner) {
            continue;
        }
        if let Owner::Item(id) = owner {
            for index in waiting.remove(&id).into_iter().flatten() {
                remaining[index] -= 1;
                if remaining[index] == 0 {
                    surface.push_back(implementations[index].owner);
                }
            }
        }
        for (file, reference) in by_owner.get(&owner).into_iter().flatten() {
            if !reference.source {
                continue;
            }
            let target = world.item(reference.target);
            let origin = world.module(world.file(*file).module).package;
            let dependency = world.module(target.module).package;
            if dependency == origin {
                surface.push_back(Owner::Item(reference.target));
            } else if !*authorization
                .entry((origin, dependency))
                .or_insert_with(|| world.public_path(origin, dependency))
                && reported.insert((*file, owner, reference.target))
            {
                let subject = match owner {
                    Owner::Item(id) => format!("`{}`", world.item(id).name),
                    Owner::Impl(..) => {
                        let implementation = by_impl[&owner];
                        match (implementation.receiver, implementation.trait_impl) {
                            (Some(id), true) => {
                                format!("the public implementation for `{}`", world.item(id).name)
                            }
                            (Some(id), false) => format!("`{}`", world.item(id).name),
                            (None, _) => "the public implementation".into(),
                        }
                    }
                    Owner::ForeignMethod(..) => unreachable!("foreign root in source traversal"),
                };
                files[file.0 as usize].diags.push(exposure_error(
                    world,
                    origin,
                    dependency,
                    reference.span,
                    format!(
                        "{subject} exposes `{}` from a private dependency",
                        target.name
                    ),
                ));
            }
        }
    }
}

pub(crate) fn is_foreign_signature(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::FnItem | Kind::StructItem | Kind::TypeItem | Kind::EnumItem | Kind::UnionItem
    )
}

pub(crate) fn exposure_error(
    world: &World,
    origin: PackageId,
    dependency: PackageId,
    span: Span,
    message: String,
) -> Diagnostic {
    let mut diagnostic = Diagnostic::new(
        codes::SIGNATURE_EXPOSES,
        message,
        span,
        "this declaration is reachable from the public API",
    )
    .note(format!(
        "crate `{}` needs a public dependency path to `{}`",
        world.crate_display_name(origin),
        world.crate_display_name(dependency)
    ));
    if let Some(path) = world.dependency_path(origin, dependency) {
        let mut chain = vec![world.crate_display_name(origin).to_owned()];
        let mut private = Vec::new();
        for (source, alias, public) in path {
            chain.push(alias.to_owned());
            if !public {
                private.push(format!(
                    "`{alias}` in the manifest for crate `{}`",
                    world.crate_display_name(source)
                ));
            }
        }
        diagnostic = diagnostic
            .note(format!("dependency path: {}", chain.join(" -> ")))
            .help(format!(
                "Set public = true on {}, or narrow the API.",
                private.join(", ")
            ));
    } else {
        diagnostic =
            diagnostic.help("Use a public dependency path to this crate or narrow the API.");
    }
    diagnostic
}

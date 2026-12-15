//! Source declarations of `std` used by this compilation.
use proverb_resolve::{Def, FileId, ItemId, ItemKind, Resolved};
use proverb_syntax::{Kind as K, Node};
use proverb_types::{Checked, FnId, ImplId};
use std::collections::HashSet;

pub(crate) struct Selection {
    pub functions: Vec<bool>,
    pub types: HashSet<ItemId>,
    pub traits: HashSet<ItemId>,
    pub implementations: HashSet<ImplId>,
    pub logical_traits: HashSet<ItemId>,
    pub logical_props: HashSet<ItemId>,
    pub opaque_representations: HashSet<ItemId>,
}

enum Dependency {
    Function(FnId),
    TypeDeclaration(ItemId),
    OpaqueRepresentation(ItemId),
    Trait(ItemId),
    Implementation(ImplId),
}

/// Pure logic uses the relation supplied by PartialEq's model bound.
/// The executable comparison methods are needed only in runtime code.
pub(crate) fn logical_bound(resolved: &Resolved, checked: &Checked, id: ItemId) -> ItemId {
    let w = &resolved.world;
    if w.is_model_relation(id) || w.is_lang(id, "cmp.eq") {
        return w.lang_item("logic.partial_equiv").unwrap_or(id);
    }
    if !w.is_lang(id, "cmp.partial_eq") {
        return id;
    }
    let Some(relation) = w.lang_item("logic.partial_equiv") else {
        return id;
    };
    let types = &checked.sigs.interner;
    let Some(decl) = checked.sigs.traits.get(&id) else {
        return id;
    };
    for bound in &decl.bounds {
        if bound.interface == relation
            && let proverb_types::Kind::Associated(owner, _, args) =
                types.global_kind(bound.receiver)
            && Some(owner) == checked.sigs.model_trait
            && let [receiver] = types.global_list(args)
            && types.global_kind(*receiver) == proverb_types::Kind::Param(0)
        {
            return relation;
        }
    }
    id
}

pub(crate) fn select(resolved: &Resolved, checked: &Checked) -> Selection {
    let sigs = &checked.sigs;
    let mut selected = Selection {
        functions: vec![false; sigs.fns.len()],
        types: HashSet::new(),
        traits: HashSet::new(),
        implementations: HashSet::new(),
        logical_traits: HashSet::new(),
        logical_props: HashSet::new(),
        opaque_representations: HashSet::new(),
    };
    if resolved.world.std.is_none() {
        return selected;
    }
    let w = &resolved.world;
    let opaque_assets: Vec<_> = sigs
        .adts
        .iter()
        .filter_map(|(&id, adt)| {
            if !w.in_std(w.item(id).module) {
                return None;
            }
            match crate::logic::opaque_type(resolved, sigs, adt) {
                Some(crate::logic::OpaqueType::Asset(_)) => Some((id, adt)),
                _ => None,
            }
        })
        .collect();
    let mut observe = |file: FileId, def: Def, out: &mut Vec<Dependency>| match def {
        Def::Item(id) | Def::Variant(id, _) if w.in_std(w.item(id).module) => {
            let first_use = match w.item(id).kind {
                ItemKind::Interface => {
                    out.push(Dependency::Trait(id));
                    false
                }
                ItemKind::Prop => selected.logical_props.insert(id),
                ItemKind::Struct | ItemKind::Enum | ItemKind::Union => selected.types.insert(id),
                _ => false,
            };
            if first_use {
                out.push(Dependency::TypeDeclaration(id));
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
    let relation = w.lang_item("logic.partial_equiv");
    let is_relation_impl = |imp: &proverb_types::items::ImplSig| matches!(imp.interface, Some((Def::Item(tr), _)) if Some(tr) == relation);
    let logical_impls: HashSet<_> = sigs
        .impls
        .iter()
        .filter(|imp| is_relation_impl(imp))
        .map(|imp| (imp.file, imp.node))
        .collect();
    let mut pending = Vec::new();
    for (i, file) in w.files.iter().enumerate() {
        if w.in_std(file.module) {
            continue;
        }
        let mut uses = resolved.files[i].uses.iter().peekable();
        for n in file.parsed.tree.root().children() {
            while let Some(use_) = uses.next_if(|u| u.at < n.end_index()) {
                if n.kind() != K::UseItem {
                    let mut def = use_.def;
                    if (n.kind() == K::FnItem && n.child(K::Logic).is_some()
                        || n.kind() == K::ImplItem
                            && logical_impls.contains(&(FileId(i as u32), n.index())))
                        && let Def::Item(id) = def
                    {
                        def = Def::Item(logical_bound(resolved, checked, id));
                    }
                    observe(FileId(i as u32), def, &mut pending);
                }
            }
        }
    }
    let body_dependencies = |body: &proverb_types::Body, pending: &mut Vec<Dependency>| {
        pending.extend(
            body.implementations
                .iter()
                .copied()
                .map(Dependency::Implementation),
        );
        for call in body.calls.values() {
            let f = &sigs.fns[call.function.0 as usize];
            if !w.in_std(w.file(f.file).module) {
                continue;
            }
            if let Some(interface) = f.trait_owner {
                pending.push(Dependency::Trait(interface));
            }
            if let Some(owner) = f.owner {
                if sigs.impls[owner.0 as usize].interface.is_some() {
                    pending.push(Dependency::Implementation(owner));
                } else {
                    pending.push(Dependency::Function(call.function));
                }
            }
        }
    };
    // An operator can select a library relation without any import.
    // Pure logical code needs only the model witnesses, not the runtime
    // comparison implementations used to establish their bounds.
    if let Some(relation) = relation {
        for (i, body) in checked.logical.iter().enumerate() {
            let Some(body) = body else { continue };
            if !w.in_std(w.file(sigs.fns[i].file).module) {
                for &id in &body.implementations {
                    if is_relation_impl(&sigs.impls[id.0 as usize]) {
                        pending.push(Dependency::Trait(relation));
                        pending.push(Dependency::Implementation(id));
                    }
                }
            }
        }
    }
    for (i, body) in checked.bodies.iter().enumerate() {
        if !w.in_std(w.file(sigs.fns[i].file).module)
            && let Some(body) = body
        {
            body_dependencies(body, &mut pending);
        }
    }
    for (i, implementation) in sigs.impls.iter().enumerate() {
        if implementation.interface.is_some() && !w.in_std(w.file(implementation.file).module) {
            pending.push(Dependency::Implementation(ImplId(i as u32)));
        }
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
            Dependency::Implementation(id) => {
                let implementation = &sigs.impls[id.0 as usize];
                let file = w.file(implementation.file);
                // Scalar witnesses are constructed directly from Core Eq in
                // logic::traits. They have no nominal source receiver.
                if is_relation_impl(implementation)
                    && matches!(
                        sigs.interner.global_kind(implementation.self_ty),
                        proverb_types::Kind::Nat
                            | proverb_types::Kind::LogicInt
                            | proverb_types::Kind::Bool
                    )
                {
                    pending.push(Dependency::Trait(relation.unwrap()));
                    continue;
                }
                if !selected.implementations.insert(id) {
                    continue;
                }
                // Core checks every emitted implementation's header. If this
                // lookup is outside the source query fragment, Core must still
                // derive the header's prerequisites from the emitted program.
                if let Ok(dependencies) =
                    proverb_types::implementation_dependencies(resolved, sigs, id)
                {
                    pending.extend(dependencies.into_iter().map(Dependency::Implementation));
                }
                if !w.in_std(file.module) {
                    continue;
                }
                pending.extend(
                    implementation
                        .methods
                        .iter()
                        .copied()
                        .map(Dependency::Function),
                );
                (
                    implementation.file,
                    file.parsed.tree.node(implementation.node),
                )
            }
            Dependency::Trait(id) => {
                if w.is_model_relation(id) {
                    selected.logical_traits.insert(id);
                    selected
                        .logical_traits
                        .insert(logical_bound(resolved, checked, id));
                    continue;
                }
                if w.is_std_item(id, "perm", "Fungible") && selected.logical_traits.insert(id) {
                    // Unit is a built-in instance, including in pure logical
                    // bodies that have no ordinary method call metadata.
                    pending.extend(sigs.impls.iter().enumerate().filter_map(|(index, implementation)| {
                        let unit_receiver = matches!(
                            sigs.interner.global_kind(implementation.self_ty),
                            proverb_types::Kind::Tuple(items) if sigs.interner.global_list(items).is_empty()
                        );
                        (unit_receiver
                            && w.in_std(w.file(implementation.file).module)
                            && matches!(implementation.interface, Some((Def::Item(owner), _)) if owner == id))
                            .then_some(Dependency::Implementation(ImplId(index as u32)))
                    }));
                }
                if w.is_std_item(id, "perm", "Charter") {
                    if !selected.logical_traits.insert(id) {
                        continue;
                    }
                    // Pure logical calls use the proof environment. Ordinary
                    // and permission-step instances need the trait in Core to
                    // check their generic bounds.
                    if !sigs.fns.iter().any(|f| {
                        (!f.logic || f.permission_step)
                            && f.bounds.iter().any(|bound| bound.interface == id)
                    }) && !sigs.adts.iter().any(|(item, declaration)| {
                        declaration.bounds.iter().any(|bound| bound.interface == id)
                            && sigs.erased_permission_head(resolved, *item)
                    }) {
                        continue;
                    }
                }
                if !selected.traits.insert(id) {
                    continue;
                }
                if let Some(tr) = sigs.traits.get(&id) {
                    pending.extend(tr.methods.iter().copied().map(Dependency::Function));
                }
                let item = w.item(id);
                (item.file, w.file(item.file).parsed.tree.node(item.node))
            }
            Dependency::TypeDeclaration(id) => {
                if opaque_assets.iter().any(|(opaque, _)| *opaque == id) {
                    continue;
                }
                // Typed deed contracts can depend on a concrete charter
                // through their carrier type even without an ordinary method
                // call that records the implementation in Body.
                let implementations = sigs.impls_of.get(&id).map_or(&[][..], Vec::as_slice);
                let mut checked_law = false;
                for &implementation in implementations {
                    if matches!(sigs.impls[implementation.0 as usize].interface,
                        Some((Def::Item(interface), _))
                            if w.is_std_item(interface, "perm", "Charter")
                                || w.is_std_item(interface, "perm", "Fungible")
                                    && sigs.erased_permission_record(resolved, id))
                    {
                        pending.push(Dependency::Implementation(implementation));
                        checked_law = true;
                    }
                }
                if checked_law {
                    // Pure logical bodies defer member resolution to
                    // elaboration. Keep the carrier's inherent proof helpers
                    // with its laws so their declarations can be resolved.
                    for &implementation in implementations {
                        let implementation = &sigs.impls[implementation.0 as usize];
                        if implementation.interface.is_none() {
                            pending.extend(implementation.methods.iter().copied().filter_map(
                                |id| {
                                    sigs.fns[id.0 as usize]
                                        .logic
                                        .then_some(Dependency::Function(id))
                                },
                            ));
                        }
                    }
                }
                let item = w.item(id);
                (item.file, w.file(item.file).parsed.tree.node(item.node))
            }
            Dependency::OpaqueRepresentation(id) => {
                let item = w.item(id);
                (item.file, w.file(item.file).parsed.tree.node(item.node))
            }
            Dependency::Function(id) => {
                let f = &sigs.fns[id.0 as usize];
                let file = w.file(f.file);
                if selected.functions[id.0 as usize]
                    || !w.in_std(file.module)
                    || Some(id) == runtime_assert
                {
                    continue;
                }
                let declaration = file.parsed.tree.node(f.node);
                if declaration.child(K::Extern).is_some()
                    || declaration
                        .child(K::Block)
                        .is_none_or(proverb_resolve::to_come)
                        && f.trait_owner.is_none()
                        && !f
                            .owner
                            .is_some_and(|owner| selected.implementations.contains(&owner))
                        && declaration.child(K::TrustedNote).is_none()
                {
                    continue;
                }
                selected.functions[id.0 as usize] = true;
                if let Some(body) = &checked.bodies[id.0 as usize] {
                    body_dependencies(body, &mut pending);
                }
                (f.file, declaration)
            }
        };
        let file = w.file(file_id);
        for &(id, adt) in &opaque_assets {
            let field = &adt.fields[0];
            if !selected.opaque_representations.contains(&id)
                && w.visibility_permits(field.vis, adt.file, file_id)
                && uses_private_field(declaration, &file.text, &field.name)
            {
                observe(file_id, Def::Item(id), &mut pending);
                selected.opaque_representations.insert(id);
                pending.push(Dependency::OpaqueRepresentation(id));
            }
        }
        let uses = &resolved.files[file_id.0 as usize].uses;
        let start = uses.partition_point(|u| u.at < declaration.index());
        for use_ in uses[start..]
            .iter()
            .take_while(|u| u.at < declaration.end_index())
        {
            let def = match use_.def {
                Def::Item(id) if logical_impls.contains(&(file_id, declaration.index())) => {
                    Def::Item(logical_bound(resolved, checked, id))
                }
                def => def,
            };
            observe(file_id, def, &mut pending);
        }
    }
    selected
}

fn uses_private_field(node: Node<'_>, text: &str, field: &str) -> bool {
    let label = match node.kind() {
        K::FieldInit => node.child(K::Ident),
        K::FieldExpr => node
            .children()
            .skip_while(|part| part.kind() != K::Dot)
            .find(|part| part.kind() == K::Ident),
        _ => None,
    };
    label.is_some_and(|name| name.text(text) == field)
        || node
            .children()
            .filter(|part| !part.is_token())
            .any(|part| uses_private_field(part, text, field))
}

#[cfg(test)]
mod tests {
    use super::logical_bound;
    use proverb_resolve::{PackageSource, resolve};

    #[test]
    fn logical_comparison_bounds_use_the_marked_interfaces() {
        let library = PackageSource {
            name: "std".into(),
            standard: true,
            shown_under: String::new(),
            files: vec![
                ("marker/mod.prvb".into(), String::new()),
                (
                    "logical/mod.prvb".into(),
                    r#"
                    #[attr(Lang { item: "model" })]
                    pub trait Model { type M; }
                    #[attr(Lang { item: "logic.partial_equiv" })]
                    pub trait Related: Logical {}
                "#
                    .into(),
                ),
                (
                    "cmp/cmp.prvb".into(),
                    r#"
                    use std::logical::{ModelOf, Related};
                    #[attr(Lang { item: "cmp.partial_eq" })]
                    pub trait Same: Model where ModelOf<Self>: Related {}
                    #[attr(Lang { item: "cmp.eq" })]
                    pub trait Total: Same {}
                    pub trait Eq {}
                "#
                    .into(),
                ),
            ],
        };
        let resolved = resolve(vec![library]);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let world = &resolved.world;
        let related = world.lang_item("logic.partial_equiv").unwrap();
        for name in ["cmp.partial_eq", "cmp.eq"] {
            let id = world.lang_item(name).unwrap();
            assert_eq!(logical_bound(&resolved, &checked, id), related, "{name}");
        }
        let ordinary = checked
            .sigs
            .traits
            .keys()
            .copied()
            .find(|&id| world.item(id).name == "Eq")
            .unwrap();
        assert_eq!(logical_bound(&resolved, &checked, ordinary), ordinary);
    }
}

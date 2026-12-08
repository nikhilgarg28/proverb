//! Checked source contracts for whole nominal permission records.
use super::*;
use proverb_core::generics::matching::match_receiver;
use proverb_resolve::ItemId;

/// Find the concrete permission law for this exact application. The law's
/// signature and body are checked by the resource helper pipeline. This
/// query admits only the Resource prerequisites checked by the layout.
pub(super) fn require_fungible(
    cx: &Context<'_>,
    item: ItemId,
    source_ty: proverb_types::Ty,
    actual: &Ty,
    at: Node<'_>,
) -> Result<()> {
    let registered = cx.checked.sigs.impls_of.get(&item).into_iter().flatten();
    let mut matching = registered.filter(|id| {
        let implementation = &cx.checked.sigs.impls[id.0 as usize];
        matches!(implementation.interface, Some((Def::Item(interface), _))
            if cx.resolved.world.is_std_item(interface, "perm", "Fungible"))
            && applicable_law(cx, implementation, source_ty, actual)
    });
    if matching.next().is_some() && matching.next().is_none() {
        return Ok(());
    }
    Err(Box::new(
        Diagnostic::new(
            proverb_types::codes::MISMATCH,
            "this permission needs a checked Fungible implementation",
            at.span(),
            "the contract entry must have a fungible type",
        )
        .help("provide the declared equality law or use an ordinary parameter"),
    ))
}

fn applicable_law(
    cx: &Context<'_>,
    implementation: &proverb_types::items::ImplSig,
    source_ty: proverb_types::Ty,
    actual: &Ty,
) -> bool {
    if cx
        .resolved
        .world
        .file(implementation.file)
        .parsed
        .tree
        .node(implementation.node)
        .child(K::WhereClause)
        .is_some()
    {
        return false;
    }
    let Some((law_id, law)) = implementation.methods.iter().find_map(|id| {
        let law = &cx.checked.sigs.fns[id.0 as usize];
        concrete_fungible_law(cx.resolved, cx.checked, law).then_some((*id, law))
    }) else {
        return false;
    };
    if !cx.names.token_steps.contains(&law_id.0) {
        return false;
    }
    let Some((head, parameters, indices)) = law_pattern(cx, implementation, law) else {
        return false;
    };
    let Some(matched) = match_receiver(&head, actual, &parameters, &indices) else {
        return false;
    };
    if !matched.constraints.is_empty()
        || matched.substitution.types.len() != parameters.len()
        || matched.substitution.indices.len() != indices.len()
        || !has_classes(cx, source_ty, actual, &parameters, &matched.substitution)
    {
        return false;
    }
    let Ty::Apply(_, arguments, _) = head else {
        return false;
    };
    implementation.bounds.iter().all(|bound| {
        bound.arguments.is_empty()
            && cx
                .resolved
                .world
                .is_std_item(bound.interface, "perm", "Resource")
            && matches!(cx.checked.sigs.interner.global_kind(bound.receiver), Kind::Param(position)
                if implementation.generics.get(position as usize).is_some_and(|p|
                    arguments.contains(&Ty::Param(p.name.clone()))))
    })
}

fn has_classes(
    cx: &Context<'_>,
    source_ty: proverb_types::Ty,
    actual: &Ty,
    parameters: &[proverb_core::TypeParameter],
    substitution: &Substitution,
) -> bool {
    let mut required = parameters.iter().filter(|p| p.copy || p.discard);
    if required.clone().next().is_none() {
        return true;
    }
    let global = &cx.checked.sigs.interner;
    let (Kind::Adt(_, arguments), Ty::Apply(_, ordinary, _), Some(scope)) =
        (global.global_kind(source_ty), actual, cx.scope())
    else {
        return false;
    };
    let candidates = ordinary.iter().zip(global.global_list(arguments));
    let store = proverb_types::ty::Types::new(global);
    required.all(|parameter| {
        let Some(chosen) = substitution.types.get(&parameter.name) else {
            return false;
        };
        let Some((_, &source)) = candidates.clone().find(|(core, _)| *core == chosen) else {
            return false;
        };
        let classes = match global.global_kind(source) {
            Kind::Param(position) => scope
                .generics
                .get(position as usize)
                .map(|declared| (declared.copy, !declared.maybe_linear)),
            Kind::Adt(item, arguments) if global.global_list(arguments).is_empty() => cx
                .checked
                .sigs
                .adts
                .get(&item)
                .map(|declared| (declared.copy, !declared.not_discard)),
            _ => {
                proverb_types::class_evidence(cx.resolved, &cx.checked.sigs, &store, scope, source)
                    .ok()
            }
        };
        classes.is_some_and(|(copy, discard)| {
            (!parameter.copy || copy) && (!parameter.discard || discard)
        })
    })
}

fn law_pattern(
    cx: &Context<'_>,
    implementation: &proverb_types::items::ImplSig,
    law: &FnSig,
) -> Option<(Ty, Vec<proverb_core::TypeParameter>, Vec<String>)> {
    let global = &cx.checked.sigs.interner;
    let Kind::Adt(item, arguments) = global.global_kind(implementation.self_ty) else {
        return None;
    };
    let types = crate::lower::Types {
        sigs: &cx.checked.sigs,
        names: cx.names,
        local: None,
        parameters: &implementation.generics,
        never_type_used: &cx.names.never_type_used,
    };
    let ordinary = global
        .global_list(arguments)
        .iter()
        .map(|argument| types.core_ty(*argument))
        .collect::<Option<Vec<_>>>()?;
    let (file, receiver) = implementing_type(cx.resolved, cx.checked, law);
    let indices = receiver
        .child(K::ValueArgs)
        .into_iter()
        .flat_map(children)
        .map(|value| {
            let name = one(value).ok()?.child(K::Ident)?;
            let Def::Local(local) = resolved_at(cx.resolved, file, name.index())? else {
                return None;
            };
            let parameter = implementation.generics.iter().find(|parameter| {
                parameter.decl == local.decl && parameter.kind == GenericKind::Logical
            })?;
            Some(parameter.name.clone())
        })
        .collect::<Option<Vec<_>>>()?;
    let logical = indices
        .iter()
        .cloned()
        .map(proverb_core::Term::Var)
        .collect();
    let declared = implementation
        .generics
        .iter()
        .filter(|p| p.kind == GenericKind::Logical)
        .map(|p| p.name.clone())
        .collect();
    Some((
        Ty::Apply(cx.names.items[&item].clone(), ordinary, logical),
        crate::generic_parameters(&implementation.generics),
        declared,
    ))
}

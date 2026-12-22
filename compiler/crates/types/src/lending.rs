//! Resolve the derived accessors of explicit lending scopes.
use crate::items::{FnId, Mode, Sigs};
use crate::ty::{Kind, Ty};
use proverb_resolve::{Def, ItemId, Resolved};

/// A derived accessor and its Scope implementation. The two binders of
/// the implementation are the fresh index and the original place type.
#[derive(Clone, Copy)]
pub(crate) struct Protocol {
    pub accessor: FnId,
    pub mode: Mode,
    pub key: ItemId,
    pub inside_ty: Ty,
    pub token: ItemId,
}

pub(crate) fn derived(reader: &crate::items::Reader<'_>, id: ItemId) -> bool {
    reader.is_lang(id, "lend") || reader.is_lang(id, "lend_mut")
}

/// Follow the accessor result to the unique canonical Scope implementation.
/// Never infer a protocol from a method's spelling or a handle's name.
pub(crate) fn protocol(resolved: &Resolved, sigs: &Sigs, lang: &str) -> Option<Protocol> {
    let world = &resolved.world;
    let tr = sigs.traits.get(&world.lang_item(lang)?)?;
    let [accessor] = tr.methods.as_slice() else {
        return None;
    };
    let method = &sigs.fns[accessor.0 as usize];
    let mode = method.receiver?.0;
    let kind = |ty: Ty| sigs.interner.global_kind(ty);
    let Kind::Adt(scope, args) = kind(method.ret) else {
        return None;
    };
    if mode == Mode::Val
        || method.ret_mode != mode
        || !matches!(sigs.interner.global_list(args), [t] if matches!(kind(*t),Kind::Param(0)))
    {
        return None;
    }
    let family = world.lang_item("scope")?;
    let mut candidates = sigs
        .impls_of
        .get(&scope)?
        .iter()
        .map(|i| &sigs.impls[i.0 as usize])
        .filter(|i| matches!(&i.interface,Some((Def::Item(id),_)) if *id == family));
    let imp = candidates.next()?;
    if candidates.next().is_some() || imp.generics.len() != 2 {
        return None;
    }
    let key = imp.generics[0].opaque_index?;
    // The scoped key and the lent type must come from the very binders
    // used in the associated types, including in a specialized impl.
    let Kind::Adt(id, args) = kind(imp.self_ty) else {
        return None;
    };
    if id != scope
        || !matches!(sigs.interner.global_list(args), [t] if matches!(kind(*t), Kind::Param(1)))
        || !matches!(imp.interface_indices.as_slice(), [k] if matches!(kind(*k), Kind::Param(0)))
    {
        return None;
    }
    let output = |name| {
        let Kind::Adt(id, list) = kind(imp.associated_value(name)?) else {
            return None;
        };
        Some((id, sigs.interner.global_list(list)))
    };
    let (_, fields) = output("Inside")?;
    let (token, pins) = output("Token")?;
    if output("Key")?.0 != key
        || !matches!(fields, [k,t] if matches!(kind(*k),Kind::Param(0)) && matches!(kind(*t),Kind::Param(1)))
        || !matches!(pins,[k] if matches!(kind(*k),Kind::Param(0)))
    {
        return None;
    }
    Some(Protocol {
        accessor: *accessor,
        mode,
        key,
        inside_ty: imp.associated_value("Inside")?,
        token,
    })
}

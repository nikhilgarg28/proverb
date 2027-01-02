//! Shared statics (`static.shared`): which statics are, and what the type of
//! one may reach (`static.shared.class`).

use crate::items::{FnId, FnSig, Reader, Sigs};
use crate::ty::{Kind, Std, Store, Ty, Types};
use proverb_resolve::{ItemId, ItemKind};
use proverb_syntax::Kind as K;

/// std's function that the use of a shared static's name calls
/// (`static.shared`): it lends the static with `&` and needs `&Globals`.
pub(crate) const SHARED: &str = "mem.static_shared";

/// How many types a question goes through. A type that leads to more names
/// itself with arguments that grow.
const MOST: usize = 4096;

/// Which parts of a type a question follows.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Parts {
    /// what lies in a value of it
    Inside,
    /// also what it leads to, and what a permission is over
    Reached,
}

/// Whether the static `id` is a shared static, one whose type holds a cell.
pub(crate) fn is_shared(reader: &Reader<'_>, sigs: &Sigs, scope: &FnSig, id: ItemId) -> bool {
    let item = reader.item(id);
    if item.kind != ItemKind::Static || (reader.node(item.file, item.node).child(K::Mut)).is_some()
    {
        return false;
    }
    let Some(&ty) = sigs.values.get(&id) else {
        return false;
    };
    let content = reader.std().lang_item("cell.content");
    let holds = |id| Some(id) == content;
    find(reader, sigs, scope, ty, Parts::Inside, holds).is_some()
}

/// The root permission that a value of type `ty` reaches, if it does.
pub(crate) fn reached_root(
    reader: &Reader<'_>,
    sigs: &Sigs,
    scope: &FnSig,
    ty: Ty,
) -> Option<ItemId> {
    let roots = crate::births::ROOTS.map(|lang| reader.std().lang_item(lang));
    let root = |id| roots.contains(&Some(id));
    find(reader, sigs, scope, ty, Parts::Reached, root)
}

/// The function that the use of a shared static's name calls.
pub(crate) fn lends(reader: &Reader<'_>, sigs: &Sigs) -> Option<FnId> {
    let id = reader.std().lang_item(SHARED)?;
    sigs.fn_of_item.get(&id).copied()
}

/// The first declaration among the parts of `ty` that is `wanted`.
fn find(
    reader: &Reader<'_>,
    sigs: &Sigs,
    scope: &FnSig,
    ty: Ty,
    parts: Parts,
    wanted: impl Fn(ItemId) -> bool,
) -> Option<ItemId> {
    let store = &mut Types::new(&sigs.interner);
    let mut found = vec![ty];
    let mut at = 0;
    while let Some(&ty) = found.get(at).filter(|_| at < MOST) {
        at += 1;
        let list = |store: &Types<'_>, l| (0..store.len(l)).map(|i| store.at(l, i)).collect();
        let next: Vec<Ty> = match store.kind(ty) {
            Kind::Tuple(l) => list(store, l),
            Kind::Array(elem, _) | Kind::Slice(elem) => vec![elem],
            Kind::Std(Std::Ptr | Std::Static, l) if parts == Parts::Reached => list(store, l),
            Kind::Associated(..) => crate::queries::normalize(reader, sigs, store, scope, ty)
                .into_iter()
                .collect(),
            Kind::Adt(id, _) if wanted(id) => return Some(id),
            Kind::Adt(id, args) => {
                let adt = sigs.adts.get(&id)?;
                // a logical value is about others, and holds none
                if adt.logical && !adt.phantom {
                    continue;
                }
                let args: Vec<Ty> = list(store, args);
                let fields = adt.fields.iter().filter(|f| !f.logical).map(|f| f.ty);
                let payloads = adt.variants.iter().flat_map(|v| v.payload.iter().copied());
                let mut next: Vec<Ty> = (fields.chain(payloads))
                    .map(|t| store.subst(t, &args))
                    .collect();
                // a permission is over its type arguments (`types.owner`)
                if adt.phantom && parts == Parts::Reached {
                    next.extend(args);
                }
                next
            }
            _ => continue,
        };
        for t in next {
            if !found.contains(&t) {
                found.push(t);
            }
        }
    }
    None
}

/// An existing literal initializer of a mutable static needs no run.
pub(crate) fn made(reader: &Reader<'_>, sigs: &Sigs, id: ItemId) -> bool {
    let item = reader.item(id);
    let Some(ty) = sigs.declared(reader, id) else {
        return false;
    };
    is_shared(reader, sigs, &crate::check::item_scope(item, ty), id)
        || (reader.node(item.file, item.node).child(K::Mut).is_some()
            && crate::constants::item_value(reader, sigs, id).is_err())
}

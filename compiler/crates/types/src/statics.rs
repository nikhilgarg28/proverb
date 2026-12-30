//! Shared statics (`static.shared`): which ones there are, and what an
//! implementation of `Global` has to be.

use crate::check::item_scope;
use crate::codes;
use crate::items::{GLOBAL, ImplSig, Reader, STATIC_MUT, SharedStatic, Sigs};
use crate::ty::{FastMap, Interner, Kind, Store, Types, import_type};
use proverb_resolve::{Def, FileId, ItemId, ItemKind};
use proverb_syntax::{Diagnostic, Kind as K};

/// Find the statics whose type implements `Global`, and what the
/// implementation says of their storage (`static.shared`).
pub(crate) fn find(reader: &Reader<'_>, sigs: &mut Sigs) {
    let world = &reader.resolved().world;
    // those of an earlier version of the session's files
    let known = sigs.shared.unrecorded().keys().copied();
    let old: Vec<_> = known
        .filter(|&id| {
            world
                .items
                .get(id.0 as usize)
                .is_none_or(|item| !sigs.done(item.file))
        })
        .collect();
    for id in old {
        sigs.shared.remove(&id);
    }
    let (Some(global), Some(handle)) = (world.lang_item(GLOBAL), world.lang_item(STATIC_MUT))
    else {
        return;
    };
    let Some(tr) = sigs.traits.get(&global) else {
        return;
    };
    let member = |name: &str| Some(tr.associated.iter().find(|a| a.name == name)?.token);
    let (Some(start), Some(storage)) = (member("Start"), member("Storage")) else {
        return;
    };
    let mut statics: Vec<_> = (sigs.values.unrecorded().iter())
        .filter(|&(&id, &ty)| {
            let item = world.item(id);
            item.kind == ItemKind::Static
                && !sigs.done(item.file)
                && matches!(sigs.interner.global_kind(ty), Kind::Adt(..))
                && reader.node(item.file, item.node).child(K::Mut).is_none()
        })
        .map(|(&id, &ty)| (id, ty))
        .collect();
    statics.sort_by_key(|(id, _)| id.0);
    for (id, ty) in statics {
        let mut found = Interner::default();
        let types = {
            let mut store = Types::new(&sigs.interner);
            let scope = item_scope(world.item(id), ty);
            [start, storage].map(|token| {
                let (args, none) = (store.mk_list(&[ty]), store.mk_list(&[]));
                let asked = store.mk(Kind::Associated(global, token, args, none));
                let named =
                    crate::queries::normalize(reader, sigs, &mut store, &scope, asked).ok()?;
                (!matches!(
                    store.kind(named),
                    Kind::Associated(..) | Kind::Error | Kind::Unknown
                ))
                .then(|| import_type(&mut found, store.view(), named, &mut FastMap::default()))
            })
        };
        let [Some(start), Some(storage)] = types else {
            continue;
        };
        let mut memo = FastMap::default();
        let mut import = |t| sigs.interner.import(&found, t, &mut memo);
        let (start, storage) = (import(start), import(storage));
        let args = sigs.interner.mk_list(&[storage]);
        let place = sigs.interner.mk(Kind::Adt(handle, args));
        let shared = SharedStatic {
            start,
            storage,
            place,
        };
        sigs.shared.insert(id, shared);
    }
}

/// An implementation of `Global` keeps its value in a `Stored` of its
/// `Start`, and outside std it is `trusted` (`static.shared`).
pub(crate) fn check(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let world = &reader.resolved().world;
    let (Some(global), Some(stored)) = (world.lang_item(GLOBAL), world.lang_item("mem.stored"))
    else {
        return vec![];
    };
    let mut out = Vec::new();
    for i in sigs.pending_impls() {
        let imp = &sigs.impls[i];
        if !matches!(&imp.interface, Some((Def::Item(id), _)) if *id == global) {
            continue;
        }
        let span = crate::founded::header(reader, imp.file, imp.node);
        if !kept(sigs, imp, stored) {
            let d = Diagnostic::new(
                codes::GLOBAL_IMPL,
                "the `Storage` of a `Global` is a `Stored<Self::Start, T>`",
                span,
                "another type is given here",
            )
            .note("the value written after `=` lies at its start");
            out.push((imp.file, d));
        }
        let trusted = imp.methods.iter().any(|f| {
            let f = &sigs.fns[f.0 as usize];
            reader.node(f.file, f.node).child(K::TrustedNote).is_some()
        });
        if !trusted && !world.in_std(world.file(imp.file).module) {
            let d = Diagnostic::new(
                codes::GLOBAL_IMPL,
                "nothing vouches for this implementation of `Global`",
                span,
                "its `at` is not `trusted`",
            )
            .note("the compiler relies on it that the handle is all that reaches the storage, that two handles made from one place are the same, and that zero bytes are a good `state`")
            .help("write `trusted \"..\"` with the reason before `fn at`");
            out.push((imp.file, d));
        }
    }
    out
}

/// Whether the `Storage` of `imp` is a `Stored` of its `Start`.
fn kept(sigs: &Sigs, imp: &ImplSig, stored: ItemId) -> bool {
    let types = &sigs.interner;
    let (Some(start), Some(storage)) = (
        imp.associated_value("Start"),
        imp.associated_value("Storage"),
    ) else {
        // one that is missing is reported as that
        return true;
    };
    match types.global_kind(storage) {
        Kind::Adt(id, args) => id == stored && types.at(args, 0) == start,
        Kind::Error => true,
        _ => false,
    }
}

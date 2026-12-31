//! Shared statics (`static.shared`): which ones there are, and what an
//! implementation of `Global` has to be.

use crate::check::item_scope;
use crate::codes;
use crate::items::{
    AdtKind, FnSig, GLOBAL, ImplSig, Reader, STATIC_SHARED, SharedParts, SharedStatic, Sigs,
};
use crate::ty::{FastMap, Interner, Kind, Store, Ty, Types, import_type};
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
    let (Some(global), Some(shared)) = (world.lang_item(GLOBAL), world.lang_item(STATIC_SHARED))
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
                && matches!(
                    sigs.interner.global_kind(ty),
                    Kind::Adt(..) | Kind::Tuple(_) | Kind::Array(..)
                )
                && reader.node(item.file, item.node).child(K::Mut).is_none()
        })
        .map(|(&id, &ty)| (id, ty))
        .collect();
    statics.sort_by_key(|(id, _)| id.0);
    for (id, ty) in statics {
        let mut found = Interner::default();
        let of = {
            let mut store = Types::new(&sigs.interner);
            let mut finder = Finder {
                reader,
                sigs,
                scope: item_scope(world.item(id), ty),
                global,
                shared,
                members: [start, storage],
                left: MOST,
            };
            let of = finder.find(&mut store, ty);
            let mut memo = FastMap::default();
            of.map(|of| of.with_types(&mut |t| import_type(&mut found, store.view(), t, &mut memo)))
        };
        let Some(of) = of else {
            continue;
        };
        let mut memo = FastMap::default();
        let of = of.with_types(&mut |t| sigs.interner.import(&found, t, &mut memo));
        sigs.shared.insert(id, of);
    }
}

/// How many parts the type of a static may be made of. One that has more
/// names itself with arguments that grow, and has no size.
const MOST: usize = 4096;

struct Finder<'a, 'r> {
    reader: &'a Reader<'r>,
    sigs: &'a Sigs,
    scope: FnSig,
    global: ItemId,
    shared: ItemId,
    /// `Start` and `Storage`
    members: [u32; 2],
    left: usize,
}

impl Finder<'_, '_> {
    /// What a static of type `ty` is, if `ty` implements `Global` or has
    /// parts, all of which do.
    fn find(&mut self, types: &mut Types<'_>, ty: Ty) -> Option<SharedStatic> {
        self.left = self.left.checked_sub(1)?;
        let (names, parts, item): (Vec<String>, Vec<Ty>, _) = match types.kind(ty) {
            Kind::Adt(id, args) => {
                if let Some(one) = self.one(types, ty) {
                    return Some(one);
                }
                let adt = self.sigs.adts.get(&id)?;
                if adt.kind != AdtKind::Struct || adt.fields.iter().any(|f| f.logical) {
                    return None;
                }
                let args: Vec<Ty> = (0..types.len(args)).map(|i| types.at(args, i)).collect();
                let fields =
                    (adt.fields.iter()).map(|f| (f.name.clone(), types.subst(f.ty, &args)));
                let (names, parts) = fields.unzip();
                (names, parts, Some(id))
            }
            Kind::Tuple(l) => {
                let parts: Vec<Ty> = (0..types.len(l)).map(|i| types.at(l, i)).collect();
                (
                    (0..parts.len()).map(|i| i.to_string()).collect(),
                    parts,
                    None,
                )
            }
            Kind::Array(elem, len) => {
                let part = self.find(types, elem)?;
                return Some(SharedStatic {
                    place: types.mk(Kind::Array(part.place, len)),
                    handle: ty,
                    of: SharedParts::Elements(Box::new(part)),
                });
            }
            _ => return None,
        };
        if parts.is_empty() {
            return None;
        }
        let parts = (names.into_iter().zip(parts))
            .map(|(name, ty)| Some((name, self.find(types, ty)?)))
            .collect::<Option<Vec<_>>>()?;
        let places: Vec<Ty> = parts.iter().map(|(_, p)| p.place).collect();
        let places = types.mk_list(&places);
        Some(SharedStatic {
            place: types.mk(Kind::Tuple(places)),
            handle: ty,
            of: SharedParts::Fields(item, parts),
        })
    }

    /// The same for a type with an implementation of its own.
    fn one(&mut self, types: &mut Types<'_>, ty: Ty) -> Option<SharedStatic> {
        let [start, storage] = self.members.map(|token| {
            let (args, none) = (types.mk_list(&[ty]), types.mk_list(&[]));
            let asked = types.mk(Kind::Associated(self.global, token, args, none));
            let named =
                crate::queries::normalize(self.reader, self.sigs, types, &self.scope, asked)
                    .ok()?;
            (!matches!(
                types.kind(named),
                Kind::Associated(..) | Kind::Error | Kind::Unknown
            ))
            .then_some(named)
        });
        let (start, storage) = (start?, storage?);
        let none = &[];
        let met =
            crate::founded::projection_evidence(self.sigs, types, None, none, self.global, &[ty])?;
        let args = types.mk_list(&[storage]);
        Some(SharedStatic {
            place: types.mk(Kind::Adt(self.shared, args)),
            handle: ty,
            of: SharedParts::One {
                met,
                start,
                storage,
            },
        })
    }
}

impl SharedStatic {
    fn with_types(self, each: &mut impl FnMut(Ty) -> Ty) -> Self {
        SharedStatic {
            place: each(self.place),
            handle: each(self.handle),
            of: match self.of {
                SharedParts::One {
                    met,
                    start,
                    storage,
                } => SharedParts::One {
                    met: (met.map_types(&mut |t| Some(each(t)))).expect("every type is mapped"),
                    start: each(start),
                    storage: each(storage),
                },
                SharedParts::Fields(id, parts) => SharedParts::Fields(
                    id,
                    (parts.into_iter())
                        .map(|(name, p)| (name, p.with_types(each)))
                        .collect(),
                ),
                SharedParts::Elements(part) => {
                    SharedParts::Elements(Box::new(part.with_types(each)))
                }
            },
        }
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

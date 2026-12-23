//! What a trusted declaration without a body may bring into a program, and
//! what it must say of the memory it takes back (`env.birth`, `env.fresh`).
//!
//! Such a declaration states what a function the checker never reads does.
//! Private fields keep a permission's meaning with the module that declares
//! it, so only that module may state that one appears or changes. Two types
//! are exempt. A `Fresh` says that a block of memory is new, which a C
//! allocator knows. A `Share` is a claim at an asset, and the trusted
//! reason answers for it.

use crate::codes;
use crate::items::{AdtSig, FnSig, GenericKind, Mode, Reader, Sigs};
use crate::ty::{FastMap, Kind, Ty};
use crate::typed_out::sealed_scope;
use proverb_resolve::{FileId, ItemId};
use proverb_syntax::{Diagnostic, Kind as K, Span};

/// The language items of the types the rules name (`mod.std.lang`).
const FRESH: &str = "mem.fresh";
const SHARE: &str = "share";
/// `trust.import.roots.give` says who may give and change these.
const ROOTS: [&str; 3] = ["root.abort", "root.heap", "root.globals"];

pub(crate) fn check(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let world = &reader.resolved().world;
    let start = world.lang_item("start").map(|id| {
        let item = world.item(id);
        (item.file, item.node)
    });
    let sealed = |exempt: &[&str]| Sealed {
        reader,
        sigs,
        exempt: exempt
            .iter()
            .chain(&ROOTS)
            .filter_map(|lang| world.lang_item(lang))
            .collect(),
        found: FastMap::default(),
    };
    let mut given = sealed(&[FRESH, SHARE]);
    let mut changed = sealed(&[SHARE]);
    let fresh = world
        .lang_item(FRESH)
        .and_then(|id| Some((id, sigs.adts.get(&id)?)));
    let mut origins = FastMap::default();
    let mut errors = vec![];
    for f in &sigs.fns {
        // `start` is std's one grant of the roots to the entry
        if sigs.done(f.file) || start == Some((f.file, f.node)) {
            continue;
        }
        let decl = reader.node(f.file, f.node);
        if decl.child(K::TrustedNote).is_none() || decl.child(K::Block).is_some() {
            continue;
        }
        // FnSig records the typed entries of needs, then gives.
        let count = f.needs.iter().filter_map(|q| q.permission).count();
        let (needs, gives) = f.contract_tys.split_at(count);
        let span = |node: u32| reader.node(f.file, node).span();
        let outputs = std::iter::once((f.ret, f.ret_span.unwrap_or(f.name_span)))
            .chain(gives.iter().map(|q| (q.ty, span(q.node))));
        for (ty, at) in outputs {
            if let Some(id) = given.within(f.file, ty, &[]) {
                errors.push((f.file, foreign(reader, &sigs.adts[&id], at, Does::Give)));
            }
        }
        let receiver = f
            .receiver
            .zip(f.written_receiver.or(f.self_ty))
            .map(|((mode, _), ty)| (ty, mode, f.name_span));
        let inputs = receiver
            .into_iter()
            .chain(f.params.iter().map(|p| (p.ty, p.mode, p.span)))
            .chain(needs.iter().map(|q| (q.ty, q.mode, span(q.node))));
        for (ty, mode, at) in inputs {
            if mode == Mode::Mut
                && let Some(id) = changed.within(f.file, ty, &[])
            {
                errors.push((f.file, foreign(reader, &sigs.adts[&id], at, Does::Change)));
            }
            if mode == Mode::Val
                && let Some((id, adt)) = fresh
                && !sees_fields(reader, adt, f.file)
                && let Some(open) = origin(sigs, id, ty, f, &mut origins)
            {
                errors.push((f.file, unnamed(at, &open)));
            }
        }
    }
    errors
}

/// What a trusted declaration does to a permission of another module.
#[derive(Clone, Copy)]
enum Does {
    Give,
    Change,
}

fn foreign(reader: &Reader<'_>, adt: &AdtSig, at: Span, does: Does) -> Diagnostic {
    let name = &adt.name;
    let module = sealed_scope(reader.resolved(), adt)
        .unwrap_or_default()
        .join("::");
    let (verb, when, help) = match does {
        Does::Give => (
            "give",
            "one exists",
            "use a type of this module, or `foundation::corp::Fresh` for a new block of memory",
        ),
        Does::Change => (
            "change",
            "one changes",
            "take it by value or by `&`, which leaves it as it is",
        ),
    };
    Diagnostic::new(
        codes::FOREIGN_PERMISSION,
        format!("a trusted declaration outside `{module}` cannot {verb} `{name}`"),
        at,
        format!("`{name}` is in this type"),
    )
    .note(format!(
        "`{name}` has private fields, so only `{module}` can say when {when}"
    ))
    .help(help)
}

fn unnamed(at: Span, open: &Open) -> Diagnostic {
    Diagnostic::new(
        codes::FOREIGN_PERMISSION,
        "a trusted declaration that takes a `Fresh` must name the allocator it goes back to",
        at,
        match open {
            Open::Name(x) => format!("`{x}` can be any allocator"),
            Open::Term => "the allocator here is not a named constant".to_string(),
        },
    )
    .help(
        "declare the allocator, `const POOL: AllocId = AllocId::named(1);`, and write `POOL` as \
         the last argument of `Fresh`",
    )
}

/// Whether the module `file` is in sees every field of `adt`, and so could
/// build a value of it (`mod.vis`).
fn sees_fields(reader: &Reader<'_>, adt: &AdtSig, file: FileId) -> bool {
    let world = &reader.resolved().world;
    sealed_scope(reader.resolved(), adt).is_none_or(|scope| {
        world
            .module(world.file(file).module)
            .path
            .starts_with(scope)
    })
}

/// The types of what a value of `adt` holds in place.
fn held(adt: &AdtSig) -> impl Iterator<Item = Ty> + '_ {
    adt.fields
        .iter()
        .map(|f| f.ty)
        .chain(adt.variants.iter().flat_map(|v| v.payload.iter().copied()))
}

/// Finds the permissions of other modules that a value holds in place:
/// through the fields and payloads of the types it is made of, never behind
/// a pointer. A logical value holds nothing.
struct Sealed<'a, 'r> {
    reader: &'a Reader<'r>,
    sigs: &'a Sigs,
    exempt: Vec<ItemId>,
    found: FastMap<Instance, Option<ItemId>>,
}

/// The module that asks, the type, and what its arguments hold.
type Instance = (u32, ItemId, Vec<Option<ItemId>>);

impl Sealed<'_, '_> {
    /// The first type in `ty` whose fields `file` does not see, where the
    /// type parameters in scope hold `params`.
    fn within(&mut self, file: FileId, ty: Ty, params: &[Option<ItemId>]) -> Option<ItemId> {
        let types = &self.sigs.interner;
        match types.global_kind(ty) {
            Kind::Param(i) => params.get(i as usize).copied().flatten(),
            Kind::Tuple(parts) => types
                .global_list(parts)
                .iter()
                .find_map(|&t| self.within(file, t, params)),
            Kind::Array(t, _) | Kind::Slice(t) => self.within(file, t, params),
            Kind::Adt(id, args) => {
                let adt = self.sigs.adts.get(&id)?;
                if adt.logical || self.exempt.contains(&id) {
                    return None;
                }
                if !sees_fields(self.reader, adt, file) {
                    return Some(id);
                }
                let args = types
                    .global_list(args)
                    .iter()
                    .map(|&t| self.within(file, t, params))
                    .collect();
                let module = self.reader.resolved().world.file(file).module;
                let key = (module.0, id, args);
                if let Some(&answer) = self.found.get(&key) {
                    return answer;
                }
                // a declaration that holds itself has finitely many keys
                self.found.insert(key.clone(), None);
                let answer = held(adt).find_map(|t| self.within(file, t, &key.2));
                self.found.insert(key, answer);
                answer
            }
            _ => None,
        }
    }
}

/// An allocator that a type does not fix.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Open {
    /// the parameter or field it is
    Name(String),
    /// a term that is no name
    Term,
}

/// By the type, and which of its arguments are open.
type Origins = FastMap<(ItemId, Vec<Option<Open>>), Option<Open>>;

/// The allocator of a `Fresh` that `ty`, taken by `f` by value, holds in
/// place, unless every one is a named constant.
fn origin(sigs: &Sigs, fresh: ItemId, ty: Ty, f: &FnSig, found: &mut Origins) -> Option<Open> {
    let generics: Vec<_> = f
        .generics
        .iter()
        .map(|g| (g.kind == GenericKind::Logical).then(|| Open::Name(g.name.clone())))
        .collect();
    let names: Vec<_> = f.params.iter().map(|p| p.name.as_str()).collect();
    open_origin(sigs, fresh, ty, &generics, &names, found)
}

/// The same for a type where the generic parameters in scope stand for
/// `generics`, and `names` are the function's parameters or the struct's
/// fields that a type there may name.
fn open_origin(
    sigs: &Sigs,
    fresh: ItemId,
    ty: Ty,
    generics: &[Option<Open>],
    names: &[&str],
    found: &mut Origins,
) -> Option<Open> {
    let types = &sigs.interner;
    let mut within = |t| open_origin(sigs, fresh, t, generics, names, found);
    match types.global_kind(ty) {
        Kind::Param(i) => generics.get(i as usize).cloned().flatten(),
        Kind::Tuple(parts) => types.global_list(parts).iter().find_map(|&t| within(t)),
        Kind::Array(t, _) | Kind::Slice(t) => within(t),
        Kind::Adt(id, args) => {
            let adt = sigs.adts.get(&id)?;
            let mut args: Vec<_> = types
                .global_list(args)
                .iter()
                .zip(&adt.generics)
                .map(|(&t, g)| match types.global_kind(t) {
                    _ if g.kind != GenericKind::Logical => within(t),
                    Kind::Constant(_) => None,
                    Kind::Param(i) => generics.get(i as usize).cloned().flatten(),
                    Kind::ValueParam(i) | Kind::FieldParam(i) => {
                        names.get(i as usize).map(|x| Open::Name(x.to_string()))
                    }
                    _ => Some(Open::Term),
                })
                .collect();
            // `Fresh<a, n, al, from>`
            if id == fresh {
                return args.pop().flatten();
            }
            let key = (id, args);
            if let Some(answer) = found.get(&key) {
                return answer.clone();
            }
            found.insert(key.clone(), None);
            let fields: Vec<_> = adt.fields.iter().map(|f| f.name.as_str()).collect();
            let answer =
                held(adt).find_map(|t| open_origin(sigs, fresh, t, &key.1, &fields, found));
            found.insert(key, answer.clone());
            answer
        }
        _ => None,
    }
}

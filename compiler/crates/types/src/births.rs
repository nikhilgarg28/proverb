//! What a trusted declaration without a body may bring into a program, and
//! what it must say of the memory it takes back (`env.birth`, `env.fresh`).
//!
//! Such a declaration states what a function the checker never reads does.
//! Private fields keep a permission's meaning with the module that declares
//! it, so only that module may state that one appears or changes. Three types
//! are exempt. A `Fresh` says that a block of memory is new, which a C
//! allocator knows. A `Foreign` says that foreign code made an object, which
//! that code knows. A `Share` is a claim at an asset, and the trusted reason
//! answers for it. An imported function may also return a `Box`: it gives back
//! one that it was given (`foreign.frame`).

use crate::codes;
use crate::foreign::holds_root;
use crate::items::{AdtSig, FnSig, GenericKind, Mode, Reader, Sigs, last_segment};
use crate::ty::{FastMap, Kind, Ty};
use crate::typed_out::sealed_scope;
use proverb_resolve::{Def, FileId, ItemId, ItemKind, lang_attr};
use proverb_syntax::{Diagnostic, Kind as K, Node, Span};

/// The language items of the types the rules name (`mod.std.lang`).
const FRESH: &str = "mem.fresh";
const SHARE: &str = "share";
const FOREIGN: &str = "foreign";
const C_STR: &str = "c.str";
/// The origin of a `MemBlock`'s bytes, which no allocator takes back.
const INLINE: &str = "mem.inline_origin";
/// The function that names an allocator.
const OF: &str = "mem.alloc_id.of";
/// The right to wait, which whatever waits takes by `&mut`.
const SUSPEND: &str = "suspend";
/// `trust.import.roots.give` says who may give and change these.
pub(crate) const ROOTS: [&str; 5] = [
    "root.abort",
    "root.heap",
    "root.globals",
    "root.spawn",
    "root.deadlock",
];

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
    let mut given = sealed(&[FRESH, SHARE, FOREIGN, C_STR]);
    let mut changed = sealed(&[SHARE, SUSPEND]);
    let fresh = world.lang_item(FRESH).and_then(|id| {
        let inline = world.lang_item(INLINE);
        let block = Block {
            reader,
            sigs,
            fresh: id,
            inline,
        };
        Some((block, sigs.adts.get(&id)?))
    });
    let mut origins = FastMap::default();
    let mut errors = vec![];
    for f in sigs.pending_functions() {
        // `start` is std's one grant of the roots to the entry
        if start == Some((f.file, f.node)) {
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
        for (i, (ty, at)) in outputs.enumerate() {
            if i == 0 && returns_box(reader, sigs, f) {
                continue;
            }
            // What Rust gives, rustc has checked (`rust.references.checked`): a
            // reference for one of its lifetimes, or a value of a Rust type,
            // whose cell no right belongs to.
            if i == 0 && proverb_resolve::made_for_rust(&world.file(f.file).path) {
                continue;
            }
            if let Some(id) = given.within(f.file, ty, &[]) {
                errors.push((f.file, foreign(reader, &sigs.adts[&id], at, Does::Give)));
            }
        }
        let inputs = receiver(f)
            .into_iter()
            .chain(f.params.iter().map(|p| (p.ty, p.mode, p.span)))
            .chain(needs.iter().map(|q| (q.ty, q.mode, span(q.node))));
        for (ty, mode, at) in inputs {
            // Rust may change a value of a type of its own. Nothing says what it
            // is then, and no right to its cell exists.
            if mode == Mode::Mut
                && !proverb_resolve::generic_for_rust(&world.file(f.file).path)
                && let Some(id) = changed.within(f.file, ty, &[])
            {
                errors.push((f.file, foreign(reader, &sigs.adts[&id], at, Does::Change)));
            }
            if mode == Mode::Val
                && let Some((block, adt)) = fresh
                && !sees_fields(reader, adt, f.file)
                && let Some(open) = origin(sigs, block, ty, f, &mut origins)
            {
                errors.push((f.file, taken(at, &open)));
            }
        }
    }
    errors
}

/// Whether `f` is an imported function that returns a `Box`, or an `Option` of
/// one, which is what a `Box` that comes back from foreign code looks like
/// (`foreign.own.cross`).
fn returns_box(reader: &Reader<'_>, sigs: &Sigs, f: &FnSig) -> bool {
    let resolved = reader.resolved();
    let types = &sigs.interner;
    let held = match types.global_kind(f.ret) {
        Kind::Adt(id, args) if resolved.world.is_lang(id, "option") => types.global_list(args)[0],
        _ => f.ret,
    };
    matches!(types.global_kind(held), Kind::Adt(id, _) if Some(id) == sigs.box_adt)
        && resolved.files[f.file.0 as usize]
            .trusted_c_imports
            .contains(&f.node)
}

/// A thread keeps its `Current`, and lends it with `&` alone
/// (`thread.current`): an error for each parameter, result and entry of a
/// function, with a body or without, that holds one or takes one by `&mut`.
pub(crate) fn current(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let Some(id) = reader.resolved().world.lang_item("current") else {
        return vec![];
    };
    let mut held = FastMap::default();
    let mut errors = vec![];
    for f in sigs.pending_functions() {
        let entries = f.contract_tys.iter();
        let written = std::iter::once((f.ret, Mode::Val, f.ret_span.unwrap_or(f.name_span)))
            .chain(receiver(f))
            .chain(f.params.iter().map(|p| (p.ty, p.mode, p.span)))
            .chain(entries.map(|q| (q.ty, q.mode, reader.node(f.file, q.node).span())));
        for (ty, mode, at) in written {
            if matches!(mode, Mode::Val | Mode::Mut) && holds_root(sigs, id, ty, &[], &mut held) {
                let d = Diagnostic::new(
                    codes::FOREIGN_PERMISSION,
                    "a thread only lends its `Current`, with `&`",
                    at,
                    match mode {
                        Mode::Mut => "this could replace the thread's `Current`",
                        _ => "this holds a `Current`",
                    },
                )
                .note("each thread has one `Current`, and keeps it while it runs")
                .help("list `&Current<t>` in `needs`");
                errors.push((f.file, d));
            }
        }
    }
    errors
}

/// The receiver of `f`: its type, how it is taken, and where.
fn receiver(f: &FnSig) -> Option<(Ty, Mode, Span)> {
    (f.receiver.zip(f.written_receiver.or(f.self_ty)))
        .map(|((mode, _), ty)| (ty, mode, f.name_span))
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

fn taken(at: Span, open: &Open) -> Diagnostic {
    let label = match open {
        Open::Name(x) => format!("`{x}` can be any allocator"),
        Open::Term => "the allocator here is not a named constant".to_string(),
        Open::Constant(x) => format!("`{x}` is not defined by `AllocId::of`"),
        Open::Foreign(x) => format!("`{x}` names a type that its own crate does not declare"),
        Open::Inline => {
            return Diagnostic::new(
                codes::FOREIGN_PERMISSION,
                "a trusted declaration cannot take the bytes of a `MemBlock`",
                at,
                "the allocator here is `INLINE`, which is none",
            )
            .note("the bytes are part of the block, and go back to it where its `using` block ends")
            .help("lend them: take the `Fresh` by `&`");
        }
    };
    Diagnostic::new(
        codes::FOREIGN_PERMISSION,
        "a trusted declaration that takes a `Fresh` must name the allocator it goes back to",
        at,
        label,
    )
    .help(
        "name the allocator by a type of this crate, `const POOL: AllocId = AllocId::of<Pool>();`, \
         and write `POOL` as the last argument of `Fresh`",
    )
}

/// Whether the module `file` is in sees every field of `adt`, and so could
/// build a value of it (`mod.vis`).
pub(crate) fn sees_fields(reader: &Reader<'_>, adt: &AdtSig, file: FileId) -> bool {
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

/// The items the origin of a block is read from.
#[derive(Clone, Copy)]
struct Block<'a, 'r> {
    reader: &'a Reader<'r>,
    sigs: &'a Sigs,
    fresh: ItemId,
    inline: Option<ItemId>,
}

impl Block<'_, '_> {
    /// Why the constant `id` names no allocator, unless it does: its value is
    /// a call of `AllocId::of` with a type of the constant's own crate, or
    /// another constant that names one.
    fn unnamed(self, id: ItemId) -> Option<Open> {
        let mut at = id;
        let mut seen = vec![];
        while Some(at) != self.inline {
            // constants that name each other in a circle are an error elsewhere
            if seen.contains(&at) {
                return None;
            }
            seen.push(at);
            let item = self.reader.item(at);
            let value = self
                .reader
                .node(item.file, item.node)
                .children()
                .skip_while(|c| c.kind() != K::Eq)
                .find_map(bare);
            match value {
                Some(v) if v.kind() == K::CallExpr && self.names_allocator(item.file, v) => {
                    return (!self.names_own_type(item.file, v))
                        .then(|| Open::Foreign(self.reader.item(at).name.clone()));
                }
                Some(v) if v.kind() == K::PathExpr => match self.def(item.file, v) {
                    Some(Def::Item(next)) if self.reader.item(next).kind == ItemKind::Const => {
                        at = next;
                    }
                    _ => return Some(self.constant(id)),
                },
                _ => return Some(self.constant(id)),
            }
        }
        Some(Open::Inline)
    }

    fn constant(self, id: ItemId) -> Open {
        Open::Constant(self.reader.item(id).name.clone())
    }

    fn def(self, file: FileId, path: Node<'_>) -> Option<Def> {
        self.reader.def(file, last_segment(path)?.index())
    }

    /// Whether the type that `call`, an `AllocId::of<T>()`, is given is a
    /// struct or an enum that the crate of `file` declares.
    fn names_own_type(self, file: FileId, call: Node<'_>) -> bool {
        let world = &self.reader.resolved().world;
        let package = |f: FileId| world.module(world.file(f).module).package;
        call.children()
            .find(|c| !c.is_token())
            .and_then(|path| path.children().filter(|c| c.kind() == K::PathSeg).last())
            .and_then(|of| of.child(K::GenericArgs))
            .and_then(|args| args.children().find(|c| !c.is_token()))
            .and_then(|ty| self.def(file, ty))
            .is_some_and(|def| match def {
                Def::Item(id) => {
                    let item = self.reader.item(id);
                    matches!(item.kind, ItemKind::Struct | ItemKind::Enum)
                        && package(item.file) == package(file)
                }
                _ => false,
            })
    }

    /// Whether `call` is `AllocId::of<..>()`.
    fn names_allocator(self, file: FileId, call: Node<'_>) -> bool {
        let world = &self.reader.resolved().world;
        let Some(path) = call.children().find(|c| !c.is_token()) else {
            return false;
        };
        let segments: Vec<_> = path
            .children()
            .filter(|c| c.kind() == K::PathSeg)
            .filter_map(|c| c.child(K::Ident))
            .collect();
        let [.., ty, name] = segments[..] else {
            return false;
        };
        let Some(Def::Item(ty)) = self.reader.def(file, ty.index()) else {
            return false;
        };
        self.sigs
            .adt_methods
            .get(&ty)
            .and_then(|methods| methods.get(name.text(self.reader.text(file))))
            .into_iter()
            .flatten()
            .any(|&(_, (f, _))| {
                let f = &self.sigs.fns[f.0 as usize];
                world.in_std(world.file(f.file).module)
                    && lang_attr(self.reader.node(f.file, f.node), self.reader.text(f.file))
                        .as_deref()
                        == Some(OF)
            })
    }
}

/// The expression at `n` without the parentheses around it.
fn bare(n: Node<'_>) -> Option<Node<'_>> {
    match n.kind() {
        K::ParenExpr => n.children().find_map(bare),
        _ => (!n.is_token()).then_some(n),
    }
}

/// An origin that a trusted declaration cannot take a block back for.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Open {
    /// the parameter or field it is
    Name(String),
    /// a term that is no name
    Term,
    /// a constant that does not say which allocator it is
    Constant(String),
    /// a constant that names its allocator by another crate's type
    Foreign(String),
    /// a `MemBlock`'s
    Inline,
}

/// By the type, and which of its arguments are open.
type Origins = FastMap<(ItemId, Vec<Option<Open>>), Option<Open>>;

/// The allocator of a `Fresh` that `ty`, taken by `f` by value, holds in
/// place, unless every one is a named constant that can take it back.
fn origin(
    sigs: &Sigs,
    block: Block<'_, '_>,
    ty: Ty,
    f: &FnSig,
    found: &mut Origins,
) -> Option<Open> {
    let generics: Vec<_> = f
        .generics
        .iter()
        .map(|g| (g.kind == GenericKind::Logical).then(|| Open::Name(g.name.clone())))
        .collect();
    let names: Vec<_> = f.params.iter().map(|p| p.name.as_str()).collect();
    open_origin(sigs, block, ty, &generics, &names, found)
}

/// The same for a type where the generic parameters in scope stand for
/// `generics`, and `names` are the function's parameters or the struct's
/// fields that a type there may name.
fn open_origin(
    sigs: &Sigs,
    block: Block<'_, '_>,
    ty: Ty,
    generics: &[Option<Open>],
    names: &[&str],
    found: &mut Origins,
) -> Option<Open> {
    let types = &sigs.interner;
    let mut within = |t| open_origin(sigs, block, t, generics, names, found);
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
                    Kind::Constant(id) => block.unnamed(id),
                    Kind::Param(i) => generics.get(i as usize).cloned().flatten(),
                    Kind::ValueParam(i) | Kind::FieldParam(i) => {
                        names.get(i as usize).map(|x| Open::Name(x.to_string()))
                    }
                    _ => Some(Open::Term),
                })
                .collect();
            // `Fresh<a, n, al, from>`
            if id == block.fresh {
                return args.pop().flatten();
            }
            let key = (id, args);
            if let Some(answer) = found.get(&key) {
                return answer.clone();
            }
            found.insert(key.clone(), None);
            let fields: Vec<_> = adt.fields.iter().map(|f| f.name.as_str()).collect();
            let answer =
                held(adt).find_map(|t| open_origin(sigs, block, t, &key.1, &fields, found));
            found.insert(key, answer.clone());
            answer
        }
        _ => None,
    }
}

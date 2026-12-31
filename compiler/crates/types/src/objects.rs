//! Objects that foreign code makes (`foreign.object.foreign`,
//! `foreign.object.fields`): a struct that an import declares with no
//! fields, or with logical fields only. Its size is not known, so its type
//! stands only behind `&`, `&mut` and `Ptr`.
use crate::codes;
use crate::items::{AdtKind, AdtSig, FieldSig, FnSig, Mode, Reader, Sigs};
use crate::ty::{FastMap, Kind, Std, Store, Ty};
use proverb_resolve::{FileId, ItemId};
use proverb_syntax::{Diagnostic, Kind as K, Node, Span};

/// The item is declared in an `import` block.
pub(crate) fn imported(decl: Node<'_>) -> bool {
    if std::env::var_os("PVX_NOPARENT").is_some() {
        return false;
    }
    decl.parent()
        .and_then(|list| list.parent())
        .is_some_and(|block| block.kind() == K::ForeignBlock)
}

/// The field is one for contracts: a logical one, or a function between
/// logical types, which no field of a C struct has as its type.
pub(crate) fn describes(types: &impl Store, f: &FieldSig) -> bool {
    f.logical || matches!(types.kind(f.ty), Kind::Arrow(..))
}

/// Whether an imported struct is declared with the fields it has in C. It is
/// read from the declaration, since a signature may name the struct before its
/// own is collected.
fn has_c_fields<'a>(reader: &Reader<'a>, file: FileId, decl: Node<'a>) -> bool {
    let written: Vec<_> = decl
        .children()
        .filter(|c| matches!(c.kind(), K::FieldList | K::TupleFieldList))
        .flat_map(|list| list.children())
        .filter(|f| matches!(f.kind(), K::Field | K::TupleField))
        .filter_map(|f| f.children().find(|c| crate::items::is_type_node(c.kind())))
        .collect();
    !written.is_empty()
        && !written.iter().any(|t| {
            let t = t.unparenthesized_type();
            crate::items::logical_type_node(reader, file, t) || arrow(reader, file, t)
        })
}

/// Whether a type is written `A -> B`, or named by an alias of one.
fn arrow<'a>(reader: &Reader<'a>, mut file: FileId, mut t: Node<'a>) -> bool {
    let mut seen = Vec::new();
    loop {
        t = t.unparenthesized_type();
        let named = crate::items::last_segment(t).and_then(|n| reader.def(file, n.index()));
        let Some(proverb_resolve::Def::Item(id)) = named else {
            return t.kind() == K::ArrowType;
        };
        let item = reader.item(id);
        // an alias of itself is an error of its own
        if item.kind != proverb_resolve::ItemKind::Type || seen.contains(&id) {
            return false;
        }
        seen.push(id);
        let decl = reader.node(item.file, item.node);
        let Some(target) = decl
            .children()
            .find(|c| crate::items::is_type_node(c.kind()))
        else {
            return false;
        };
        (file, t) = (item.file, target);
    }
}

/// The foreign object that `t` holds where a value stands: `t` itself or a
/// part of it. A place of a type may be borrowed, so `borrowed` asks for a
/// part alone.
pub(crate) fn held(sigs: &Sigs, store: &impl Store, t: Ty, borrowed: bool) -> Option<ItemId> {
    let list = |l| (0..store.len(l)).map(move |i| store.at(l, i));
    let any = |l| list(l).find_map(|t| held(sigs, store, t, false));
    match store.kind(t) {
        Kind::Adt(id, args) => match sigs.adts.get(&id) {
            Some(d) if d.foreign_object => (!borrowed).then_some(id),
            // logical values hold snapshots
            Some(d) if d.logical => None,
            // it holds where the object is
            Some(_) if sigs.foreign_adt == Some(id) => {
                list(args).find_map(|t| held(sigs, store, t, true))
            }
            _ => any(args),
        },
        Kind::Std(Std::Ptr, l) => held(sigs, store, store.at(l, 0), true),
        Kind::Tuple(l) => any(l),
        Kind::Array(e, _) | Kind::Slice(e) => held(sigs, store, e, false),
        Kind::FnPtr(params, ret, _) => any(params).or_else(|| held(sigs, store, ret, false)),
        Kind::Lent(t, _) => held(sigs, store, t, true),
        Kind::Any(_, body) => held(sigs, store, body, false),
        _ => None,
    }
}

/// Whether the type parameter `param` of a declaration may stand for a
/// foreign object: that of std's `Foreign`, in an implementation for `self_ty`.
pub(crate) fn may_stand_for(sigs: &Sigs, self_ty: Ty, param: u32) -> bool {
    let types = &sigs.interner;
    match types.global_kind(self_ty) {
        Kind::Adt(id, args) if sigs.foreign_adt == Some(id) => {
            (0..types.len(args)).any(|i| types.global_kind(types.at(args, i)) == Kind::Param(param))
        }
        _ => false,
    }
}

/// P0335 for a `Foreign`, written in `file` with the type arguments `args`, of
/// a type that no import declares (`foreign.own`), or of plain data that no
/// claim lets every thread end (`foreign.thread.object`). std has its members,
/// over any type.
pub(crate) fn foreign_argument(
    reader: &Reader<'_>,
    file: FileId,
    own: ItemId,
    store: &impl Store,
    args: &[Ty],
    at: Span,
) -> Option<Diagnostic> {
    let world = reader.std();
    if !reader.is_lang(own, "foreign") || world.in_std(world.file(file).module) {
        return None;
    }
    let [t] = *args else {
        return None;
    };
    let fail = |message: String| {
        Some(
            Diagnostic::new(codes::FOREIGN_ARGUMENT, message, at, "not from an `import`")
                .note("a `Foreign` is the duty to have foreign code end an object that it made"),
        )
    };
    match store.kind(t) {
        Kind::Unknown => None,
        Kind::Adt(id, _) => {
            let item = reader.item(id);
            let decl = reader.node(item.file, item.node);
            let name = &item.name;
            if imported(decl) {
                if decl.child(K::TrustedNote).is_some() || !has_c_fields(reader, item.file, decl) {
                    return None;
                }
                return Some(
                    Diagnostic::new(
                        codes::FOREIGN_ARGUMENT,
                        format!("`Foreign<{name}>` needs `trusted` before `struct {name}`, to say why any thread can end one"),
                        at,
                        "nothing says which threads may end it",
                    )
                    .note(format!(
                        "a `{name}` is plain data, so it is tied to no thread, and its `Foreign` can go to any"
                    ))
                    .help(format!(
                        "write the reason in the `import`: `pub trusted \"..\" struct {name} {{ .. }}`"
                    )),
                );
            }
            fail(format!(
                "`Foreign` holds what foreign code made, and `{name}` is a Proverb type"
            ))
        }
        _ => fail("`Foreign` takes a type that an `import` declares".into()),
    }
}

/// P0263 for a foreign object where a value stands.
pub(crate) fn unsized_value(name: &str, span: Span) -> Diagnostic {
    Diagnostic::new(
        codes::UNSIZED,
        format!("`{name}` has no known size"),
        span,
        "a value is needed here",
    )
    .note(format!(
        "foreign code makes each `{name}`, and Proverb knows only where one is"
    ))
    .help(format!("use `&{name}`, `&mut {name}` or `Ptr<{name}>`"))
}

/// P0333: Proverb code makes no foreign object, changes none and looks
/// inside none.
pub(crate) fn only_foreign(message: String, span: Span, label: &str, name: &str) -> Diagnostic {
    Diagnostic::new(codes::FOREIGN_OBJECT, message, span, label).note(format!(
        "`{name}` is an object of foreign code, and its declaration says only what contracts may speak of"
    ))
}

/// `a` or `an`, for a name in a message.
pub(crate) fn article(name: &str) -> &'static str {
    match name.starts_with(['a', 'e', 'i', 'o', 'u', 'A', 'E', 'I', 'O', 'U']) {
        true => "an",
        false => "a",
    }
}

/// The declarations' types, and those of foreign objects themselves.
pub(crate) fn check(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let pending: Vec<_> = sigs
        .pending_adts()
        .iter()
        .map(|id| &sigs.adts[id])
        .collect();
    // One that an edit declares can be named by what the edit leaves alone.
    let every = sigs.pending.is_some() && pending.iter().any(|a| a.foreign_object);
    if sigs.pending.is_none() && !sigs.adts.values().any(|a| a.foreign_object) {
        return vec![];
    }
    let mut out = Vec::new();
    for a in pending.iter().filter(|a| a.foreign_object) {
        fields(reader, sigs, a, &mut out);
    }
    let mut no_size = |file: FileId, t: Ty, borrowed: bool, span: Span| {
        if let Some(id) = held(sigs, &sigs.interner, t, borrowed) {
            out.push((file, unsized_value(&sigs.adts[&id].name, span)));
        }
    };
    let mut functions: Vec<_> = sigs.pending_functions().collect();
    let mut adts = pending;
    let mut impls: Vec<_> = (sigs.pending_impls().into_iter())
        .map(|i| &sigs.impls[i])
        .collect();
    if every {
        functions = sigs.fns.beside_image().map(|(_, f)| f).collect();
        adts = sigs.adts.values().collect();
        adts.sort_by_key(|a| a.item.0);
        impls = sigs.impls.iter().collect();
    }
    for f in functions {
        signature(f, &mut |t, borrowed, span| {
            no_size(f.file, t, borrowed, span)
        });
    }
    for a in adts.into_iter().filter(|a| !a.logical) {
        for f in a.fields.iter().filter(|f| !f.logical) {
            no_size(a.file, f.ty, false, f.span);
        }
        for v in &a.variants {
            for t in &v.payload {
                no_size(a.file, *t, false, v.span);
            }
        }
    }
    for i in impls.into_iter().filter(|i| i.interface.is_some()) {
        let decl = reader.node(i.file, i.node);
        let span = decl
            .children()
            .filter(|c| crate::items::is_type_node(c.kind()))
            .last()
            .map_or(decl.span(), |t| t.span());
        no_size(i.file, i.self_ty, false, span);
        for a in i.interface_args.iter().flatten() {
            no_size(i.file, *a, false, span);
        }
    }
    out
}

/// A logical function takes and gives snapshots, so an object's type there
/// is that of what is known about one.
fn signature(f: &FnSig, no_size: &mut impl FnMut(Ty, bool, Span)) {
    if f.logic {
        return;
    }
    for p in &f.params {
        no_size(p.ty, p.mode != Mode::Val, p.span);
    }
    let borrowed = f.ret_mode != Mode::Val || !f.ret_places.is_empty();
    no_size(f.ret, borrowed, f.ret_span.unwrap_or(f.name_span));
}

/// `foreign.object.fields`: the fields are data that contracts speak of. A
/// proof or a function among them could be a claim that nobody made.
fn fields(reader: &Reader<'_>, sigs: &Sigs, a: &AdtSig, out: &mut Vec<(FileId, Diagnostic)>) {
    if let Some(other) = a.fields.iter().find(|f| !describes(&sigs.interner, f)) {
        let logical = a.fields.iter().find(|f| describes(&sigs.interner, f));
        let mut d = Diagnostic::new(
            codes::FOREIGN_OBJECT,
            "a struct with logical fields has no others in an `import`",
            other.span,
            format!("`{}` is a field in C", other.name),
        );
        if let Some(l) = logical {
            d = d.also(l.span, format!("`{}` is logical", l.name));
        }
        out.push((
            a.file,
            d.note("logical fields describe an object that Proverb does not look inside, and the others say what is inside")
                .help("declare the fields that C has, or only logical ones"),
        ));
        return;
    }
    for f in &a.fields {
        if f.proof || !data(sigs, f.ty, &mut FastMap::default()) {
            out.push((
                a.file,
                Diagnostic::new(
                    codes::FOREIGN_OBJECT,
                    "a logical field of a foreign object holds plain data",
                    f.span,
                    format!(
                        "`{}` is not data",
                        crate::show(reader, sigs, &a.generics, f.ty)
                    ),
                )
                .note("a field with a proof or a function would claim something that no trusted declaration says")
                .help("say it in what a trusted function `gives`"),
            ));
        }
    }
}

/// Numbers, snapshots, and logical structs, enums and tuples of them.
fn data(sigs: &Sigs, t: Ty, seen: &mut FastMap<Ty, ()>) -> bool {
    // a type inside itself is data when its other parts are
    if seen.insert(t, ()).is_some() {
        return true;
    }
    let types = &sigs.interner;
    let all =
        |l, seen: &mut FastMap<Ty, ()>| (0..types.len(l)).all(|i| data(sigs, types.at(l, i), seen));
    match types.kind(t) {
        Kind::Nat | Kind::LogicInt | Kind::Bool | Kind::Char => true,
        Kind::Int(_) | Kind::Error => true,
        // the arguments of a snapshot are the plain value's own
        Kind::Std(Std::Snap, l) => plain(sigs, types.at(l, 0)),
        Kind::Tuple(l) => all(l, seen),
        // a field's or a payload's own parameters are the arguments
        Kind::Param(_) => true,
        Kind::Adt(id, args) => sigs.adts.get(&id).is_some_and(|d| {
            d.logical
                && (d.kind != AdtKind::Enum || !d.variants.is_empty())
                && all(args, seen)
                && d.fields.iter().all(|f| !f.proof && data(sigs, f.ty, seen))
                && d.variants
                    .iter()
                    .all(|v| v.payload.iter().all(|t| data(sigs, *t, seen)))
        }),
        _ => false,
    }
}

/// A type whose values are bytes and nothing else.
fn plain(sigs: &Sigs, t: Ty) -> bool {
    match sigs.interner.kind(t) {
        Kind::Int(_) | Kind::Float(_) | Kind::Bool | Kind::Char | Kind::Std(Std::Ptr, _) => true,
        Kind::Tuple(l) => (0..sigs.interner.len(l)).all(|i| plain(sigs, sigs.interner.at(l, i))),
        Kind::Array(e, _) | Kind::Slice(e) => plain(sigs, e),
        Kind::Adt(id, _) => sigs.adts.get(&id).is_some_and(|d| d.foreign),
        _ => false,
    }
}

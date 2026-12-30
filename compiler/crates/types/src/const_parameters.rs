//! The types that const parameters are declared with (`types.param.const`):
//! plain data, compared by its value, which no generic parameter changes.

use crate::codes;
use crate::items::{Generic, GenericKind, Reader, Sigs};
use crate::revise::Row;
use crate::ty::{Kind, Std, Ty, Types};
use proverb_resolve::{Def, FileId};
use proverb_syntax::{Diagnostic, Node};

pub(crate) fn check(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut declared: Vec<(Row, FileId, &[Generic])> = Vec::new();
    for adt in sigs.pending_adts().iter().map(|id| &sigs.adts[id]) {
        declared.push((Row::Adt(adt.item), adt.file, &adt.generics));
    }
    for id in sigs.pending_traits() {
        let tr = &sigs.traits[&id];
        declared.push((Row::Trait(id), tr.file, &tr.generics));
    }
    for i in sigs.pending_impls() {
        let imp = &sigs.impls[i];
        declared.push((Row::Impl(i), imp.file, &imp.generics));
    }
    for i in sigs.pending_ids() {
        // the parameters of an implementation are reported at its head
        let f = &sigs.fns[i];
        let outer = f
            .owner
            .map_or(0, |id| sigs.impls[id.0 as usize].generics.len());
        let own = f.generics.get(outer..).unwrap_or_default();
        declared.push((Row::Function(i), f.file, own));
    }
    let mut types = Types::new(&sigs.interner);
    let mut out = Vec::new();
    for (row, file, generics) in declared {
        for p in generics {
            if p.kind != GenericKind::Const || p.counts {
                continue;
            }
            let Some(of) = p.of else { continue };
            let _row = sigs.report_reads.note(row);
            let node = reader.node(file, of);
            out.extend(refusal(reader, sigs, &mut types, file, p, node).map(|d| (file, d)));
        }
    }
    out
}

/// What is wrong with `node` as the type of the const parameter `p`.
fn refusal(
    reader: &Reader<'_>,
    sigs: &Sigs,
    types: &mut Types<'_>,
    file: FileId,
    p: &Generic,
    node: Node<'_>,
) -> Option<Diagnostic> {
    let written = node.text(reader.text(file));
    let refused = |label: String, note: &'static str| {
        Diagnostic::new(
            codes::CONST_PARAMETER_TYPE,
            format!("`{written}` cannot be the type of a const parameter"),
            node.span(),
            label,
        )
        .note(note)
    };
    if let Some(name) = generic_in(reader, file, node) {
        return Some(refused(
            format!("this names the parameter `{name}`"),
            "the type of a const parameter is the same at every use of the declaration",
        ));
    }
    let ty = crate::defaults::const_type(reader, sigs, types, (file, p));
    let (part, why) = unfit(types, ty, true)?;
    let part = crate::show_in(reader, &*types, &[], part);
    Some(match why {
        Unfit::Float => Diagnostic::new(
            codes::CONST_PARAMETER_TYPE,
            format!("`{part}` is not `Structural`, so `{written}` cannot be the type of a const parameter"),
            node.span(),
            format!("this holds `{part}`"),
        )
        .note("two types with const arguments are the same when the arguments are equal, and equal floats may differ: `0.0 == -0.0`"),
        Unfit::Unsized => refused(
            format!("`{part}` has no fixed size"),
            "a const parameter is a value, whose size its type says",
        )
        .help(format!("take its address in the program, `Static<{part}>`")),
        Unfit::NotData => refused(
            format!("`{part}` is not plain data"),
            "a const argument is written in a type, so it is made of numbers, `bool`s, `char`s, texts, tuples, arrays and `Static`s of these",
        ),
    })
}

/// A generic parameter that the type `node` names.
fn generic_in<'t>(reader: &Reader<'t>, file: FileId, node: Node<'_>) -> Option<&'t str> {
    let own = match reader.def(file, node.index()) {
        Some(Def::Local(l)) => Some(reader.tree(file).node(l.decl).text(reader.text(file))),
        _ => None,
    };
    own.or_else(|| node.children().find_map(|c| generic_in(reader, file, c)))
}

enum Unfit {
    Float,
    Unsized,
    NotData,
}

/// The part of `ty` that no const argument can have a value of. A struct or
/// an enum is not looked into here.
fn unfit(types: &mut Types<'_>, ty: Ty, sized: bool) -> Option<(Ty, Unfit)> {
    match types.kind(ty) {
        Kind::Float(_) => Some((ty, Unfit::Float)),
        Kind::Str | Kind::Slice(_) if sized => Some((ty, Unfit::Unsized)),
        Kind::Int(_) | Kind::Bool | Kind::Char | Kind::Str => None,
        Kind::Adt(..) | Kind::Unknown | Kind::Error => None,
        Kind::Tuple(parts) => {
            let parts = types.list(parts).to_vec();
            parts.into_iter().find_map(|t| unfit(types, t, true))
        }
        Kind::Array(elem, _) | Kind::Slice(elem) => unfit(types, elem, true),
        Kind::Std(Std::Static, args) => {
            let target = types.list(args)[0];
            unfit(types, target, false)
        }
        _ => Some((ty, Unfit::NotData)),
    }
}

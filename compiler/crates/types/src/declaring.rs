//! Uses of declaring macros (RFC 0016, `macro.fn.tier`,
//! `macro.use.attribute`): `#[derive(m)]` on a struct or enum, where `m` is
//! a macro, and the *declaring closure*, the code those uses run, which is
//! checked before the rest of the package.

use crate::codes;
use crate::items::{AdtKind, FnId, Reader, Sigs, last_segment};
use crate::ty::Kind;
use proverb_resolve::{Def, FileId, ItemId};
use proverb_syntax::{Diagnostic, Kind as K};

/// A use of a declaring macro: `#[derive(m)]` on `subject`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeriveUse {
    /// where the attribute is written, and the node of `m` in it
    pub file: FileId,
    pub node: u32,
    /// the struct or enum it is written on
    pub subject: ItemId,
    /// the macro
    pub r#macro: FnId,
}

/// The subject kind a declaring macro's first parameter takes, by its
/// language item, and the word for it.
const SUBJECTS: [(&str, AdtKind, &str); 1] = [("macros.struct", AdtKind::Struct, "struct")];

/// The declaration results of a declaring macro, by language item.
const DECLARING: [&str; 3] = ["macros.items", "macros.impl", "macros.struct"];

/// Every `#[derive(m)]` of a macro, in the order of the items, and why
/// each that cannot be one is rejected (`macro.use.attribute`).
pub(crate) fn uses(
    reader: &Reader<'_>,
    sigs: &Sigs,
) -> (Vec<DeriveUse>, Vec<(FileId, Diagnostic)>) {
    let world = &reader.resolved().world;
    let mut subjects: Vec<ItemId> = sigs.adts.keys().copied().collect();
    subjects.sort_by_key(|id| id.0);
    let mut found = Vec::new();
    let mut diags = Vec::new();
    for subject in subjects {
        let adt = &sigs.adts[&subject];
        let (file, node) = world.attributed(subject);
        let Some(list) = reader.node(file, node).child(K::Bounds) else {
            continue;
        };
        let text = reader.text(file);
        for bound in list.children().filter(|b| b.kind() == K::Bound) {
            let Some(path) = bound.child(K::PathType) else {
                continue;
            };
            let Some(last) = last_segment(path) else {
                continue;
            };
            let Some(Def::Item(id)) = reader.def(file, last.index()) else {
                continue;
            };
            let Some(&f) = sigs.fn_of_item.get(&id) else {
                continue;
            };
            let m = &sigs.fns[f.0 as usize];
            if !m.is_macro {
                continue;
            }
            let name = last.text(text);
            let reject = |what: String, label: &str, help: String| {
                let d = Diagnostic::new(
                    codes::MACRO_DERIVE_SUBJECT,
                    what,
                    path.span(),
                    label.to_string(),
                );
                // the macro's declaration, where it is in this file
                if m.file == file {
                    d.also(m.name_span, "the macro is declared here")
                } else {
                    d
                }
                .help(help)
            };
            let Some((params, result)) = &m.written else {
                continue;
            };
            let lang = |t| match sigs.interner.global_kind(t) {
                Kind::Adt(id, args) => Some((id, sigs.interner.global_list(args).to_vec())),
                _ => None,
            };
            let declaring = lang(*result)
                .is_some_and(|(id, _)| DECLARING.iter().any(|n| world.lang_item(n) == Some(id)));
            if !declaring {
                diags.push((
                    file,
                    reject(
                        format!("`{name}` is not a macro that declares"),
                        "a macro whose result is code",
                        format!(
                            "a derive uses a macro whose result is declarations, such as `Impl<S>`; use `{name}!(..)` where its code goes"
                        ),
                    ),
                ));
                continue;
            }
            let takes = params.first().and_then(|&p| lang(p)).and_then(|(id, args)| {
                let (_, kind, word) = SUBJECTS
                    .iter()
                    .find(|(n, _, _)| world.lang_item(n) == Some(id))?;
                matches!(args.as_slice(), [a] if matches!(sigs.interner.global_kind(*a), Kind::Param(_)))
                    .then_some((*kind, *word))
            });
            let Some((kind, word)) = takes else {
                diags.push((
                    file,
                    reject(
                        format!("`{name}` takes no declaration to derive from"),
                        "a macro with no subject",
                        "a derive's macro takes the item as its first parameter: `s: Struct<S>`"
                            .to_string(),
                    ),
                ));
                continue;
            };
            if kind != adt.kind {
                let is = match adt.kind {
                    AdtKind::Struct => "a struct",
                    AdtKind::Enum => "an enum",
                    AdtKind::Union => "a union",
                };
                diags.push((
                    file,
                    reject(
                        format!("`{name}` derives from a {word}, and `{}` is {is}", adt.name),
                        "not this kind of item",
                        format!("use `{name}` on a {word}"),
                    ),
                ));
                continue;
            }
            found.push(DeriveUse {
                file,
                node: path.index(),
                subject,
                r#macro: f,
            });
        }
    }
    (found, diags)
}

/// The declaring closure of `uses` (`macro.fn.tier`): the macros they use
/// and every function of the package those reach, found by checking each
/// body as it is reached, in rounds, on `threads` threads. Each function
/// with what its check found.
pub(crate) fn closure(
    cx: &crate::check::Cx<'_>,
    uses: &[DeriveUse],
    threads: usize,
) -> (Vec<FnId>, Vec<(FnId, crate::check::FnResult)>) {
    let sigs = cx.sigs;
    let world = &cx.reader.resolved().world;
    let mut seen = vec![false; sigs.fns.len()];
    let mut order = Vec::new();
    let mut found = Vec::new();
    // the standard library is checked with the compiler: its functions
    // are reached, never checked here
    let take = |f: FnId, seen: &mut Vec<bool>, next: &mut Vec<FnId>| {
        let i = f.0 as usize;
        if !std::mem::replace(&mut seen[i], true) && !world.beside_std(sigs.fns[i].file) {
            next.push(f);
        }
    };
    let mut round = Vec::new();
    for u in uses {
        take(u.r#macro, &mut seen, &mut round);
    }
    while !round.is_empty() {
        let results = proverb_resolve::in_parallel(round.len(), threads, |k| {
            crate::check::check_fn(cx, round[k])
        });
        let mut next = Vec::new();
        for (&f, r) in round.iter().zip(results) {
            for &(_, callee) in &r.callees {
                take(callee, &mut seen, &mut next);
            }
            if let Some(body) = &r.body {
                for call in body.calls.values() {
                    take(call.function, &mut seen, &mut next);
                }
                // an implementation a call selects: its members may run
                for imp in &body.implementations {
                    for &m in &sigs.impls[imp.0 as usize].methods {
                        take(m, &mut seen, &mut next);
                    }
                }
            }
            order.push(f);
            found.push((f, r));
        }
        round = next;
    }
    (order, found)
}

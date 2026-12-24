//! Comparison derives are ordinary implementations. Append only to the
//! selected module tree, so disabled items stay disabled and the indices
//! of handwritten declarations and their source spans are unchanged.
use crate::{Def, FileId, World};
use proverb_syntax::{Expansion, Kind as K, Origin, Span, expansion::Tokens, quote};

mod template;
use template::Declaration;

/// The language item `std::logical::DecidableEq`.
const DECIDABLE_EQ: &str = "logic.decidable_eq";

fn model_relation(w: &World, name: &str) -> Option<&'static str> {
    [
        "logic.partial_equiv",
        "logic.equiv",
        "logic.exact_equiv",
        DECIDABLE_EQ,
    ]
    .into_iter()
    .find(|key| w.lang_item(key).is_some_and(|id| w.item(id).name == name))
}

pub(super) fn expand(world: &mut World, done: usize) {
    for i in done..world.files.len() {
        let file = &world.files[i];
        if !file.text.contains("derive") || !file.parsed.diags.is_empty() {
            continue;
        }
        let text = &file.text;
        let root = file.parsed.tree.root();
        let paths: Vec<_> = root
            .children()
            .filter(|n| matches!(n.kind(), K::StructItem | K::EnumItem))
            .filter_map(|decl| decl.child(K::Bounds))
            .flat_map(|bounds| bounds.children().filter(|n| n.kind() == K::Bound))
            .filter_map(|b| b.child(K::PathType))
            .collect();
        let defs: std::collections::HashMap<_, Def> = if paths.is_empty() {
            Default::default()
        } else {
            paths
                .iter()
                .map(|p| p.index())
                .zip(crate::resolve::derive_paths(
                    world,
                    FileId(i as u32),
                    &paths,
                ))
                .collect()
        };
        let mut suffix = Tokens::default();
        let mut expanded = vec![];
        let mut output = Tokens::default();
        // (generated range in `output` or `suffix`, request, what)
        let mut imported: Vec<(u32, u32, Span, String)> = vec![];
        let mut generated: Vec<(u32, u32, Span, String)> = vec![];
        for decl in file
            .parsed
            .tree
            .root()
            .children()
            .filter(|n| matches!(n.kind(), K::StructItem | K::EnumItem))
        {
            let Some(name) = decl.child(K::Ident).map(|n| n.text(text)) else {
                continue;
            };
            let mut imports = std::collections::BTreeMap::new();
            let mut direct = Vec::new();
            let mut model: Vec<(&'static str, Span)> = Vec::new();
            for attr in decl.children().filter(|n| n.kind() == K::Attr) {
                let words = attr.children().map(|c| c.text(text)).collect::<Vec<_>>();
                if let [
                    "#",
                    "[",
                    "model",
                    "(",
                    "derive",
                    "(",
                    args @ ..,
                    ")",
                    ")",
                    "]",
                ] = words.as_slice()
                {
                    for arg in args.split(|t| *t == ",") {
                        if let [name] = arg
                            && let Some(key) = model_relation(world, name)
                        {
                            model.push((key, attr.span()));
                        }
                    }
                }
            }
            if let Some(bounds) = decl.child(K::Bounds) {
                for b in bounds.children().filter(|n| n.kind() == K::Bound) {
                    let Some(path) = b.child(K::PathType) else {
                        continue;
                    };
                    // a built-in class, such as `Copy`, derives nothing here
                    let Some(&Def::Item(id)) = defs.get(&path.index()) else {
                        continue;
                    };
                    if world.is_lang(id, "model")
                        && let Some(args) = b.child(K::DeriveArgs)
                    {
                        let mut complete = true;
                        let start = model.len();
                        for arg in args.children().filter(|n| n.kind() == K::DeriveArg) {
                            let mut nested =
                                arg.children().filter(|n| n.kind() == K::Bound).peekable();
                            complete &= arg
                                .child(K::Ident)
                                .is_some_and(|n| n.text(text) == "derive")
                                && nested.peek().is_some();
                            for bound in nested {
                                match model_relation(world, bound.text(text)) {
                                    Some(r) => model.push((r, b.span())),
                                    None => complete = false,
                                }
                            }
                        }
                        if complete && model.len() > start {
                            expanded.push(b.index());
                        }
                    }
                    if let Some(relation) = world
                        .model_relation(id)
                        .filter(|k| *k != "logic.total_order")
                        .or_else(|| {
                            ["cmp.partial_eq", "cmp.eq"]
                                .into_iter()
                                .find(|key| world.is_lang(id, key))
                        })
                    {
                        direct.push((relation, Tokens::capture(path, text), id, b.span()));
                        if b.child(K::DeriveArgs).is_none() {
                            expanded.push(b.index());
                        }
                    }
                }
            }
            if direct.is_empty() && model.is_empty() {
                continue;
            }
            let input = Declaration::new(decl, text);
            // Macro-local aliases must not capture a written path, including
            // an import from another file in this module.
            let mut prefix = format!("ProverbComparison{}X{name}X", name.len());
            while world
                .module(file.module)
                .files
                .iter()
                .any(|&other| world.file(other).text.contains(&prefix))
            {
                prefix.push('X');
            }
            let receiver = input.receiver();
            let mut generate = |suffix: &mut Tokens, item: Tokens, at: Span, what: String| {
                let start = suffix.text_len();
                suffix.splice(&item);
                generated.push((start, suffix.text_len(), at, what));
            };
            let first = direct
                .first()
                .map(|d| d.3)
                .or_else(|| model.first().map(|m| m.1));
            // the law proofs open `PartialEquiv`'s relation by its path
            let mut relations = (direct.iter().map(|d| d.0)).chain(model.iter().map(|m| m.0));
            let partial_equiv = (relations.any(|relation| relation != DECIDABLE_EQ))
                .then(|| world.lang_item("logic.partial_equiv"))
                .flatten()
                .map(|id| import(world, id, &prefix, &mut imports))
                .unwrap_or_default();
            for (relation, path, id, at) in direct {
                let what = format!(
                    "the `{}` implementation derived for `{name}`",
                    world.item(id).name
                );
                let item = match relation {
                    DECIDABLE_EQ => input.decidable_eq(&path, &receiver, None),
                    _ => {
                        let laws = template::Laws {
                            partial_equiv: &partial_equiv,
                            model_of: None,
                        };
                        input.expand(relation, &path, &receiver, &path, &laws)
                    }
                };
                generate(&mut suffix, item, at, what);
            }
            for (relation, at) in model {
                let Some(trait_id) = world.lang_item(relation) else {
                    continue;
                };
                let path = import(world, trait_id, &prefix, &mut imports);
                let model_of = Tokens::ident(format!("{prefix}ModelOf"));
                imports
                    .entry("model")
                    .or_insert_with(|| quote!("use std::logical::ModelOf as" [model_of] ";"));
                let target = quote!([model_of] "<" [receiver] ">");
                let what = format!(
                    "the `{}` implementation derived for the model of `{name}`",
                    world.item(trait_id).name
                );
                if relation == DECIDABLE_EQ {
                    let item = input.decidable_eq(&path, &target, Some(&model_of));
                    generate(&mut suffix, item, at, what);
                    continue;
                }
                let bound = if !input.generic() {
                    Tokens::default()
                } else {
                    let prerequisite = match relation {
                        "logic.partial_equiv" => "cmp.partial_eq",
                        _ => "cmp.eq",
                    };
                    let Some(id) = world.lang_item(prerequisite) else {
                        continue;
                    };
                    import(world, id, &prefix, &mut imports)
                };
                let laws = template::Laws {
                    partial_equiv: &partial_equiv,
                    model_of: Some(&model_of),
                };
                let item = input.expand(relation, &path, &target, &bound, &laws);
                generate(&mut suffix, item, at, what);
            }
            let start = output.text_len();
            for item in imports.values() {
                output.splice(item);
            }
            if let Some(at) = first
                && output.text_len() > start
            {
                let what = format!("the implementations derived for `{name}`");
                imported.push((start, output.text_len(), at, what));
            }
        }
        if suffix.is_empty() {
            continue;
        }
        let base = output.text_len();
        output.splice(&suffix);
        let file = &mut world.files[i];
        let written = file.text.len() as u32;
        let origins = imported
            .into_iter()
            .chain(
                generated
                    .into_iter()
                    .map(|(s, e, at, what)| (s + base, e + base, at, what)),
            )
            .map(|(s, e, at, what)| Origin {
                generated: Span::new(written + s, written + e),
                at,
                what,
            })
            .collect();
        if output
            .append_in_mode(
                &mut file.parsed.tree,
                &mut file.text,
                world.organized_modules.contains_key(&file.module),
            )
            .is_err()
        {
            file.parsed.diags.push(proverb_syntax::Diagnostic::new(
                crate::codes::UNRESOLVED,
                "cannot derive comparison for this declaration",
                file.parsed.tree.root().span(),
                "write the implementation explicitly",
            ));
            continue;
        }
        file.expanded_derives = expanded.into_boxed_slice();
        file.expansion = Some(Expansion { written, origins });
    }
}

fn import<'a>(
    world: &'a World,
    id: crate::ItemId,
    prefix: &str,
    imports: &mut std::collections::BTreeMap<&'a str, Tokens>,
) -> Tokens {
    let item = world.item(id);
    let alias = Tokens::ident(format!("{prefix}{}", item.name));
    imports.entry(&item.name).or_insert_with(|| {
        let mut path = Tokens::default();
        for segment in &world.module(item.module).path {
            path.splice(&quote!([Tokens::ident(segment)] "::"));
        }
        quote!("use" [path] [Tokens::ident(&item.name)] "as" [alias] ";")
    });
    alias
}

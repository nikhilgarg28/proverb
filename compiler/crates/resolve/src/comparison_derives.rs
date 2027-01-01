//! The derives of comparisons, of the byte classes, of `Fungible` and of
//! `Drop` are ordinary implementations. Append only to the selected module
//! tree, so disabled items stay disabled and the indices
//! of handwritten declarations and their source spans are unchanged.
use crate::{Def, FileId, World};
use proverb_syntax::{Expansion, Kind as K, Origin, Span, expansion::Tokens, quote};

mod partial;
mod template;
use template::Declaration;

/// What every name that a derive binds begins with.
pub(super) const PREFIX: &str = "ProverbComparison";

/// What a numbered enum's `compare` is called, after a prefix.
const COMPARE: &str = "compare";

/// Whether a derive writes the function `name` as a numbered enum's
/// `compare`, whose proof the compiler writes itself. A name that is private
/// ends with `#` and an identity.
pub fn compares_numbers(name: &str) -> bool {
    let name = name.split('#').next().unwrap_or(name);
    name.starts_with(PREFIX) && name.strip_suffix(COMPARE).is_some_and(|p| p.ends_with('X'))
}

/// The language item `foundation::logical::DecidableEq`.
const DECIDABLE_EQ: &str = "logic.decidable_eq";

/// The language item `foundation::perm::Fungible`.
const FUNGIBLE: &str = "fungible";

/// The language item `foundation::marker::Drop`.
const DROP: &str = "drop";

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
        let id = FileId(i as u32);
        if let Some(start) = expand_file(world, id) {
            world.declare_from(id, start);
        }
    }
}

/// Add to a file as it is written what its derives ask for.
pub(super) fn expand_file(world: &mut World, id: FileId) -> Option<u32> {
    let file = world.file(id);
    if !file.text.contains("derive") || !file.parsed.diags.is_empty() {
        return None;
    }
    let text = &file.input(id);
    let root = file.parsed.tree.root();
    let paths: Vec<_> = root
        .children()
        .filter(|n| matches!(n.kind(), K::StructItem | K::EnumItem | K::UnionItem))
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
            .zip(crate::resolve::derive_paths(world, id, &paths))
            .collect()
    };
    let mut suffix = Tokens::default();
    let partible = world.std_item("partial", "Partible");
    let mut companions = false;
    let partial_std = std::cell::OnceCell::new();
    let organized = world.organized_modules.contains_key(&file.module);
    let uninit = std::cell::OnceCell::new();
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
        .filter(|n| matches!(n.kind(), K::StructItem | K::EnumItem | K::UnionItem))
    {
        let Some(name) = decl.child(K::Ident).map(|n| n.text(text)) else {
            continue;
        };
        let mut imports = std::collections::BTreeMap::new();
        let mut direct = Vec::new();
        let mut bytes = Vec::new();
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
                // `!` before a trait is an error of the type checker's
                if b.child(K::Bang).is_some() {
                    continue;
                }
                let Some(path) = b.child(K::PathType) else {
                    continue;
                };
                // a built-in class, such as `Copy`, derives nothing here
                let Some(&Def::Item(id)) = defs.get(&path.index()) else {
                    continue;
                };
                if Some(id) == partible && b.child(K::DeriveArgs).is_none() {
                    let written = uninit.get_or_init(|| partial::own_uninit(world, file));
                    // Fixture packages require a bound name for a package
                    // used outside an import. Do not introduce a user-visible
                    // binding named std or capture an existing spelling.
                    let library = partial_std.get_or_init(|| {
                        if organized {
                            return Tokens::ident("std");
                        }
                        let mut alias = format!("{PREFIX}PartialStd{}X{name}", name.len());
                        while world
                            .module(file.module)
                            .files
                            .iter()
                            .any(|&other| world.file(other).text.contains(&alias))
                        {
                            alias.push('X');
                        }
                        Tokens::ident(alias)
                    });
                    if let Some(items) = partial::expand(
                        world,
                        file,
                        decl,
                        text,
                        path,
                        written.contains(name),
                        library,
                    ) {
                        let start = suffix.text_len();
                        suffix.splice(&items);
                        generated.push((
                            start,
                            suffix.text_len(),
                            b.span(),
                            format!("the partial form of `{name}`"),
                        ));
                        if !companions && !organized {
                            let start = output.text_len();
                            output.splice(&quote!("use std as" [library] ";"));
                            imported.push((
                                start,
                                output.text_len(),
                                b.span(),
                                "the partial library".into(),
                            ));
                        }
                        companions = true;
                        expanded.push(b.index());
                    }
                    continue;
                }
                if let Some(key) = ["bytes.into", "bytes.try", "bytes.from", "bytes.zero"]
                    .into_iter()
                    .find(|key| world.is_lang(id, key))
                {
                    bytes.push((key, Tokens::capture(path, text), id, b.span()));
                    expanded.push(b.index());
                    continue;
                }
                if world.is_lang(id, "model")
                    && let Some(args) = b.child(K::DeriveArgs)
                {
                    let mut complete = true;
                    let start = model.len();
                    for arg in args.children().filter(|n| n.kind() == K::DeriveArg) {
                        let mut nested = arg.children().filter(|n| n.kind() == K::Bound).peekable();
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
                        ["cmp.partial_eq", "cmp.eq", FUNGIBLE, DROP]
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
        if direct.is_empty() && model.is_empty() && bytes.is_empty() {
            continue;
        }
        let input = Declaration::new(decl, text);
        // Macro-local aliases must not capture a written path, including
        // an import from another file in this module.
        let mut prefix = format!("{PREFIX}{}X{name}X", name.len());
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
        // The names of `foundation::logical` that a derived item uses, each under its alias.
        let std_name = |name: &str| Tokens::ident(format!("{prefix}{name}"));
        let (model_of, refute) = (std_name("ModelOf"), std_name("refute"));
        let use_model_of = || quote!("use foundation::logical::ModelOf as" [model_of] ";");
        if direct
            .iter()
            .map(|d| d.0)
            .chain(model.iter().map(|m| m.0))
            .any(|relation| input.refutes(relation))
        {
            imports.insert(
                "refute",
                quote!("use foundation::logical::refute as" [refute] ";"),
            );
        }
        // `eq` may compare numbers where the relation it decides is the
        // one derived here, which computes from the variants.
        let (number, read, compare) = (std_name("number"), std_name("read"), std_name(COMPARE));
        let renumber = std_name("renumber");
        let numbers = template::Numbers {
            number: &number,
            read: &read,
            compare: &compare,
            renumber: &renumber,
            model_of: &model_of,
        };
        let numbered = input.numbered()
            && (direct.iter().map(|d| d.0))
                .chain(model.iter().map(|m| m.0))
                .any(|relation| relation == "logic.partial_equiv");
        // FromBytes includes TryFromBytes. Supply the second implementation
        // once, also when both are listed or the imported name is an alias.
        if !bytes.iter().any(|b| b.0 == "bytes.try")
            && let Some(at) = bytes.iter().find(|b| b.0 == "bytes.from").map(|b| b.3)
            && let Some(id) = world.lang_item("bytes.try")
        {
            let path = import(world, id, &prefix, &mut imports);
            bytes.push(("bytes.try", path, id, at));
        }
        let byte_site = bytes.first().map(|b| b.3);
        let writes = bytes.iter().any(|b| b.0 == "bytes.into");
        if let Some(at) = bytes
            .iter()
            .find(|b| matches!(b.0, "bytes.into" | "bytes.try"))
            .map(|b| b.3)
        {
            let representation = input.byte_representation(
                &receiver,
                &std_name("LogicalModule"),
                &std_name("MemModule"),
                writes,
            );
            generate(
                &mut suffix,
                representation,
                at,
                format!("the byte representation of `{name}`"),
            );
        }
        let source_file = id;
        for (key, path, id, at) in bytes {
            let what = format!(
                "the `{}` implementation derived for `{name}`",
                world.item(id).name
            );
            if key == "bytes.try" {
                for (test, site, field) in input.byte_checks(&prefix) {
                    generate(
                        &mut suffix,
                        test,
                        site,
                        format!("the test of the proof field `{field}`"),
                    );
                }
            }
            let logical = std_name("LogicalModule");
            let mem = std_name("MemModule");
            let proof = std_name("ProofModule");
            let goal = quote!([proof]"::Goal");
            if matches!(key, "bytes.into" | "bytes.zero") {
                imports.insert("logical", quote!("use foundation::logical as "[logical]";"));
                imports.insert("mem", quote!("use foundation::mem as "[mem]";"));
                if key == "bytes.into" {
                    imports.insert("proof", quote!("use foundation::proof as "[proof]";"));
                }
            }
            let item = if key == "bytes.zero" {
                let (item, proofs) = input.zero_impl(&prefix, &receiver, &logical, &mem, &goal);
                if !proofs.is_empty() {
                    imports.insert("proof", quote!("use foundation::proof as "[proof]";"));
                }
                for (body, site, field) in proofs {
                    generate(
                        &mut suffix,
                        body,
                        site,
                        format!("the zero proof for `{field}`"),
                    );
                }
                item
            } else if key == "bytes.into" || (decl.kind() == K::EnumItem && key == "bytes.from") {
                input.byte_class(key, &path, &receiver, &logical, &mem, &goal)
            } else {
                imports.insert("logical", quote!("use foundation::logical as "[logical]";"));
                imports.insert("mem", quote!("use foundation::mem as "[mem]";"));
                imports.insert("proof", quote!("use foundation::proof as "[proof]";"));
                // The law is available exactly where the declaration and
                // all its fields (including proofs) can be named.
                let public = std::iter::once(decl)
                    .chain(
                        decl.children()
                            .filter(|l| matches!(l.kind(), K::FieldList | K::TupleFieldList))
                            .flat_map(|l| l.children())
                            .filter(|n| matches!(n.kind(), K::Field | K::TupleField)),
                    )
                    .min_by_key(|&n| world.visibility_of(source_file, n))
                    .and_then(|n| n.child(K::Vis))
                    .map(|n| Tokens::capture(n, text))
                    .unwrap_or_default();
                let ctx = template::Reader {
                    writes,
                    public: &public,
                    prefix: &prefix,
                    logical: &logical,
                    mem: &mem,
                    goal: &goal,
                    check: &quote!([proof]"::check"),
                };
                if decl.kind() == K::EnumItem {
                    input.tag_reader(&ctx, &receiver).unwrap_or_else(|| {
                        input.byte_class(key, &path, &receiver, &logical, &mem, &goal)
                    })
                } else {
                    input.record_reader(&ctx, &receiver, key == "bytes.from")
                }
            };
            generate(&mut suffix, item, at, what);
        }
        let first = direct
            .first()
            .map(|d| d.3)
            .or_else(|| model.first().map(|m| m.1))
            .or(byte_site);
        for (relation, path, id, at) in direct {
            let what = format!(
                "the `{}` implementation derived for `{name}`",
                world.item(id).name
            );
            if relation == DECIDABLE_EQ {
                let item = input.decidable_eq(&path, &receiver, None);
                generate(&mut suffix, item, at, what);
                continue;
            }
            if relation == DROP {
                generate(&mut suffix, input.drop(&path, &receiver), at, what);
                continue;
            }
            if relation == FUNGIBLE {
                let item = input.fungible(&path, &receiver, &std_name("equal"));
                generate(&mut suffix, item, at, what);
                continue;
            }
            let laws = template::Laws {
                refute: &refute,
                model_of: None,
            };
            let numbers = (numbered && relation == "cmp.partial_eq").then_some(&numbers);
            if numbers.is_some() {
                imports.insert(
                    "renumber",
                    quote!("use foundation::logical::renumber as" [renumber] ";"),
                );
                imports.entry("model").or_insert_with(use_model_of);
            }
            let item = input.expand(relation, &path, &receiver, &path, &laws, numbers);
            generate(&mut suffix, item, at, what);
        }
        for (relation, at) in model {
            let Some(trait_id) = world.lang_item(relation) else {
                continue;
            };
            let path = import(world, trait_id, &prefix, &mut imports);
            imports.entry("model").or_insert_with(use_model_of);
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
                refute: &refute,
                model_of: Some(&model_of),
            };
            let item = input.expand(relation, &path, &target, &bound, &laws, None);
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
        return None;
    }
    let base = output.text_len();
    output.splice(&suffix);
    let file = &mut world.files[id.0 as usize];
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
    if file
        .text
        .extend(|text| output.append_in_mode(&mut file.parsed.tree, text, organized))
        .is_err()
    {
        file.parsed.diags.push(proverb_syntax::Diagnostic::new(
            crate::codes::UNRESOLVED,
            "cannot generate implementations for this declaration",
            file.parsed.tree.root().span(),
            "write the implementation explicitly",
        ));
        return None;
    }
    file.expanded_derives = expanded.into_boxed_slice();
    file.expansion = Some(Expansion { written, origins });
    companions.then_some(written)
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

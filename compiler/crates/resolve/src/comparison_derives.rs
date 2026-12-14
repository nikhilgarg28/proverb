//! Comparison derives are ordinary implementations. Append only to the
//! selected module tree, so disabled items stay disabled and the indices
//! of handwritten declarations and their source spans are unchanged.
use crate::{Def, FileId, World};
use proverb_syntax::{Kind as K, Node};
use std::fmt::Write;

const RELATIONS: [&str; 2] = ["PartialEquiv", "Equiv"];

pub(super) fn expand(world: &mut World, done: usize) {
    for i in done..world.files.len() {
        let file = &world.files[i];
        if world.in_std(file.module)
            || !file.text.contains("derive")
            || !file.parsed.diags.is_empty()
        {
            continue;
        }
        let text = &file.text;
        let mut suffix = String::new();
        let mut expanded = vec![];
        let mut imports = std::collections::BTreeSet::new();
        let mut names = None;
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
            let mut direct = Vec::new();
            let mut model = Vec::new();
            for attr in decl.children().filter(|n| n.kind() == K::Attr) {
                let words = attr.children().map(|c| c.text(text)).collect::<String>();
                if let Some(list) = words
                    .strip_prefix("#[model(derive(")
                    .and_then(|s| s.strip_suffix("))]"))
                {
                    model.extend(
                        list.split(',')
                            .filter_map(|s| RELATIONS.into_iter().find(|&r| r == s)),
                    );
                }
            }
            if let Some(bounds) = decl.child(K::Bounds) {
                for b in bounds.children().filter(|n| n.kind() == K::Bound) {
                    let Some(path) = b.child(K::PathType) else {
                        continue;
                    };
                    if matches!(path.text(text), "Copy" | "Logical" | "Discard") {
                        continue;
                    }
                    let names =
                        names.get_or_insert_with(|| crate::resolve::file(world, FileId(i as u32)));
                    let Some(Def::Item(id)) = names
                        .uses
                        .iter()
                        .rev()
                        .find(|u| (path.index()..path.end_index()).contains(&u.at))
                        .map(|u| u.def)
                    else {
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
                                match RELATIONS.into_iter().find(|r| *r == bound.text(text)) {
                                    Some(r) => model.push(r),
                                    None => complete = false,
                                }
                            }
                        }
                        if complete && model.len() > start {
                            expanded.push(b.index());
                        }
                    }
                    if world.is_model_relation(id)
                        || world.is_std_item(id, "cmp", "PartialEq")
                        || world.is_std_item(id, "cmp", "Eq")
                    {
                        direct.push((world.item(id).name.as_str(), path.text(text)));
                        if b.child(K::DeriveArgs).is_none() {
                            expanded.push(b.index());
                        }
                    }
                }
            }
            if direct.is_empty() && model.is_empty() {
                continue;
            }
            let params: Vec<_> = decl
                .child(K::Generics)
                .into_iter()
                .flat_map(|g| g.children())
                .filter(|p| p.kind() == K::GenericParam)
                .filter_map(|p| Some((p.child(K::Ident)?.text(text), p)))
                .collect();
            let args = if params.is_empty() {
                String::new()
            } else {
                format!(
                    "<{}>",
                    params.iter().map(|p| p.0).collect::<Vec<_>>().join(", ")
                )
            };
            let ty = format!("{name}{args}");
            // Aliases belong to the module. Use the declared type as
            // their identity, independent of input order and of files
            // added before this one. The length separates prefix names.
            let mut prefix = format!("ProverbComparison{}X{name}X", name.len());
            while world
                .module(file.module)
                .files
                .iter()
                .any(|&other| world.file(other).text.contains(&prefix))
            {
                prefix.push('X');
            }
            for (relation, path, projected) in direct
                .into_iter()
                .map(|(r, p)| (r, p.to_owned(), false))
                .chain(model.into_iter().map(|r| (r, format!("{prefix}{r}"), true)))
            {
                let runtime = matches!(relation, "PartialEq" | "Eq");
                let receiver = if projected {
                    for item in [relation, "ModelOf"] {
                        imports.insert(format!("use std::logical::{item} as {prefix}{item};"));
                    }
                    format!("{prefix}ModelOf<{ty}>")
                } else {
                    ty.clone()
                };
                let bound = if projected && !params.is_empty() {
                    let item = if relation == "PartialEquiv" {
                        "PartialEq"
                    } else {
                        "Eq"
                    };
                    imports.insert(format!("use std::cmp::{item} as {prefix}{item};"));
                    format!("{prefix}{item}")
                } else {
                    path.clone()
                };
                let generics = if params.is_empty() {
                    String::new()
                } else {
                    let declarations = params
                        .iter()
                        .map(|(_, p)| {
                            let sep = if p.child(K::Bounds).is_some() {
                                " + "
                            } else {
                                ": "
                            };
                            let declaration = if let Some(eq) = p.child(K::Eq) {
                                &text[p.span().start as usize..eq.span().start as usize]
                            } else {
                                p.text(text)
                            };
                            format!("{declaration}{sep}{bound}")
                        })
                        .collect::<Vec<_>>()
                        .join(", ");
                    format!("<{declarations}>")
                };
                let constraints = decl.child(K::WhereClause).map_or("", |w| w.text(text));
                writeln!(
                    suffix,
                    "impl{generics} {path} for {receiver} {constraints} {{"
                )
                .unwrap();
                if matches!(relation, "PartialEq" | "PartialEquiv") {
                    let body = compare(decl, text, name, runtime.then_some(path.as_str()));
                    if runtime {
                        writeln!(suffix,"fn eq(&self, other: &Self) -> (r: bool) gives(@(r <==> self == other)) {{ {body} }}").unwrap();
                    } else {
                        writeln!(
                            suffix,
                            "logic fn equiv(a: Self, b: Self) -> Prop {{ {body} }}"
                        )
                        .unwrap();
                    }
                }
                suffix.push_str("}\n");
            }
        }
        if suffix.is_empty() {
            continue;
        }
        let mut source = String::from("\n");
        for import in imports {
            writeln!(source, "{import}").unwrap();
        }
        source.push_str(&suffix);
        let generated = proverb_syntax::parse(&source);
        let file = &mut world.files[i];
        if !generated.diags.is_empty() {
            file.parsed.diags.push(proverb_syntax::Diagnostic::new(
                crate::codes::UNRESOLVED,
                "cannot derive comparison for this declaration",
                file.parsed.tree.root().span(),
                "write the implementation explicitly",
            ));
            continue;
        }
        file.expanded_derives = expanded.into_boxed_slice();
        file.comparison_start = Some(file.parsed.tree.len() as u32);
        file.parsed
            .tree
            .append_items(&generated.tree, file.text.len() as u32);
        file.text.push_str(&source);
    }
}

fn compare(decl: Node<'_>, text: &str, name: &str, runtime_trait: Option<&str>) -> String {
    // Use the resolved derive path, including an import alias. Each field
    // supplies the same comparison contract even when its operator would
    // lower directly to a primitive, or it has an inherent method named eq.
    let comparison = |left: String, right: String| match runtime_trait {
        Some(path) => format!("{path}::eq(&{left}, &{right})"),
        None => format!("{left} == {right}"),
    };
    let runtime = runtime_trait.is_some();
    let (a, b) = if runtime {
        ("self", "other")
    } else {
        ("a", "b")
    };
    // Boolean literals lift to propositions in the logical implementation.
    // Both matches then reduce to the same value on tag-only branches.
    let and = |terms: Vec<String>| {
        if terms.is_empty() {
            "true".to_owned()
        } else {
            terms.join(" && ")
        }
    };
    if let Some(variants) = decl.child(K::VariantList) {
        let mut arms = Vec::new();
        for v in variants.children().filter(|n| n.kind() == K::Variant) {
            let Some(tag) = v.child(K::Ident) else {
                continue;
            };
            let count = v
                .child(K::TupleType)
                .map_or(0, |t| t.children().filter(|c| !c.is_token()).count());
            let pattern = |side: &str| {
                let mut pat = format!("{name}::{}", tag.text(text));
                if count > 0 {
                    pat.push_str(&format!(
                        "({})",
                        (0..count)
                            .map(|i| format!("{side}{i}"))
                            .collect::<Vec<_>>()
                            .join(", ")
                    ))
                }
                pat
            };
            let same = and((0..count)
                .map(|i| comparison(format!("a{i}"), format!("b{i}")))
                .collect());
            let other = if variants
                .children()
                .filter(|n| n.kind() == K::Variant)
                .count()
                > 1
            {
                ", _ => false".to_owned()
            } else {
                String::new()
            };
            let borrow = if runtime { "&" } else { "" };
            arms.push(format!(
                "{} => match {borrow}{b} {{ {} => {same}{other} }}",
                pattern("a"),
                pattern("b")
            ));
        }
        let borrow = if runtime { "&" } else { "" };
        return format!("match {borrow}{a} {{ {} }}", arms.join(", "));
    }
    let fields = decl
        .children()
        .filter(|n| matches!(n.kind(), K::FieldList | K::TupleFieldList))
        .flat_map(|l| l.children())
        .filter(|f| matches!(f.kind(), K::Field | K::TupleField))
        .enumerate()
        .filter(|(_, f)| f.child(K::ProofType).is_none())
        .map(|(i, f)| {
            let key = f
                .child(K::Ident)
                .map_or_else(|| i.to_string(), |n| n.text(text).to_owned());
            comparison(format!("{a}.{key}"), format!("{b}.{key}"))
        })
        .collect();
    and(fields)
}

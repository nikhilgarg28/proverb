//! `cargo xtask std`: the files of the standard library made from a
//! template, one for each integer type.
//!
//! `std/prim/int.template` is Proverb with placeholders. Each placeholder
//! is a name in braces:
//!
//! | | |
//! |---|---|
//! | `{T}` | the type |
//! | `{Name}` | the capitalized type suffix, such as U8 or Isize |
//! | `{W}`, `{W1}` | its width in bits, and one less |
//! | `{BYTES}` | its width in bytes |
//! | `{U}`, `{S}` | the unsigned and the signed type of its width |
//! | `{MIN}`, `{MAX}` | its least and greatest values |
//! | `{M}` | its model: `Nat` if unsigned, `Int` if signed |
//!
//! A line `#signed`, `#unsigned` or `#u8` selects the corresponding types,
//! and `#end` ends them. A line `#truncate` stands for the impls of
//! `Truncate<S>` for the type from every integer type `S`, which differ by
//! the widths of both. A line that starts with `//#` is a note in the
//! template and is not copied.
//!
//! The two `std/num` templates use the same `//#each` convention as ranges.
//! `std/ops/range.template` makes the one file `std/ops/range.prvb`: its
//! lines before `//#each` once, then the lines after it once for each
//! integer type, with the same placeholders.
//!
//! `std/tuple/tuple.prvb` holds the comparison traits for `()` and for tuples
//! of 1 to [`TUPLE_ARITY`] components (`gen.std.tuple-impl`, RFC 0064). Its
//! text is written by [`tuples`] below, since each arity differs only in
//! how many components it lists.

use std::fs;
use std::path::{Path, PathBuf};

/// The integer types, with their widths and whether they are signed.
/// On-disk size declarations use the 64-bit instance; package loading
/// specializes them from the same template for the selected target.
const INTS: &[(&str, u32, bool)] = &[
    ("u8", 8, false),
    ("u16", 16, false),
    ("u32", 32, false),
    ("u64", 64, false),
    ("u128", 128, false),
    ("usize", 64, false),
    ("i8", 8, true),
    ("i16", 16, true),
    ("i32", 32, true),
    ("i64", 64, true),
    ("i128", 128, true),
    ("isize", 64, true),
];

fn dir(root: &Path) -> PathBuf {
    root.join("std/prim")
}

/// Every generated file, by its path, with what it should hold.
pub fn render(root: &Path) -> Result<Vec<(PathBuf, String)>, String> {
    let path = dir(root).join("int.template");
    let template = fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut generated: Vec<_> = INTS
        .iter()
        .map(|&(name, width, signed)| {
            (
                dir(root).join(format!("{name}.prvb")),
                proverb_std::integer_instance(&template, name, width, signed),
            )
        })
        .collect();
    let names: Vec<_> = INTS
        .iter()
        .map(|(name, _, _)| format!("prim/{name}.prvb"))
        .collect();
    let combined = proverb_std::combined_primitives(
        names
            .iter()
            .zip(&generated)
            .map(|(path, (_, text))| (path.as_str(), text.as_str())),
    );
    generated.push((root.join("std/prim.prvb"), combined));
    for module in ["iter", "ascii", "num"] {
        let mut part = |name: &str| -> Result<String, String> {
            let stem = format!("std/{module}/{name}");
            if module == "num" {
                let (path, source) = each_integer(root, &stem)?;
                generated.push((path, source.clone()));
                Ok(source)
            } else {
                let path = root.join(format!("{stem}.prvb"));
                fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))
            }
        };
        let api = part("api")?;
        let body = part("body")?;
        generated.push((
            root.join(format!("std/{module}/{module}.prvb")),
            loose_module(module, &api, &body)?,
        ));
    }
    generated.push(each_integer(root, "std/ops/range")?);
    generated.push((root.join("std/tuple/tuple.prvb"), tuples()));
    // Format only finished files, after all template substitutions. The
    // compiler's target-specific expansion stays independent of the printer.
    for (path, source) in &mut generated {
        *source = proverb_fmt::format_source(source, proverb_fmt::SourceKind::Module)
            .map_err(|e| format!("cannot format {}: {e:?}", path.display()))?;
    }
    Ok(generated)
}

/// Loose packages have no module declarations and cannot pair spec and
/// impl files. Fill open method bodies for that layout only. The manifest
/// loader checks the actual pair, including both copies of each signature.
/// Restrict this conversion to impl blocks with identical written heads.
fn loose_module(module: &str, api: &str, body: &str) -> Result<String, String> {
    use proverb_syntax::{Kind as K, parse_module};
    let mut bodies = std::collections::BTreeMap::new();
    let sources = if module == "num" {
        "api.template and body.template"
    } else {
        "api.prvb and body.prvb"
    };
    let mut merged =
        format!("// Generated by `cargo xtask std` for loose packages. Edit {sources}.\n\n");
    for (name, source) in [("body.prvb", body), ("api.prvb", api)] {
        let path = Path::new(module).join(name);
        let parsed = parse_module(source);
        if !parsed.diags.is_empty() {
            return Err(format!(
                "cannot parse {}: {:?}",
                path.display(),
                parsed.diags
            ));
        }
        let mut start = 0;
        for block in parsed.tree.root().children().filter(|n| !n.is_token()) {
            let (head, methods) = match block.kind() {
                K::FnItem => ("", vec![block]),
                K::ImplItem => {
                    let list = block.child(K::ItemList).ok_or("missing impl contents")?;
                    let head =
                        source[block.span().start as usize..list.span().start as usize].trim();
                    (
                        head,
                        list.children().filter(|n| n.kind() == K::FnItem).collect(),
                    )
                }
                _ if name == "body.prvb" => {
                    return Err("unexpected item in module implementation".into());
                }
                _ => continue,
            };
            for method in methods {
                let id = method
                    .child(K::Ident)
                    .ok_or("missing method name")?
                    .text(source);
                let key = format!("{head}::{id}");
                if name == "body.prvb" {
                    let body = method.child(K::Block).ok_or("missing method body")?;
                    if bodies
                        .insert(key.clone(), body.text(source).to_owned())
                        .is_some()
                    {
                        return Err(format!("duplicate implementation of {key}"));
                    }
                } else if let Some(end) = method.child(K::Semi) {
                    merged.push_str(&source[start..end.span().start as usize]);
                    merged.push(' ');
                    merged.push_str(
                        &bodies
                            .remove(&key)
                            .ok_or_else(|| format!("no implementation of {key}"))?,
                    );
                    start = end.span().end as usize;
                }
            }
        }
        if name == "api.prvb" {
            merged.push_str(&source[start..]);
        }
    }
    if let Some(key) = bodies.keys().next() {
        return Err(format!("no open declaration for {key}"));
    }
    Ok(merged)
}

/// The largest tuple std compares (`gen.std.tuple-impl`, RFC 0064). The
/// type checker gives no comparisons past it either.
const TUPLE_ARITY: usize = 12;

/// `std/tuple/tuple.prvb`: `PartialEq`, `Eq`, `PartialOrd` and `Ord` for `()`
/// and for each tuple of 1 to [`TUPLE_ARITY`] components. Equality compares
/// the components in order; the orders are lexicographic, stopping at the
/// first component that is not equal.
fn tuples() -> String {
    let mut out = String::from(
        "// Generated by `cargo xtask std`: do not edit.\n\
         \n\
         // The comparison traits for `()` and for tuples of 1 to 12 components\n\
         // (`gen.std.tuple-impl`, RFC 0064). A longer tuple has none of them.\n\
         // Equality compares the components in order; `partial_cmp` and `cmp`\n\
         // are lexicographic, deciding at the first component that differs.\n\
         \n\
         use std::cmp::{PartialEq, Eq, PartialOrd, Ord, Ordering};\n\
         use std::logical::{PartialEquiv, Equiv};\n\
         use std::option::Option;\n",
    );
    for n in 0..=TUPLE_ARITY {
        out.push('\n');
        out.push_str(&tuple_impls(n));
    }
    out
}

fn tuple_impls(n: usize) -> String {
    let names = |p: &str| (0..n).map(|i| format!("{p}{i}")).collect::<Vec<_>>();
    let tuple = |items: &[String]| match items {
        [one] => format!("({one},)"),
        _ => format!("({})", items.join(", ")),
    };
    let ty = tuple(&names("A"));
    // `impl<A0: ?Discard + B, ..> Trait for (A0, ..) {`, the parameters one
    // to a line once they would not fit on one
    let head = |bound: &str, interface: &str| {
        let params: Vec<_> = names("A")
            .iter()
            .map(|a| format!("{a}: ?Discard + {bound}"))
            .collect();
        match n {
            0 => format!("impl {interface} for {ty} {{"),
            1..=2 => format!("impl<{}> {interface} for {ty} {{", params.join(", ")),
            _ => format!(
                "impl<\n{}> {interface} for {ty} {{",
                params
                    .iter()
                    .map(|p| format!("    {p},\n"))
                    .collect::<String>()
            ),
        }
    };
    // the body, inside both operands taken apart as `Option`'s impls do
    let body = |inner: Vec<String>, left: &str, right: &str| -> String {
        let mut lines = Vec::new();
        if n == 0 {
            lines.extend(inner);
        } else {
            lines.push(format!("match {left} {{"));
            lines.push(format!("    {} => match {right} {{", tuple(&names("a"))));
            lines.push(format!("        {} => {}", tuple(&names("b")), inner[0]));
            lines.extend(inner[1..].iter().map(|l| format!("        {l}")));
            lines.push("    },".to_string());
            lines.push("}".to_string());
        }
        lines.iter().map(|l| format!("        {l}\n")).collect()
    };
    let eq = match n {
        0 => vec!["true".to_string()],
        _ => {
            let mut lines = vec!["a0 == b0".to_string()];
            lines.extend((1..n).map(|i| format!("    && a{i} == b{i}")));
            lines
        }
    };
    // lexicographic: the first component that is not equal decides
    let lex = |call: &str, equal: &str| -> Vec<String> {
        if n == 0 {
            return vec![equal.to_string()];
        }
        let last = n - 1;
        let mut lines = Vec::new();
        for i in 0..last {
            let arm = if i == 0 {
                String::new()
            } else {
                format!("{equal} => ")
            };
            lines.push(format!(
                "{}{arm}match a{i}.{call}(&b{i}) {{",
                "    ".repeat(i)
            ));
        }
        let arm = if last == 0 {
            String::new()
        } else {
            format!("{equal} => ")
        };
        let end = if last == 0 { "" } else { "," };
        lines.push(format!(
            "{}{arm}a{last}.{call}(&b{last}){end}",
            "    ".repeat(last)
        ));
        for i in (0..last).rev() {
            let pad = "    ".repeat(i);
            lines.push(format!("{pad}    c => c,"));
            lines.push(format!("{pad}}}{}", if i == 0 { "" } else { "," }));
        }
        lines
    };
    let relation = if n == 0 {
        "        a === b\n".to_string()
    } else {
        let terms = (0..n)
            .map(|i| format!("a.{i} == b.{i}"))
            .collect::<Vec<_>>();
        format!("        {}\n", terms.join("\n            && "))
    };
    let partial = lex("partial_cmp", "Some(Ordering::Equal)");
    let total = lex("cmp", "Ordering::Equal");
    format!(
        "{relation_head}\n\
         \x20   logic fn equiv(a: Self, b: Self) -> Prop\n\
         \x20   {{\n{relation}    }}\n\
         }}\n\
         \n\
         {eq_head}\n\
         \x20   fn eq(&self, other: &Self) -> (r: bool)\n\
         \x20       gives(@(r <==> self == other))\n\
         \x20   {{\n{eq_body}    }}\n\
         }}\n\
         \n\
         {reflexive_head}}}\n\
         {eqv_head}}}\n\
         \n\
         {po_head}\n\
         \x20   fn partial_cmp(&self, other: &Self) -> (r: Option<Ordering>)\n\
         \x20   {{\n{po_body}    }}\n\
         }}\n\
         \n\
         {o_head}\n\
         \x20   fn cmp(&self, other: &Self) -> (r: Ordering)\n\
         \x20       gives(@(match r {{ Ordering::Equal => self == other, _ => !(self == other) }}))\n\
         \x20   {{\n{o_body}    }}\n\
         }}\n",
        relation_head = head("PartialEquiv", "PartialEquiv"),
        eq_head = head("PartialEq", "PartialEq"),
        reflexive_head = head("Equiv", "Equiv"),
        eqv_head = head("Eq", "Eq"),
        po_head = head("PartialOrd", "PartialOrd"),
        o_head = head("Ord", "Ord"),
        eq_body = body(eq, "&self", "&other"),
        po_body = body(partial, "&self", "&other"),
        o_body = body(total, "&self", "&other"),
    )
}

/// `<stem>.prvb` from `<stem>.template`: the head, then the part after
/// `//#each` for each integer type.
fn each_integer(root: &Path, stem: &str) -> Result<(PathBuf, String), String> {
    let path = root.join(format!("{stem}.template"));
    let template = fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let (head, each) = template
        .split_once("//#each\n")
        .ok_or_else(|| format!("{}: no `//#each` line", path.display()))?;
    let name = path.file_name().unwrap_or_default().to_string_lossy();
    let mut out =
        format!("// Generated by `cargo xtask std` from `{name}`: do not edit.\n\n{head}");
    for &(ty, width, signed) in INTS {
        let instance = proverb_std::integer_instance(each, ty, width, signed);
        // the instance's own generated-file line is this file's
        out.push_str(
            instance
                .split_once("\n\n")
                .map_or(&instance[..], |(_, rest)| rest),
        );
    }
    Ok((root.join(format!("{stem}.prvb")), out))
}

/// Write the generated files.
pub fn write(root: &Path) -> bool {
    match render(root) {
        Ok(files) => {
            for (path, text) in &files {
                if let Err(e) = fs::write(path, text) {
                    eprintln!("error: cannot write {}: {e}", path.display());
                    return false;
                }
            }
            println!(
                "std: {} files from integer and range templates, module specs and tuple arities",
                files.len()
            );
            true
        }
        Err(e) => {
            eprintln!("error: {e}");
            false
        }
    }
}

/// The generated files that are missing or differ from what the template
/// makes, for `cargo xtask check`.
pub fn stale(root: &Path) -> Vec<String> {
    match render(root) {
        Ok(files) => files
            .into_iter()
            .filter(|(path, text)| fs::read_to_string(path).ok().as_deref() != Some(text))
            .map(|(path, _)| {
                path.strip_prefix(root)
                    .unwrap_or(&path)
                    .display()
                    .to_string()
            })
            .collect(),
        Err(e) => vec![e],
    }
}

/// Where the compiler's table of the prelude and the specification's
/// (`mod.prelude`) differ: a name each has that the other has not, or has
/// in another module.
pub fn prelude_differs(root: &Path) -> Vec<String> {
    let spec = fs::read_to_string(root.join("spec/16-modules.md")).unwrap_or_default();
    let mut lines = spec.lines().skip_while(|l| l.trim() != "r[mod.prelude]");
    let mut written = std::collections::BTreeSet::new();
    let mut in_table = false;
    for line in lines.by_ref().skip(1) {
        let line = line.trim();
        if !line.starts_with('|') {
            if in_table {
                break;
            }
            continue;
        }
        in_table = true;
        let cells: Vec<&str> = line.trim_matches('|').split('|').map(str::trim).collect();
        let [names, module] = cells.as_slice() else {
            continue;
        };
        let Some(module) = module
            .strip_prefix("`std::")
            .and_then(|m| m.strip_suffix('`'))
        else {
            continue;
        };
        for name in names.split(',').map(|n| n.trim().trim_matches('`')) {
            written.insert((name.to_string(), module.to_string()));
        }
    }
    let compiler: std::collections::BTreeSet<(String, String)> = proverb_resolve::names::PRELUDE
        .iter()
        .map(|(n, m)| (n.to_string(), m.to_string()))
        .collect();
    let mut out = Vec::new();
    if written.is_empty() {
        out.push("the table of `mod.prelude` was not found".to_string());
    }
    for (n, m) in written.difference(&compiler) {
        out.push(format!(
            "`mod.prelude` has `{n}` in `std::{m}`, and the compiler's prelude (compiler/crates/resolve/src/names.rs) does not"
        ));
    }
    for (n, m) in compiler.difference(&written) {
        out.push(format!(
            "the compiler's prelude has `{n}` in `std::{m}`, and `mod.prelude` does not"
        ));
    }
    out
}

#[test]
fn formatted_integer_modules_mix_with_target_specializations() {
    use proverb_target::{Endian, PointerWidth, Target};
    // On a little-endian 32-bit target only usize/isize are regenerated.
    // Their imports must agree byte-for-byte with the shipped instances.
    for endian in [Endian::Little, Endian::Big] {
        let mut files: Vec<_> = proverb_std::FILES
            .iter()
            .map(|&(p, s)| (p.to_owned(), s.to_owned()))
            .collect();
        proverb_std::specialize(&mut files, Target::new(PointerWidth::W32, endian));
        let (_, combined) = files.iter().find(|(p, _)| p == "prim.prvb").unwrap();
        assert!(combined.contains("4294967295usize"));
        assert!(proverb_syntax::parse_module(combined).diags.is_empty());
    }
}

#[test]
fn stable_iterator_methods_have_declarations_and_proverb_calls() {
    use proverb_syntax::{Kind as K, parse_direct_captures};
    use std::collections::BTreeSet;
    // Rust 1.100.1 std::iter::Iterator, including next. Exclude nightly APIs.
    // This is a surface check. The integration tests exercise semantics.
    let stable = "next size_hint count last nth step_by chain zip map for_each filter
        filter_map enumerate peekable skip_while take_while map_while skip take scan
        flat_map flatten fuse inspect by_ref collect partition try_fold try_for_each
        fold reduce all any find find_map position rposition max min max_by_key max_by
        min_by_key min_by rev unzip copied cloned cycle sum product cmp partial_cmp
        eq ne lt le gt ge is_sorted is_sorted_by is_sorted_by_key";
    let names = |source: &'static str, kind| {
        let parsed = parse_direct_captures(source);
        assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
        parsed
            .tree
            .all()
            .filter(|n| n.kind() == kind)
            .filter_map(|n| n.child(K::Ident).map(|t| t.text(source).to_owned()))
            .collect::<BTreeSet<_>>()
    };
    // A wrapper-only declaration must not satisfy this inventory.
    let api = include_str!("../../../std/iter/api.prvb");
    let tree = parse_direct_captures(api);
    let members = tree
        .tree
        .all()
        .find(|n| {
            n.kind() == K::TraitItem
                && n.child(K::Ident)
                    .is_some_and(|id| id.text(api) == "Iterator")
        })
        .unwrap()
        .child(K::ItemList)
        .unwrap();
    let declarations = members
        .children()
        .filter(|n| n.kind() == K::FnItem)
        .filter_map(|n| n.child(K::Ident).map(|id| id.text(api)))
        .collect::<BTreeSet<_>>();
    let mut calls = BTreeSet::new();
    for source in [
        include_str!("../../../examples/iterators/tests/defaults.prvb"),
        include_str!("../../../examples/iterators/tests/std_chain.prvb"),
        include_str!("../../../examples/iterators/tests/combinators.prvb"),
        include_str!("../../../examples/iterators/tests/sources.prvb"),
    ] {
        calls.extend(names(source, K::MethodCall));
    }
    for name in stable.split_whitespace() {
        assert!(
            declarations.contains(name),
            "missing declaration for {name}"
        );
        assert!(calls.contains(name), "missing Proverb call for {name}");
    }
}

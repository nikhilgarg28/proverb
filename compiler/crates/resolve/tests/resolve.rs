//! Name resolution against packages written for it, against the litmus
//! programs, and against damaged programs.

#[path = "common/fixture.rs"]
mod fixture;
use proverb_resolve::{PackageSource, codes, resolve};
use std::fs;
use std::path::{Path, PathBuf};

fn here() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn sorted(dir: &Path) -> Vec<PathBuf> {
    let mut all: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .map(|e| e.unwrap().path())
        .collect();
    all.sort();
    all
}

fn bless() -> bool {
    std::env::var_os("BLESS").is_some()
}

/// Compare what was produced with what is recorded, or record it.
fn recorded(path: &Path, produced: &str, wrong: &mut Vec<String>) {
    if bless() {
        fs::write(path, produced).unwrap();
    } else if fs::read_to_string(path).unwrap_or_default() != produced {
        wrong.push(format!(
            "== {}: recorded and produced differ; produced:\n{produced}",
            path.display()
        ));
    }
}

/// Each directory of `tests/ui` holds one or more packages, each a
/// directory. Its errors are recorded in `errors.txt`, and if there is a
/// `names.txt`, what every name refers to. Run with `BLESS=1` to record
/// what is produced now; read the difference before committing it.
#[test]
fn packages_resolve_as_recorded() {
    let mut wrong = Vec::new();
    let mut seen = Vec::new();
    for case in sorted(&here().join("tests/ui")) {
        let sources: Vec<PackageSource> = sorted(&case)
            .into_iter()
            .filter(|p| p.is_dir())
            .map(|dir| {
                let mut source = fixture::read(&dir).unwrap();
                // as the packages would be named from where they are kept
                source.shown_under = source.name.clone();
                source
            })
            .collect();
        assert!(!sources.is_empty(), "{} has no package", case.display());
        let resolved = resolve(sources);
        for f in &resolved.files {
            seen.extend(f.diags.iter().map(|d| d.code));
        }
        recorded(&case.join("errors.txt"), &resolved.render(), &mut wrong);
        let names = case.join("names.txt");
        if names.exists() {
            recorded(&names, &resolved.dump(), &mut wrong);
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    // A glob, an unused import and the module spec rules are reported only
    // in packages organized in modules: their pages' examples show them
    // (`cli_diagnostic_pages_are_executable_examples`).
    let organized = [
        codes::GLOB_IMPORT,
        codes::UNUSED_IMPORT,
        codes::SPEC_PAIRING,
        codes::SPEC_ITEMS,
        codes::SPEC_CLOSED,
        codes::SPEC_FINAL,
        codes::SPEC_RESTATE,
        codes::SPEC_PRIVATE,
        codes::SPEC_COMPLETE,
        codes::INCOMPLETE_CRATE,
        codes::INCOMPLETE_MODULE,
    ];
    for code in codes::ALL.iter().filter(|c| !organized.contains(c)) {
        assert!(seen.contains(code), "no case in tests/ui produces {code}");
    }
}

fn litmus() -> Vec<PathBuf> {
    fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
        for path in sorted(dir) {
            if path.is_dir() {
                walk(&path, out);
            } else if path.extension().is_some_and(|e| e == "prvb") {
                out.push(path);
            }
        }
    }
    let mut out = Vec::new();
    walk(&here().join("../../../litmus"), &mut out);
    assert!(out.len() >= 110);
    out
}

/// Each litmus program is a package, of one file unless it marks others
/// with `// file:`. Most resolve with no
/// error. `tests/litmus.txt` records the rest: the names each uses and
/// never declares, and any other error. A program leaves the list when it
/// is completed; none should join it.
#[test]
fn the_litmus_programs_resolve_as_recorded() {
    let paths = litmus();
    // Select the declarations for this target before collecting names.
    // Two definitions for opposite byte orders never coexist in a build.
    let configuration = proverb_resolve::organization::standard_configuration(false);
    // `resolving_beside_the_prefix_is_resolving_with_the_library` holds this
    // way of resolving to the one that starts from the library's source.
    let prefix = proverb_resolve::StdPrefix::new(proverb_target::Target::host(), 0);
    // the programs are independent: several at a time, read in order
    let lines = proverb_resolve::in_parallel(paths.len(), 0, |i| {
        // a program of several files marks each with `// file:`
        let text = fs::read_to_string(&paths[i]).unwrap();
        let sources = PackageSource::from_example(&text);
        let parsed = proverb_resolve::parse_all(&sources, 1)
            .into_iter()
            .zip(sources.iter().flat_map(|p| &p.files))
            .map(|(mut file, (_, source))| {
                // This inventory covers the parser and resolver. Attribute
                // validation is checked with the complete pipeline in testkit.
                let syntax = std::mem::take(&mut file.diags);
                let mut selected =
                    proverb_syntax::configuration::select(file, source, &configuration);
                selected.diags = syntax;
                selected
            })
            .collect();
        let resolved = proverb_resolve::resolve_beside(&prefix, sources, parsed, 1);
        let mut found: Vec<String> = Vec::new();
        for d in resolved.files.iter().flat_map(|f| &f.diags) {
            found.push(if d.code == codes::UNRESOLVED {
                d.message.split('`').nth(1).unwrap_or("?").to_string()
            } else {
                d.code.to_string()
            });
        }
        (!found.is_empty()).then(|| {
            let name = paths[i]
                .strip_prefix(here().join("../../../litmus"))
                .unwrap();
            format!("{}: {}\n", name.display(), found.join(" "))
        })
    });
    let out: String = lines.into_iter().flatten().collect();
    let mut wrong = Vec::new();
    recorded(&here().join("tests/litmus.txt"), &out, &mut wrong);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A program cut short anywhere is still resolved to the end.
#[test]
fn damaged_programs_are_resolved() {
    let mut seed = 3u64;
    let mut below = |n: usize| {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((seed >> 33) as usize) % n.max(1)
    };
    let mut damaged = Vec::new();
    for path in litmus() {
        let text = fs::read_to_string(&path).unwrap();
        for _ in 0..12 {
            let mut cut = below(text.len());
            while !text.is_char_boundary(cut) {
                cut -= 1;
            }
            // the start, and the end moved to the front
            damaged.push(text[..cut].to_string());
            damaged.push(format!("{}{}", &text[cut..], &text[..cut]));
        }
    }
    // a package for each, many at a time beside one standard library
    for batch in damaged.chunks(200) {
        let resolved = resolve(
            batch
                .iter()
                .enumerate()
                .map(|(i, text)| PackageSource {
                    layout: Default::default(),
                    name: format!("p{i}"),
                    standard: false,
                    shown_under: String::new(),
                    files: vec![("f.prvb".to_string(), text.clone().into())],
                })
                .collect(),
        );
        // every error can be shown
        let _ = resolved.render();
        let _ = resolved.dump();
    }
}

/// The standard library has every name the compiler expects of it: each
/// name of the prelude, each module named, and no name both declared in
/// its source and known to the compiler with none.
#[test]
fn the_standard_library_has_what_the_compiler_expects() {
    use proverb_resolve::names::{BUILTIN, PLANNED, PRELUDE};
    let resolved = resolve(Vec::new());
    let w = &resolved.world;
    assert!(w.std.is_some(), "the standard library is loaded");
    let errors = resolved.render();
    assert!(errors.is_empty(), "{errors}");
    for (name, module) in PRELUDE {
        assert!(
            w.prelude.contains_key(name),
            "the prelude's `{name}` is not found in `std::{module}`"
        );
    }
    for (name, module, _) in BUILTIN.iter().chain(PLANNED) {
        let m = w
            .std_module(module)
            .unwrap_or_else(|| panic!("`std::{module}` has no source"));
        assert!(
            !w.module(m).names.contains_key(*name),
            "`std::{module}` declares `{name}`, which the compiler also knows with no declaration"
        );
    }
}

/// The accepted name-binding corpus must resolve without name errors.
/// Type-only rejections are asserted in the type checker suite.
#[test]
fn accepted_name_binding_litmus_has_no_resolution_errors() {
    for path in litmus().into_iter().filter(|p| {
        p.to_string_lossy().contains("name-binding/")
            && p.to_string_lossy().ends_with(".accept.prvb")
    }) {
        let text = fs::read_to_string(&path).unwrap();
        let resolved = resolve(PackageSource::from_example(&text));
        assert!(
            resolved.files.iter().all(|f| f.diags.is_empty()),
            "{}: {}",
            path.display(),
            resolved.render()
        );
    }
}

#[test]
fn explicit_package_name_survives_relocation_and_rejects_invalid_metadata() {
    let root = std::env::temp_dir().join(format!("proverb-names-{}", std::process::id()));
    let original = root.join("net");
    let moved = root.join("renamed_checkout");
    fs::create_dir_all(original.join("http")).unwrap();
    fs::write(
        original.join("main.prvb"),
        "use net::http; fn f() -> u32 { http::get() }",
    )
    .unwrap();
    fs::write(
        original.join("http/get.prvb"),
        "pub(pkg) fn get() -> u32 { 3 }",
    )
    .unwrap();
    let mut before =
        PackageSource::read_files(&original, "net", &["http/get.prvb", "main.prvb"]).unwrap();
    fs::rename(&original, &moved).unwrap();
    let mut after =
        PackageSource::read_files(&moved, "net", &["http/get.prvb", "main.prvb"]).unwrap();
    before.layout = proverb_resolve::package::Layout::Fixture(
        [("http/get.prvb".into(), vec!["http".into()])].into(),
    );
    after.layout = before.layout.clone();
    assert_eq!(before.name, after.name);
    assert_eq!(before.files, after.files);
    assert_eq!(resolve(vec![before]).errors(), 0);
    assert_eq!(resolve(vec![after]).errors(), 0);
    for bad in [
        "",
        "net-copy",
        "net::http",
        "net as alias",
        "fn",
        "net; use other",
    ] {
        assert_eq!(
            PackageSource::read_files(&moved, bad, &["main.prvb"])
                .err()
                .unwrap()
                .kind(),
            std::io::ErrorKind::InvalidInput
        );
    }
    fs::rename(moved.join("http"), moved.join("transport")).unwrap();
    let mut relocated =
        PackageSource::read_files(&moved, "net", &["transport/get.prvb", "main.prvb"]).unwrap();
    relocated.layout = proverb_resolve::package::Layout::Fixture(
        [("transport/get.prvb".into(), vec!["http".into()])].into(),
    );
    assert_eq!(resolve(vec![relocated.clone()]).errors(), 0);
    relocated.layout = proverb_resolve::package::Layout::Fixture(
        [("transport/get.prvb".into(), vec!["transport".into()])].into(),
    );
    let changed = resolve(vec![relocated]);
    assert!(
        changed.errors() > 0,
        "changing the declared module invalidates the old import"
    );
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn assumptions_belong_only_to_the_innermost_explicitly_trusted_body() {
    let source = r#"
trusted "sensor" fn sample(n: u32) needs(@(assume!(true))) {
    { let outer = assume!(_); }
    fn nested() { let inner = assume!(_); }
    trusted "local device" fn local() { let h = assume!(_); }
    let callback = |x| assume!(x);
    let again = assume!(_);
}
fn caller() { sample(7); let h = assume!(_); }
"#;
    let parsed = proverb_syntax::parse(source);
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
    let resolved = resolve(PackageSource::from_example(source));
    let mut sites: Vec<_> = resolved
        .files
        .iter()
        .flat_map(|file| &file.diags)
        .filter(|d| d.code == codes::TRUSTED_DECLARATION)
        .map(|d| {
            (
                d.primary.span.start,
                d.secondary.first().map(|label| label.span.start),
            )
        })
        .collect();
    sites.sort();
    let starts: Vec<_> = source
        .match_indices("assume!(")
        .map(|(i, _)| i as u32)
        .collect();
    let outer = source.find("trusted").map(|i| i as u32);
    let inner = source.find(r#"trusted "local device""#).map(|i| i as u32);
    let mut owners = Vec::new();
    for (file, names) in resolved.world.files.iter().zip(&resolved.files) {
        let tree = &file.parsed.tree;
        for site in &names.owned_assumptions {
            let declaration = tree.node(site.declaration);
            let name = declaration.child(proverb_syntax::Kind::Ident).unwrap();
            let marker = declaration
                .child(proverb_syntax::Kind::TrustedNote)
                .unwrap();
            let expression = tree.node(site.expression);
            assert_eq!(expression.kind(), proverb_syntax::Kind::AssumeExpr);
            assert_eq!(marker.index(), site.marker);
            owners.push((expression.span().start, name.text(&file.text).to_owned()));
        }
    }
    owners.sort();
    assert_eq!(
        owners,
        vec![
            (starts[1], "sample".into()),
            (starts[3], "local".into()),
            (starts[5], "sample".into())
        ]
    );
    assert_eq!(starts.len(), 7);
    // Both forms remain rejected until Core can admit a scoped proof site.
    // The local device owns its site; the later outer site belongs to sample again.
    assert_eq!(
        sites,
        starts
            .into_iter()
            .zip([None, outer, None, inner, None, outer, None])
            .collect::<Vec<_>>(),
        "{}",
        resolved.render()
    );
}

#[test]
fn a_checked_body_requires_a_nonempty_trust_reason() {
    for (reason, accepted) in [
        (r#""""#, false),
        (r#"" \n\t""#, false),
        (r#"r"  ""#, false),
        (r#"" sensor calibration ""#, true),
        (r#"r"\t""#, true),
    ] {
        let source = format!("trusted {reason} fn sample() {{}}");
        let resolved = resolve(PackageSource::from_example(&source));
        if accepted {
            assert_eq!(resolved.errors(), 0, "{source}: {}", resolved.render());
        } else {
            assert_eq!(resolved.errors(), 1, "{source}: {}", resolved.render());
            let diagnostic = resolved
                .files
                .iter()
                .flat_map(|file| &file.diags)
                .next()
                .unwrap();
            assert_eq!(diagnostic.code, codes::TRUSTED_DECLARATION);
            assert!(
                resolved
                    .render()
                    .contains("a trusted declaration needs a nonempty reason")
            );
        }
    }
}

/// Everything resolution finds, written out: what `resolve_beside` must
/// give exactly as resolving with the library does.
fn written(r: &proverb_resolve::Resolved) -> String {
    let w = &r.world;
    let mut out = format!(
        "{} packages, {} modules, {} files, {} items\n",
        w.packages.len(),
        w.modules.len(),
        w.files.len(),
        w.items.len()
    );
    for (id, it) in w.items.iter() {
        out += &format!(
            "item {}: {} {:?} {:?} {}\n",
            id.0, it.name, it.module, it.file, it.node
        );
    }
    for (i, f) in r.files.iter().enumerate() {
        out += &format!(
            "file {i}: {:?}\n",
            f.uses.iter().map(|u| (u.at, u.def)).collect::<Vec<_>>()
        );
        for d in &f.diags {
            out += &format!("  {} {:?} {}\n", d.code, d.primary.span, d.message);
        }
    }
    for t in &r.trait_imports {
        out += &format!(
            "trait import {:?} {:?} {:?}\n",
            t.file, t.within, t.trait_id
        );
    }
    out += &r.render();
    out
}

/// A program resolved after the standard library resolved alone is
/// resolved as it is with the library: every litmus program and test
/// package. Each case resolves the library again, so the litmus programs
/// share a few.
#[test]
fn resolving_beside_the_prefix_is_resolving_with_the_library() {
    let prefix = proverb_resolve::StdPrefix::new(proverb_target::Target::host(), 1);
    let mut cases: Vec<(String, Vec<PackageSource>)> = sorted(&here().join("tests/ui"))
        .into_iter()
        .map(|case| {
            let sources = sorted(&case)
                .into_iter()
                .filter(|p| p.is_dir())
                .map(|dir| fixture::read(&dir).unwrap())
                .collect();
            (case.display().to_string(), sources)
        })
        .collect();
    cases.extend(fixture::together(&litmus()));
    // the cases are independent: several at a time
    proverb_resolve::in_parallel(cases.len(), 0, |i| {
        let (name, sources) = &cases[i];
        if sources.iter().any(|s| s.standard) {
            return;
        }
        let whole = resolve(sources.clone());
        let parsed = proverb_resolve::parse_all(sources, 1);
        let beside = proverb_resolve::resolve_beside(&prefix, sources.clone(), parsed, 1);
        let (a, b) = (written(&whole), written(&beside));
        if a != b {
            let at = a
                .lines()
                .zip(b.lines())
                .position(|(x, y)| x != y)
                .unwrap_or(0);
            panic!(
                "{name}: differs at line {at}:\nwith the library: {:?}\nbeside the prefix: {:?}",
                a.lines().nth(at),
                b.lines().nth(at)
            );
        }
    });
}

#[test]
fn comparison_derives_do_not_depend_on_file_order() {
    let files = "// file: a.prvb
        #[model(derive(PartialEquiv, Equiv))]
        struct Item<T> { value: T }
// file: b.prvb
        #[model(derive(PartialEquiv))]
        struct Other { value: u32 }";
    let collect = |swapped| {
        let mut sources = PackageSource::from_example(files);
        if swapped {
            sources[0].files.reverse();
        }
        let resolved = resolve(sources);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let mut generated = resolved
            .world
            .files
            .iter()
            // std's files have derives of their own
            .filter(|file| {
                let own = file.path.ends_with("a.prvb") || file.path.ends_with("b.prvb");
                own && file.expansion.is_some()
            })
            .map(|file| (&file.path, file.text.as_str()))
            .collect::<Vec<_>>();
        generated.sort();
        assert_eq!(generated.len(), 2);
        generated
            .into_iter()
            .map(|(_, text)| text.to_owned())
            .collect::<Vec<_>>()
    };
    assert_eq!(collect(false), collect(true));
}

#[test]
fn spelling_suggestions_count_characters_on_both_sides() {
    for (candidate, written, suggest) in [
        ("cat", "cats", false),
        ("cât", "câts", false),
        ("câts", "cât", false),
        ("câts", "câst", true),
        ("cats", "ctas", true),
    ] {
        let source = format!("fn f({candidate}: u32) -> u32 {{ {written} }}");
        let resolved = resolve(PackageSource::from_example(&source));
        let rendered = resolved.render();
        assert_eq!(resolved.errors(), 1, "{rendered}");
        assert_eq!(
            rendered.contains(&format!("a name in scope is `{candidate}`")),
            suggest,
            "{rendered}"
        );
    }
}

#[test]
fn library_comparison_always_uses_the_registered_producer() {
    let client = r#"use std::logical::PartialEquiv;
        use std::cmp::PartialEq as Same;
        #[derive(Model(derive(PartialEquiv)), Same)]
        enum Signal { A, B, C, D }"#;
    for replaced_default in [false, true] {
        let mut library = proverb_resolve::foundation();
        if replaced_default {
            let (_, text) = library
                .files
                .iter_mut()
                .find(|(path, _)| path.ends_with("cmp/mod.prvb"))
                .unwrap();
            *text = text.replace("derive PartialEq using attach;", "derive PartialEq using replacement;\nmacro fn replacement<S>(s: Decl<S>) -> Impl<S: PartialEq> { attach(s) }").into();
        }
        let mut packages = vec![library, proverb_resolve::standard()];
        packages.extend(PackageSource::from_example(client));
        let r = resolve(packages);
        assert_eq!(r.errors(), 0, "{}", r.render());
        let (_, signal) = r
            .world
            .items
            .iter()
            .find(|(_, item)| item.name == "Signal" && !r.world.beside_std(item.file))
            .unwrap();
        let f = r.world.file(signal.file);
        assert_eq!(f.expanded_derives.len(), 1);
    }
}

#[test]
fn comparison_macro_follows_a_renamed_language_item() {
    use proverb_syntax::Kind;
    let source = "use foundation::cmp::Same as Equal;
         trait Marker {}
         #[derive(Equal)] struct Pair<T: Marker // keep the bound
             = u32> { first: T, second: T }";
    // Re-exports need the real module loader. Check both the public
    // path in the shipped library and a renamed trait in a fixture.
    let shipped = PackageSource::from_example(
        &source.replace("foundation::cmp::Same", "std::cmp::PartialEq"),
    );
    let mut sources = PackageSource::from_example(source);
    sources.insert(
        0,
        PackageSource {
            layout: Default::default(),
            name: "std".into(),
            standard: true,
            shown_under: String::new(),
            files: vec![("lib.prvb".into(), String::new().into())],
        },
    );
    sources.insert(
        0,
        PackageSource {
            layout: proverb_resolve::package::Layout::Fixture(
                [("cmp/mod.prvb".into(), vec!["cmp".into()])].into(),
            ),
            name: "foundation".into(),
            standard: true,
            shown_under: String::new(),
            files: vec![(
                "cmp/mod.prvb".into(),
                r#"#[attr(Lang { item: "cmp.partial_eq" })]
               pub trait Same { fn eq(&self, other: &Self) -> bool; }"#
                    .into(),
            )],
        },
    );
    // The shipped trait now has a registered producer. Resolution
    // must preserve the alias and leave its implementation to typing.
    let r = resolve(shipped);
    assert_eq!(r.errors(), 0, "{}", r.render());
    let partial = r.world.lang_item("cmp.partial_eq").unwrap();
    let (_, pair) = r
        .world
        .items
        .iter()
        .find(|(_, i)| i.name == "Pair" && !r.world.beside_std(i.file))
        .unwrap();
    let file = r.world.file(pair.file);
    assert!(r.files[pair.file.0 as usize].uses.iter().any(|u| {
        matches!(u.def, proverb_resolve::Def::Item(id) if id == partial)
            && file.parsed.tree.node(u.at).text(&file.text) == "Equal"
    }));
    assert!(file.parsed.tree.root().child(Kind::ImplItem).is_none());
    // The unregistered fixture keeps the source expansion path.
    {
        let resolved = resolve(sources);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let file = resolved
            .world
            .files
            .iter()
            .find(|f| f.expansion.is_some() && f.text.contains("Pair"))
            .unwrap();
        let item = file.parsed.tree.root().child(Kind::ImplItem).unwrap();
        let parameter = item
            .child(Kind::Generics)
            .unwrap()
            .child(Kind::GenericParam)
            .unwrap();
        assert!(parameter.child(Kind::Eq).is_none());
        assert_eq!(
            parameter
                .child(Kind::Bounds)
                .unwrap()
                .children()
                .filter(|c| c.kind() == Kind::Bound)
                .count(),
            2
        );
        let method = item
            .child(Kind::ItemList)
            .unwrap()
            .child(Kind::FnItem)
            .unwrap();
        assert_eq!(method.child(Kind::Ident).unwrap().text(&file.text), "eq");
    }
}

/// A header of comments before the first `// file:` line is no file, so a
/// later `// file: main.prvb` is the package's only `main.prvb` (M1-412).
#[test]
fn an_example_header_is_not_a_file() {
    let text = "//~ question: q\n\n// file: a.prvb\npub fn one() -> u32 { 1 }\n// file: main.prvb, same module\nfn main() -> u32 { one() }\n";
    let sources = PackageSource::from_example(text);
    let paths: Vec<_> = sources[0].files.iter().map(|(p, _)| p.as_str()).collect();
    assert_eq!(paths, ["a.prvb", "main.prvb"]);
    let resolved = resolve(sources);
    assert_eq!(resolved.errors(), 0);
    // text before the first marker that is not only comments stays a file
    let code = "fn helper() {}\n// file: a.prvb\npub fn one() {}\n";
    let paths: Vec<_> = PackageSource::from_example(code)[0]
        .files
        .iter()
        .map(|(p, _)| p.clone())
        .collect();
    assert_eq!(paths, ["main.prvb", "a.prvb"]);
}

#[test]
fn only_production_modules_are_embedded() {
    use std::collections::BTreeSet;
    let root = here().join("../../../std").canonicalize().unwrap();
    let loaded = |test| {
        proverb_resolve::configured_standard_at(&root, proverb_target::Target::host(), test)
            .unwrap()
            .modules
            .into_iter()
            .map(|m| {
                m.physical_path
                    .strip_prefix(&root)
                    .unwrap()
                    .to_str()
                    .unwrap()
                    .replace('\\', "/")
            })
            .collect::<BTreeSet<_>>()
    };
    let production = loaded(false);
    let tests = loaded(true);
    // every `tests.prvb` in std, and the files of its child modules
    let mut written = BTreeSet::new();
    let mut directories = vec![root.clone()];
    while let Some(directory) = directories.pop() {
        for path in sorted(&directory) {
            let name = path.strip_prefix(&root).unwrap().to_str().unwrap();
            let name = name.replace('\\', "/");
            if path.is_dir() {
                directories.push(path);
            } else if name.ends_with("/tests.prvb") || name.contains("/tests/") {
                written.insert(name);
            }
        }
    }
    for path in [
        "array/tests/views.prvb",
        "slice/tests.prvb",
        "test/tests.prvb",
    ] {
        assert!(written.contains(path), "missing test file {path}");
    }
    for path in &written {
        assert!(tests.contains(path), "no module declares {path}");
        assert!(!production.contains(path), "embedded test module {path}");
    }
    assert_eq!(
        production,
        proverb_std::FILES
            .iter()
            .map(|(name, _)| name.to_string())
            .collect()
    );
}

#[test]
fn organized_imports_beside_the_library_match_clean_resolution() {
    use proverb_resolve::{
        StdPrefix, organization::read_embedded_script, organized_foundation, organized_standard,
        resolve_organized, resolve_organized_beside,
    };
    let target = proverb_target::Target::host();
    let prefix = StdPrefix::organized(target, 1);
    let (_, library) = prefix.resolved().import_work();
    assert!(library > 0);
    for (name, leaves, source) in [
        ("ok", 1, "use std::option::Option; fn f(x: Option<bool>) {}"),
        (
            "ok",
            2,
            "use opt::Option; use std::option as opt; fn f(x: Option<bool>) {}",
        ),
        (
            "renamed expression",
            1,
            "use std::macros::Expr as Code; macro fn same(e: Code<u32>) -> Code<u32> { `$e` }",
        ),
        (
            "renamed expression in a block",
            0,
            "fn f() { use std::macros::Expr as Code; }",
        ),
        (
            "renamed statements in a block",
            0,
            "fn f() { use std::macros::{Stmts as Code}; }",
        ),
        ("missing", 1, "use std::option::Absent; fn f(x: Absent) {}"),
        (
            "clash",
            2,
            "use std::option::Option; use std::option::Option;",
        ),
    ] {
        let client = read_embedded_script("example", source, &Default::default()).unwrap();
        let crates = [
            organized_foundation(),
            organized_standard(target),
            client.clone(),
        ];
        let whole = resolve_organized(
            crates.iter().map(|c| c.source.clone()).collect(),
            crates.iter().flat_map(|c| c.parsed.clone()).collect(),
            crates
                .into_iter()
                .flat_map(|c| c.modules)
                .map(Some)
                .collect(),
            vec![],
            1,
        );
        let beside = resolve_organized_beside(
            &prefix,
            vec![client.source],
            client.parsed,
            client.modules.into_iter().map(Some).collect(),
            vec![],
            1,
        );
        assert_eq!(
            whole.files.last().unwrap().diags.is_empty(),
            name == "ok",
            "{name}: {}",
            whole.render()
        );
        if name.starts_with("renamed ") {
            for result in [&whole, &beside] {
                assert!(
                    result.render().contains("is not renamed"),
                    "{}",
                    result.render()
                );
            }
        }
        assert_eq!(whole.import_work(), (0, library + leaves));
        assert_eq!(beside.import_work(), (library, leaves));
        for (i, (clean, reused)) in whole.files.iter().zip(&beside.files).enumerate() {
            assert_eq!(clean.uses.len(), reused.uses.len(), "{name}, file {i}");
        }
        assert!(
            written(&whole) == written(&beside),
            "{name}: different resolutions"
        );
    }
}

#[test]
fn a_proof_field_test_sees_only_the_fields_before_it() {
    for (test, bad) in [
        ("n < 4", None),
        ("later < 4", Some("later")),
        ("h", Some("h")),
    ] {
        let src = format!("struct Row {{ n: u32, #[check({test})] h: @(n < 4), later: u32 }}");
        let resolved = resolve(PackageSource::from_example(&src));
        let errors: Vec<_> = resolved
            .files
            .iter()
            .flat_map(|file| &file.diags)
            .map(|d| (d.code.0, d.primary.span.start))
            .collect();
        let expected: Vec<_> = bad
            .into_iter()
            .map(|name| (100, src.find(&format!("({name}")).unwrap() as u32 + 1))
            .collect();
        assert_eq!(errors, expected, "{src}");
    }
}

#[test]
fn scalar_writers_are_selected_for_each_target_even_after_another_order() {
    use proverb_syntax::Kind;
    use proverb_target::{Endian, Target};
    for endian in [Endian::Big, Endian::Little, Endian::Big] {
        let mut target = Target::host();
        target.endian = endian;
        let library = proverb_resolve::organized_foundation_for(target);
        let ((_, source), parsed) = library
            .source
            .files
            .iter()
            .zip(&library.parsed)
            .find(|((name, _), _)| name.ends_with("mem/mod.prvb"))
            .unwrap();
        assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
        let selected = parsed
            .tree
            .root()
            .children()
            .filter(|node| {
                node.kind() == Kind::FnItem
                    && node
                        .child(Kind::Ident)
                        .is_some_and(|name| name.text(source) == "digits")
            })
            .collect::<Vec<_>>();
        assert_eq!(selected.len(), 1);
        // Little endian prepends the low byte, big endian appends it.
        assert_eq!(
            selected[0].text(source).contains("logical::append"),
            endian == Endian::Big
        );
    }
}

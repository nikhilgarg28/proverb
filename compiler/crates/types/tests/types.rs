//! Type checking against packages written for it, against the litmus
//! programs, and against damaged programs.

#[path = "../../resolve/tests/common/fixture.rs"]
mod fixture;
use proverb_resolve::{PackageSource, parse_all, resolve, resolve_parsed, with_std};
use proverb_types::{check, check_beside_checked_std, check_with_locals, codes};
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

#[test]
fn identity_integer_casts_have_no_proof_slot() {
    let program = "
        fn a(x: usize) -> usize { x as usize by _ }
        fn b(x: isize) -> isize { x as isize by _ }
        fn c(x: u32) -> u32 { x as u32 by _ }
        fn d(x: i32) -> i32 { x as i32 by _ }
        fn e(x: usize) -> usize { x as usize }
        fn f(x: isize) -> isize { x as isize }
        fn g(x: usize) -> isize { x as isize by _ }
        fn h(x: isize) -> usize { x as usize by _ }
        fn i(x: usize) -> u8 { x as u8 by _ }
    ";
    let resolved = resolve(PackageSource::from_example(program));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = check(&resolved, 1);
    let errors = checked.render(&resolved);
    assert_eq!(checked.errors(), 4, "{errors}");
    assert_eq!(errors.matches("error[P0323]").count(), 4, "{errors}");
    for line in program.lines().skip(1).take(4) {
        assert!(errors.contains(line.trim()), "{errors}");
    }
}

#[test]
fn unused_local_function_bodies_are_still_checked() {
    let resolved = resolve(PackageSource::from_example(
        "fn main() -> u32 { let x = { 0 }; fn unused() -> u32 { false } x }",
    ));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = check(&resolved, 1);
    assert_eq!(checked.errors(), 1, "{}", checked.render(&resolved));
    assert!(checked.render(&resolved).contains("P0200"));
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

/// Record the source spelling of a library binding, including the origin
/// of a generated one. A layout change in std can move thousands of locals
/// without changing a single binding. Case-specific dumps below still test
/// the exact line and column, as does the comparison across UI packages.
fn library_bindings(
    checked: &proverb_types::Checked,
    resolved: &proverb_resolve::Resolved,
) -> String {
    use std::fmt::Write;

    let mut out = String::new();
    for (types, file) in checked.files.iter().zip(&resolved.world.files) {
        if types.locals.is_empty() {
            continue;
        }
        if !file.path.starts_with("foundation/") && !file.path.starts_with("std/") {
            break;
        }
        let source = file.source();
        writeln!(out, "{}:", file.path).unwrap();
        for (span, name, ty) in &types.locals {
            let shown = source.shown(*span);
            let binding = &source.text[shown.start as usize..shown.end as usize];
            if binding == name {
                writeln!(out, "  {name}: {ty}").unwrap();
            } else {
                writeln!(out, "  {name} at {binding:?}: {ty}").unwrap();
            }
        }
    }
    out
}

/// Run every case, several at a time, and then fail with the names of those
/// that failed. Each failure has already printed its own message.
fn every<T: Send>(names: &[String], run: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let done = proverb_resolve::in_parallel(names.len(), 0, |i| {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(i))).ok()
    });
    let failed: Vec<&String> = names
        .iter()
        .zip(&done)
        .filter_map(|(name, result)| result.is_none().then_some(name))
        .collect();
    assert!(failed.is_empty(), "failed: {failed:#?}");
    done.into_iter().flatten().collect()
}

/// Each directory of `tests/ui` holds one or more packages, each a
/// directory. Its errors, name resolution's and type checking's, are
/// recorded in `errors.txt`, and if there is a `types.txt`, the type of
/// every local. Run with `BLESS=1` to record what is produced now; read the
/// difference before committing it.
#[test]
fn packages_check_as_recorded() {
    let mut wrong = Vec::new();
    let mut seen = Vec::new();
    let mut library = None;
    let cases = sorted(&here().join("tests/ui"));
    let names: Vec<String> = cases.iter().map(|c| c.display().to_string()).collect();
    // Check several packages at a time, and compare them in order.
    let first_dump = cases
        .iter()
        .position(|case| case.join("types.txt").exists())
        .expect("at least one UI package records local types");
    let checks = every(&names, |i| {
        let case = &cases[i];
        let sources: Vec<PackageSource> = sorted(case)
            .into_iter()
            .filter(|p| p.is_dir())
            .map(|dir| {
                let mut source = fixture::read(&dir).unwrap();
                source.shown_under = source.name.clone();
                source
            })
            .collect();
        assert!(!sources.is_empty(), "{} has no package", case.display());
        let resolved = resolve(sources);
        let checked = check_with_locals(&resolved, 1);
        let codes: Vec<_> = checked
            .files
            .iter()
            .flat_map(|f| f.diags.iter().map(|d| d.code))
            .collect();
        let errors = format!("{}{}", resolved.render(), checked.render(&resolved));
        let dump = case
            .join("types.txt")
            .exists()
            .then(|| checked.dump(&resolved));
        let bindings = (i == first_dump).then(|| library_bindings(&checked, &resolved));
        (codes, errors, dump, bindings)
    });
    for (case, (codes, errors, dump, bindings)) in cases.iter().zip(checks) {
        seen.extend(codes);
        recorded(&case.join("errors.txt"), &errors, &mut wrong);
        let types = case.join("types.txt");
        if let Some(dump) = dump {
            // Every UI package includes the same library locals. Compare
            // them for every case but keep only one copy on disk.
            let start = dump
                .split_inclusive('\n')
                .take_while(|line| {
                    line.starts_with(' ')
                        || line.starts_with("foundation/")
                        || line.starts_with("std/")
                })
                .map(str::len)
                .sum();
            let (shared, local) = dump.split_at(start);
            if let Some(first) = &library {
                assert_eq!(first, shared, "different library in {}", case.display());
            } else {
                let bindings = bindings.expect("first package with a type dump");
                recorded(
                    &here().join("tests/library-types.txt"),
                    &bindings,
                    &mut wrong,
                );
                library = Some(shared.to_owned());
            }
            recorded(&types, local, &mut wrong);
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    // The module spec rules apply only in packages organized in modules:
    // their pages' examples show them
    // (`cli_diagnostic_pages_are_executable_examples`).
    let organized = [
        codes::SPEC_RESTATE,
        codes::SPEC_FIELDS,
        codes::SPEC_INCOMPLETE,
    ];
    // Found after the types are checked
    // (`foreign_call_errors_survive_releasing_the_type_maps`).
    let later = [codes::UNTRUSTED_FOREIGN];
    let other = |c: &&_| !organized.contains(c) && !later.contains(c);
    for code in codes::ALL.iter().filter(other) {
        assert!(seen.contains(code), "no case in tests/ui produces {code}");
    }
}

/// Type checking on the host target, leaving the standard library's bodies
/// to `the_standard_library_checks` when other packages are beside it.
fn beside_std(
    resolved: &proverb_resolve::Resolved,
    threads: usize,
    locals: bool,
) -> proverb_types::Checked {
    check_beside_checked_std(resolved, threads, locals, proverb_target::Target::host())
}

/// The standard library's prefix on the host target, built once for every
/// test here.
fn prefix() -> &'static (proverb_resolve::StdPrefix, proverb_types::TypesPrefix) {
    static PREFIX: std::sync::OnceLock<(proverb_resolve::StdPrefix, proverb_types::TypesPrefix)> =
        std::sync::OnceLock::new();
    PREFIX.get_or_init(|| {
        let std = proverb_resolve::StdPrefix::new(proverb_target::Target::host(), 0);
        let types = proverb_types::TypesPrefix::new(&std, 0);
        (std, types)
    })
}

/// A program resolved and checked after the prefix, on one thread: what
/// `resolve` and `beside_std` find of it
/// (`checking_beside_the_prefix_is_checking_with_the_library`).
fn after_prefix(
    sources: Vec<PackageSource>,
) -> (proverb_resolve::Resolved, proverb_types::Checked) {
    let (std, types) = prefix();
    let parsed = parse_all(&sources, 1);
    let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
    let checked = proverb_types::check_beside_prefix(
        types,
        &resolved,
        1,
        false,
        proverb_target::Target::host(),
    );
    (resolved, checked)
}

/// Resolution and type checking at `threads` threads, written out in full:
/// every error, every use, every signature, and every type found in every
/// body. Two runs agree exactly when the texts are byte-identical.
fn everything_at(sources: &[PackageSource], threads: usize) -> Vec<u8> {
    let sources = with_std(sources.to_vec());
    let parsed = parse_all(&sources, threads);
    let resolved = resolve_parsed(sources, parsed, threads);
    let checked = beside_std(&resolved, threads, true);
    // Check the merged index against resolution itself. Comparing
    // serial and parallel runs alone misses a consistent numbering bug.
    let mut functions = 0;
    for (id, item) in resolved.world.items.iter() {
        // A constant that is logical or has parts is a function too.
        let constant = item.kind == proverb_resolve::ItemKind::Const
            && checked
                .sigs
                .fns
                .iter()
                .any(|f| f.params.is_empty() && (f.file, f.node) == (item.file, item.node));
        if item.kind == proverb_resolve::ItemKind::Fn || constant {
            functions += 1;
            let id = checked.sigs.fn_of_item[&id];
            let f = &checked.sigs.fns[id.0 as usize];
            assert_eq!((f.file, f.node), (item.file, item.node), "{}", item.name);
        }
    }
    assert_eq!(checked.sigs.fn_of_item.len(), functions);
    let mut out = String::new();
    out += &resolved.render();
    for (i, names) in resolved.files.iter().enumerate() {
        out += &format!("file {i}: {:?}\n", names.uses);
    }
    out += &checked.render(&resolved);
    out += &checked.dump(&resolved);
    for (i, body) in checked.bodies.iter().enumerate() {
        let Some(body) = body else { continue };
        let mut exprs: Vec<_> = body.exprs.iter().collect();
        exprs.sort();
        let mut pats: Vec<_> = body.pats.iter().collect();
        pats.sort();
        let mut locals: Vec<_> = body
            .locals
            .iter()
            .map(|(k, v)| (k, format!("{v:?}")))
            .collect();
        locals.sort();
        let mut calls: Vec<_> = body
            .calls
            .iter()
            .map(|(k, v)| (k, format!("{v:?}")))
            .collect();
        calls.sort();
        let mut inputs: Vec<_> = body.call_input_indices.iter().collect();
        inputs.sort();
        out += &format!(
            "body {i}: {exprs:?} {pats:?} {locals:?} {calls:?} {:?} {inputs:?}\n",
            body.implementations
        );
    }
    for (file, tree) in proverb_types::typed_out::emit_all(&resolved, &checked) {
        out += &format!("typed {file}: {tree:?}\n");
    }
    let mut bytes = out.into_bytes();
    bytes.extend(postcard::to_allocvec(checked.sigs.as_ref()).unwrap());
    for body in checked.bodies.iter().flatten() {
        bytes.extend(postcard::to_allocvec(&body.local).unwrap());
    }
    bytes
}

/// What is found does not depend on how many threads look: resolution and
/// type checking give byte-identical output at one thread and at many, for
/// every test package and every litmus program, and for the standard
/// library alone, the one case that checks its bodies. Each case resolves
/// the library again, so the litmus programs share a few.
#[test]
fn threads_do_not_change_what_is_found() {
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
    cases.push(("the standard library".to_string(), Vec::new()));
    // the cases are independent: several at a time
    proverb_resolve::in_parallel(cases.len(), 0, |i| {
        let (name, sources) = &cases[i];
        let one = everything_at(sources, 1);
        for threads in [2, 8] {
            let other = everything_at(sources, threads);
            if let Some(at) = one.iter().zip(&other).position(|(a, b)| a != b) {
                let around = |bytes: &[u8]| {
                    String::from_utf8_lossy(
                        &bytes[at.saturating_sub(200)..(at + 100).min(bytes.len())],
                    )
                    .into_owned()
                };
                panic!(
                    "{name}: output at 1 thread and at {threads} threads differs at byte {at}:\n{}\n----\n{}",
                    around(&one),
                    around(&other)
                );
            }
            assert_eq!(
                one.len(),
                other.len(),
                "{name}: output at 1 and {threads} threads differs in length"
            );
        }
    });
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
/// with `// file:`. `tests/litmus.txt` records each program in which type
/// checking finds an error, and the codes; warnings are left out. A program that is rejected may
/// be rejected here or by a later stage; one that is accepted should not
/// be listed, and is listed only while what it disagrees with is an open
/// question.
#[test]
fn the_litmus_programs_check_as_recorded() {
    let paths = litmus();
    // the programs are independent: several at a time, read in order
    let lines = proverb_resolve::in_parallel(paths.len(), 0, |i| {
        let path = &paths[i];
        let text = fs::read_to_string(path).unwrap();
        let (_, checked) = after_prefix(PackageSource::from_example(&text));
        let found: Vec<String> = checked
            .files
            .iter()
            .flat_map(|f| &f.diags)
            .filter(|d| !d.code.is_warning())
            .map(|d| d.code.to_string())
            .collect();
        (!found.is_empty()).then(|| {
            let name = path.strip_prefix(here().join("../../../litmus")).unwrap();
            format!("{}: {}\n", name.display(), found.join(" "))
        })
    });
    let out: String = lines.into_iter().flatten().collect();
    let mut wrong = Vec::new();
    recorded(&here().join("tests/litmus.txt"), &out, &mut wrong);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A program cut short anywhere, or turned around, is still checked to the
/// end, and every error can be shown.
#[test]
fn damaged_programs_are_checked() {
    let mut seed = 5u64;
    let mut below = |n: usize| {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((seed >> 33) as usize) % n.max(1)
    };
    let mut texts: Vec<String> = litmus()
        .iter()
        .map(|p| fs::read_to_string(p).unwrap())
        .collect();
    for case in sorted(&here().join("tests/ui")) {
        for dir in sorted(&case).into_iter().filter(|p| p.is_dir()) {
            let source = fixture::read(&dir).unwrap();
            texts.extend(source.files.into_iter().map(|(_, t)| t.to_string()));
        }
    }
    let mut damaged = Vec::new();
    for text in texts {
        for _ in 0..12 {
            let mut cut = below(text.len());
            while !text.is_char_boundary(cut) {
                cut -= 1;
            }
            damaged.push(text[..cut].to_string());
            damaged.push(format!("{}{}", &text[cut..], &text[..cut]));
        }
    }
    // a package for each, many at a time beside one standard library
    let batches: Vec<&[String]> = damaged.chunks(200).collect();
    let names: Vec<String> = (0..batches.len())
        .map(|i| {
            format!(
                "damaged programs {} to {}",
                i * 200,
                i * 200 + batches[i].len()
            )
        })
        .collect();
    every(&names, |i| {
        let resolved = resolve(packages_of(batches[i]));
        let checked = beside_std(&resolved, 1, false);
        let _ = checked.render(&resolved);
        let _ = checked.dump(&resolved);
    });
}

/// A package of one file for each text.
fn packages_of(texts: &[String]) -> Vec<PackageSource> {
    texts
        .iter()
        .enumerate()
        .map(|(i, text)| PackageSource {
            layout: Default::default(),
            name: format!("p{i}"),
            standard: false,
            shown_under: String::new(),
            files: vec![("f.prvb".to_string(), text.clone().into())],
        })
        .collect()
}

#[test]
fn a_library_only_prefix_checks_the_bodies_of_both_crates() {
    let (std, prefix) = prefix();
    let resolved = std.resolved();
    assert!(resolved.world.packages.len() >= 2);
    assert!(resolved.world.client_package().is_none());
    let target = proverb_target::Target::host();
    let batch = proverb_types::check_beside_checked_std(resolved, 1, true, target);
    let cached = proverb_types::check_beside_prefix(prefix, resolved, 4, true, target);
    assert_eq!(cached.errors(), 0, "{}", cached.render(resolved));
    let bodies = |result: &proverb_types::Checked| {
        result
            .bodies
            .iter()
            .map(Option::is_some)
            .collect::<Vec<_>>()
    };
    assert!(batch.bodies.iter().any(Option::is_some));
    assert_eq!(bodies(&batch), bodies(&cached));
}

/// The standard library parses, resolves and type checks with no error.
#[test]
fn the_standard_library_checks() {
    let std = proverb_resolve::standard();
    assert!(std.files.len() >= 10, "std has {} files", std.files.len());
    let resolved = resolve(vec![std]);
    let checked = check(&resolved, 0);
    let errors = format!("{}{}", resolved.render(), checked.render(&resolved));
    assert!(errors.is_empty(), "{errors}");
}

#[test]
fn extern_diagnostics_preserve_the_reason_and_location_in_json() {
    for (text, code, why) in [
        (
            "extern fn f(x: u32) -> u32 needs(@(true)) { x }",
            "P0221",
            "foreign code cannot give a proof",
        ),
        (
            "pub extern fn f(x: u32) -> u32 needs(..) { x }",
            "P0221",
            "extern contracts cannot contain `..`",
        ),
        (
            "pub extern fn f(x: u32) -> u32 gives(..) { x }",
            "P0221",
            "extern contracts cannot contain `..`",
        ),
        (
            "#[derive(Copy)] extern enum Choice { A, B }",
            "P0222",
            "names the type of its tag",
        ),
    ] {
        let resolved = resolve(PackageSource::from_example(text));
        let checked = check(&resolved, 1);
        let diags: Vec<_> = checked.files.iter().flat_map(|f| &f.diags).collect();
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code.to_string(), code);
        let source = proverb_syntax::Source::new("example.prvb", text);
        let json = proverb_syntax::render_json(&source, diags[0]);
        let shown = proverb_syntax::render_text(&source, diags[0]);
        assert!(json.contains(code) && json.contains(why) && json.contains("example.prvb"));
        assert!(shown.contains(code) && shown.contains(why));
    }
}

#[test]
fn only_a_builtin_length_of_a_named_operand_can_appear_in_a_proof_slot() {
    for source in [
        "struct S {} impl S { fn len(&self) -> usize { 2 } }
         fn last(xs: S, h: @(1 <= 2)) -> usize { xs.len() - 1 by h }",
        "fn values() -> [u32; 2] { [0, 1] }
         fn last(h: @(1 <= 2)) -> usize { values().len() - 1 by h }",
    ] {
        let resolved = resolve(PackageSource::from_example(source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = check(&resolved, 1);
        assert_eq!(checked.errors(), 1, "{}", checked.render(&resolved));
        assert!(
            checked.render(&resolved).contains("P0324"),
            "{}",
            checked.render(&resolved)
        );
    }
}

#[test]
fn reviewed_extern_type_examples_fail_for_one_reason() {
    for (source, why) in [
        (
            include_str!("../../../../litmus/conservative-extern/linear-value.reject.prvb"),
            "Copy and Discard",
        ),
        (
            include_str!("../../../../litmus/conservative-extern/nested-logical.reject.prvb"),
            "field `proof` is logical",
        ),
    ] {
        let resolved = resolve(PackageSource::from_example(source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = check(&resolved, 1);
        let diags: Vec<_> = checked.files.iter().flat_map(|f| &f.diags).collect();
        assert_eq!(diags.len(), 1, "{}", checked.render(&resolved));
        assert_eq!(diags[0].code, codes::FOREIGN_TYPE);
        assert!(checked.render(&resolved).contains(why));
    }
    let source = "#[derive(Copy)] struct Proven { n: u32, proof: @(n > 0) }";
    let resolved = resolve(PackageSource::from_example(source));
    let checked = check(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
}

#[test]
fn permissions_remain_non_copyable() {
    let source = "#[derive(Phantom)] struct Share { _seal: () }
                  #[derive(Copy)] struct Bad { share: Share }";
    let resolved = resolve(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = check(&resolved, 1);
    let diags: Vec<_> = checked.files.iter().flat_map(|f| &f.diags).collect();
    assert_eq!(diags.len(), 1, "{}", checked.render(&resolved));
    assert_eq!(diags[0].code, codes::COPY_FIELD);
}

/// Check the decided frontend verdicts, independently of diagnostic snapshots.
#[test]
fn name_binding_litmus_frontend_verdicts() {
    for path in litmus()
        .into_iter()
        .filter(|p| p.to_string_lossy().contains("name-binding/"))
    {
        let text = fs::read_to_string(&path).unwrap();
        let (resolved, checked) = after_prefix(PackageSource::from_example(&text));
        let errors = resolved.errors() + checked.errors();
        if path.to_string_lossy().ends_with(".accept.prvb") {
            assert_eq!(
                errors,
                0,
                "{}:\n{}{}",
                path.display(),
                resolved.render(),
                checked.render(&resolved)
            );
        } else if path.to_string_lossy().ends_with(".reject.prvb") {
            assert!(errors > 0, "{} was accepted", path.display());
        }
    }
}

#[test]
fn accessor_result_modes_agree_without_body_retention() {
    let source = include_str!("ui/accessor-result/app/main.prvb");
    let resolved = resolve(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let lightweight = check(&resolved, 1);
    let detailed = check_with_locals(&resolved, 1);
    assert_eq!(lightweight.render(&resolved), detailed.render(&resolved));
}

#[test]
fn abstract_model_equivalence_requires_comparison_evidence() {
    let source = "use std::cmp::{PartialEq, Ord};
        use std::logical::ModelOf;
        fn plain<T>(a: &T, b: &T) needs(@(a == b)) {}
        fn inverse<T>(a: &T, b: &T) needs(@(a != b)) {}
        fn chain<T>(a: &T, b: &T) needs(@(a === b == a)) {}
        logic fn projected<T>(a: ModelOf<T>, b: ModelOf<T>) -> Prop { a == b }
        fn same<T>(a: &T, b: &T) needs(@(a === b), @(a !== b)) {}
        fn bounded<T: PartialEq>(a: &T, b: &T) needs(@(a == b)) {}
        fn inherited<T: Ord>(a: &T, b: &T) needs(@(a != b)) {}
        logic fn projected_bound<T: PartialEq>(a: ModelOf<T>, b: ModelOf<T>) -> Prop { a == b }";
    let resolved = resolve(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    for checked in [check(&resolved, 1), check_with_locals(&resolved, 4)] {
        let shown = checked.render(&resolved);
        assert_eq!(checked.errors(), 4, "{shown}");
        assert_eq!(shown.matches("error[P0206]").count(), 4, "{shown}");
        for site in ["fn plain<", "fn inverse<", "fn chain<", "fn projected<"] {
            assert!(shown.contains(site), "{shown}");
        }
    }

    for (src, code) in [
        (
            "trait PartialEq {} fn f<T: PartialEq>(a: &T, b: &T) needs(@(a == b)) {}",
            "P0206",
        ),
        (
            "trait PEq { fn eq(&self, other: &Self) -> (r: bool) gives(@(r <==> self == other)); }",
            "P0206",
        ),
        ("fn f<T>(a: &T) needs(@(a == true)) {}", "P0200"),
    ] {
        let (resolved, checked) = after_prefix(PackageSource::from_example(src));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let shown = checked.render(&resolved);
        assert_eq!(checked.errors(), 1, "{shown}");
        assert!(shown.contains(code), "{shown}");
    }
}

#[test]
fn aggregate_model_equivalence_requires_component_evidence() {
    let source = "use std::cmp::PartialEq;
        use std::logical::ModelOf;
        type Limit = (u32,u32,u32,u32,u32,u32,u32,u32,u32,u32,u32,u32);
        fn limit(a: &Limit, b: &Limit) needs(@(a == b)) {}
        type Wide = (u32,u32,u32,u32,u32,u32,u32,u32,u32,u32,u32,u32,u32);
        fn wide(a: &Wide, b: &Wide) needs(@(a == b)) {}
        fn strict(a: &Wide, b: &Wide) needs(@(a === b), @(a !== b)) {}
        fn nested<T>(a: &(bool,(T,u32)), b: &(bool,(T,u32))) needs(@(a != b)) {}
        fn empty<T>(a: &[T; 0], b: &[T; 0]) needs(@(a == b)) {}
        fn payload<T>(a: &Option<T>, b: &Option<T>) needs(@(a == b)) {}
        fn result<T>(a: &Result<u32,T>, b: &Result<u32,T>) needs(@(a == b)) {}
        logic fn projected<T>(a: ModelOf<(u32,T)>, b: ModelOf<(u32,T)>) -> Prop { a == b }
        fn supported<T: PartialEq>(a: &(Option<T>,[T; 0]), b: &(Option<T>,[T; 0])) needs(@(a == b)) {}
        fn strict_generic<T>(a: &(Option<T>,[T; 0]), b: &(Option<T>,[T; 0])) needs(@(a !== b)) {}";
    let resolved = resolve(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    for checked in [check(&resolved, 1), check_with_locals(&resolved, 4)] {
        let shown = checked.render(&resolved);
        assert_eq!(checked.errors(), 6, "{shown}");
        assert_eq!(shown.matches("error[P0206]").count(), 6, "{shown}");
        for site in [
            "fn wide(",
            "fn nested<",
            "fn empty<",
            "fn payload<",
            "fn result<",
            "fn projected<",
        ] {
            assert!(shown.contains(site), "{shown}");
        }
    }
}

#[test]
fn generic_call_requirements_are_checked_with_and_without_body_retention() {
    let source = include_str!("ui/generic-requirements/app/main.prvb");
    let resolved = resolve(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    for checked in [check(&resolved, 1), check_with_locals(&resolved, 8)] {
        let diagnostics: Vec<_> = checked
            .files
            .iter()
            .flat_map(|f| &f.diags)
            .filter(|d| !d.code.is_warning())
            .collect();
        assert_eq!(diagnostics.len(), 12, "{}", checked.render(&resolved));
        assert_eq!(
            diagnostics
                .iter()
                .filter(|d| d.code == codes::GENERIC_REQUIREMENT)
                .count(),
            11
        );
        assert_eq!(
            diagnostics
                .iter()
                .filter(|d| d.code == codes::LITERAL_RANGE)
                .count(),
            1
        );
        let shown = checked.render(&resolved);
        for name in ["u64", "Wrap<u32>", "MoveOnly", "Linear", "NeedsMarker<u32>"] {
            assert!(shown.contains(name), "{shown}");
        }
    }
}

/// What type checking finds, written out: errors, every type found, and
/// the signatures. The numbers of the types do not depend on the order in
/// which they were made.
fn found(resolved: &proverb_resolve::Resolved, checked: &proverb_types::Checked) -> Vec<u8> {
    let mut out = checked.render(resolved);
    out += &checked.dump(resolved);
    let (sigs, mut numbered) = checked.sigs.renumbered();
    for body in checked.bodies.iter().flatten() {
        let mut exprs: Vec<_> = body.exprs.iter().map(|(e, t)| (*e, *t)).collect();
        exprs.sort();
        let (nodes, types): (Vec<_>, Vec<_>) = exprs.into_iter().unzip();
        let types = numbered(&body.local, &types);
        let exprs: Vec<_> = nodes.into_iter().zip(types).collect();
        out += &format!("{exprs:?}\n");
    }
    let mut bytes = out.into_bytes();
    bytes.extend(postcard::to_allocvec(&sigs).unwrap());
    bytes
}

#[test]
fn sibling_targets_share_library_signatures_and_own_their_client_rows() {
    let (_, a) = after_prefix(PackageSource::from_example("fn left() -> u32 { 1u32 }"));
    let (_, b) = after_prefix(PackageSource::from_example("fn right() -> u32 { 2u32 }"));
    assert!(std::ptr::eq(&a.sigs.fns[0], &b.sigs.fns[0]));
    assert!(std::ptr::eq(&a.sigs.impls[0], &b.sigs.impls[0]));
    assert_eq!(a.sigs.fns.iter().next_back().unwrap().name, "left");
    assert_eq!(b.sigs.fns.iter().next_back().unwrap().name, "right");
}

#[test]
fn folding_client_specs_keeps_the_library_shared() {
    let (std, types) = prefix();
    let client = proverb_resolve::organization::read_embedded_script(
        "client",
        "spec mod api {
            pub struct Number { pub n: u32 }
            impl Number { pub fn get(self) -> u32; }
        }
        impl mod api {
            impl Number { fn get(self) -> u32 { self.n } }
        }
        fn read(x: api::Number) -> u32 { x.get() }",
        &Default::default(),
    )
    .unwrap();
    let resolved = proverb_resolve::resolve_organized_beside(
        std,
        vec![client.source],
        client.parsed,
        client.modules.into_iter().map(Some).collect(),
        vec![Default::default()],
        1,
    );
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let a = proverb_types::check_beside_prefix(
        types,
        &resolved,
        1,
        false,
        proverb_target::Target::host(),
    );
    assert_eq!(a.errors(), 0, "{}", a.render(&resolved));
    let (_, b) = after_prefix(PackageSource::from_example("fn other() {}"));
    assert!(std::ptr::eq(&a.sigs.fns[0], &b.sigs.fns[0]));
    assert!(std::ptr::eq(&a.sigs.impls[0], &b.sigs.impls[0]));
}

/// A program checked after the standard library's prefix (its resolution,
/// identities and signatures found alone) is checked as it is with the
/// library: every test package and litmus program.
#[test]
fn checking_beside_the_prefix_is_checking_with_the_library() {
    let target = proverb_target::Target::host();
    let (std, prefix) = prefix();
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
    for path in litmus() {
        let text = fs::read_to_string(&path).unwrap();
        cases.push((
            path.display().to_string(),
            PackageSource::from_example(&text),
        ));
    }
    proverb_resolve::in_parallel(cases.len(), 0, |i| {
        let (name, sources) = &cases[i];
        if sources.iter().any(|s| s.standard) {
            return;
        }
        let whole = resolve(sources.clone());
        let a = found(&whole, &beside_std(&whole, 1, true));
        let parsed = parse_all(sources, 1);
        let resolved = proverb_resolve::resolve_beside(std, sources.clone(), parsed, 1);
        let checked = proverb_types::check_beside_prefix(prefix, &resolved, 1, true, target);
        let b = found(&resolved, &checked);
        if let Some(at) = a.iter().zip(&b).position(|(x, y)| x != y) {
            let around = |bytes: &[u8]| {
                String::from_utf8_lossy(&bytes[at.saturating_sub(300)..(at + 100).min(bytes.len())])
                    .into_owned()
            };
            panic!(
                "{name}: differs at byte {at}:\n{}\n----\n{}",
                around(&a),
                around(&b)
            );
        }
        assert_eq!(a.len(), b.len(), "{name}: lengths differ");
    });
}

/// A standard function whose result is a `Some` hides a type its body
/// gives (`gen.some.result`); a caller sees it although the library's other
/// bodies are left unchecked.
#[test]
fn a_standard_some_result_is_found_beside_the_checked_library() {
    let mut std = proverb_resolve::standard();
    let any = std
        .files
        .iter_mut()
        .find(|(path, _)| path.ends_with("any.prvb"))
        .expect("the library has a module for trait values");
    any.1 = (any.1.to_string() + "\npub fn hidden_one() -> Some<|S: Copy| -> S> { 1u32 }\n").into();
    let user = PackageSource::from_example(
        "use std::any::hidden_one; fn main() { let _x = hidden_one(); }",
    );
    let mut sources = vec![std];
    sources.extend(user);
    let resolved = resolve(sources);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = beside_std(&resolved, 1, true);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let trees = proverb_types::typed_out::emit_all(&resolved, &checked);
    assert_eq!(trees.len(), 1);
    let main = trees[0].1.as_ref().expect("the library result must lower");
    assert!(
        main.tys
            .iter()
            .any(|ty| matches!(ty, proverb_typed::Ty::Int(_)))
    );
}

#[test]
fn exporting_on_the_body_worker_matches_the_batch_walk() {
    let (std, types) = prefix();
    let sources = PackageSource::from_example(
        "
        struct Boxed { x: u32 }
        trait Tr { fn f(a: u32) -> u32; }
        logic fn succ(n: Nat) -> Nat { n + 1 }
        logic fn law(n: Nat) -> @(succ(n) === unfold!(succ(n))) { _ }
        fn double(n: u32) -> u32 { n + n }
        fn main() -> u32 { double(21) }
    ",
    );
    let parsed = parse_all(&sources, 1);
    let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
    let target = proverb_target::Target::host();
    let batch = proverb_types::check_beside_prefix(types, &resolved, 1, true, target);
    let expected = proverb_types::typed_out::emit_all(&resolved, &batch);
    assert!(
        expected.len() >= 6 && expected.iter().all(|(_, t)| t.is_ok()),
        "{expected:?}"
    );
    for workers in [1, 4] {
        let (checked, _) = proverb_types::check_for_export(types, &resolved, workers, target, None);
        assert_eq!(checked.exported_functions(), 5);
        assert!(checked.bodies.is_empty() && checked.logical.is_empty());
        assert_eq!(
            proverb_types::typed_out::emit_all(&resolved, &checked),
            expected
        );
        let actual = proverb_types::typed_out::into_trees(&resolved, checked);
        assert_eq!(actual, expected);
    }
}

#[test]
fn private_items_keep_distinct_paths_across_file_and_worker_order() {
    let a = "// file: a.prvb\nstruct State { a: u32 }\nfn read(s: State) -> u32 { s.a }\n";
    let b = "// file: b.prvb\nstruct State { b: u32 }\nfn read(s: State) -> u32 { s.b }\n";
    let paths = |text: &str, workers| {
        let resolved = resolve(PackageSource::from_example(text));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = check_with_locals(&resolved, workers);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let mut paths = Vec::new();
        for (file, tree) in proverb_types::typed_out::emit_all(&resolved, &checked) {
            let file = &resolved.world.files[file as usize].path;
            if file.ends_with("other.prvb") {
                continue;
            }
            let tree = tree.unwrap();
            paths.push((file.clone(), tree.path_of(tree.path).to_string()));
        }
        paths.sort();
        paths
    };
    let original = paths(&format!("{a}{b}"), 1);
    let unique: std::collections::BTreeSet<_> = original.iter().map(|(_, path)| path).collect();
    assert_eq!(unique.len(), 4, "{original:?}");
    let reordered = format!("// file: other.prvb\nstruct Other {{}}\n{b}{a}");
    assert_eq!(paths(&reordered, 4), original);
}

/// A type's own `measure` hides the compiler's only where it may be named
/// (`types.snapshot.size`).
#[test]
fn a_private_measure_of_another_module_is_not_in_the_way() {
    let program = |vis| {
        format!(
            "// file: shop/shelf.prvb
            pub struct Shelf {{ pub width: u32 }}
            impl Shelf {{ {vis} fn measure(&self) -> u32 {{ self.width }} }}
            // file: main.prvb
            use std::logical::Snap;
            use shop::Shelf;
            logic fn number(s: Snap<Shelf>) -> Nat {{ Shelf::measure(s) }}
            fn main() {{}}"
        )
        .replace("            // file", "// file")
    };
    let errors = |vis| {
        let resolved = resolve(PackageSource::from_example(&program(vis)));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        check_with_locals(&resolved, 1).errors()
    };
    assert_eq!(errors(""), 0);
    assert_ne!(errors("pub"), 0);
}

#[test]
fn every_client_declaration_is_handed_over_once() {
    use proverb_types::typed_out;
    use std::sync::Mutex;

    let (std, types) = prefix();
    let sources = PackageSource::from_example(
        "struct Pair { first: u32, second: u32, small: @(first < 100) }
         enum Choice { One, Two }
         static NUMBER: u32 = 7u32;
         trait Value { type T; fn value(&self) -> u32; }
         impl Value for Pair { type T = u32; fn value(&self) -> u32 { self.first } }
         prop Fact(n: Nat);
         #[derive(Phantom)] struct Token<n: Nat> { _seal: () }
         fn first() -> u32 { 1u32 }
         fn last() -> u32 { 2u32 }",
    );
    let parsed = parse_all(&sources, 1);
    let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
    let target = proverb_target::Target::host();
    let batch = proverb_types::check_beside_prefix(types, &resolved, 1, true, target);
    assert_eq!(batch.errors(), 0, "{}", batch.render(&resolved));
    let expected = typed_out::emit_all(&resolved, &batch);
    let typed: Vec<_> = expected
        .iter()
        .map(|(_, tree)| tree.as_ref().unwrap())
        .collect();
    assert_eq!(typed.len(), 11, "{typed:?}");
    let identity = |tree: &proverb_typed::TypedDecl| {
        batch
            .sigs
            .identities
            .of(proverb_resolve::FileId(tree.file), tree.node.0)
            .unwrap()
    };
    let keys: Vec<_> = typed.iter().map(|t| identity(t)).collect();
    let memory = Memory::default();
    let cached = Some((&memory as &dyn SourceCache, true));
    for (workers, cache) in [(1, None), (4, cached), (1, cached)] {
        let observed = Mutex::new(Vec::new());
        let ready = |slot: proverb_types::ExportSlot, tree: &proverb_typed::TypedDecl| {
            assert_eq!(slot.key, identity(tree));
            assert!(slot.index < slot.capacity);
            let i = keys.iter().position(|k| *k == slot.key).unwrap();
            assert_eq!(slot.index, i);
            assert_eq!(typed[i], tree);
            observed.lock().unwrap().push(i);
        };
        let (checked, _) =
            proverb_types::check_and_stream(types, &resolved, workers, target, cache, &ready);
        let mut ids = observed.into_inner().unwrap();
        ids.sort_unstable();
        assert_eq!(ids, (0..typed.len()).collect::<Vec<_>>());
        assert_eq!(checked.exported_functions(), 4);
        assert!(checked.written_types.is_empty() && checked.associated.is_empty());
        assert_eq!(checked.render(&resolved), batch.render(&resolved));
        assert_eq!(typed_out::emit_all(&resolved, &checked), expected);
        assert_eq!(typed_out::into_trees(&resolved, checked), expected);
    }
}

#[test]
fn bad_declaration_never_publishes_a_partial_export() {
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    for source in [
        "struct Bad { s: Bad } fn ok() -> u32 { 1u32 }",
        "struct Bad { n: u32, proof: @(n + 1) } fn ok() -> u32 { 4u32 }",
        "struct Good { n: u32 } fn unused() -> u32 { true }",
    ] {
        let sources = PackageSource::from_example(source);
        let parsed = parse_all(&sources, 1);
        let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
        let batch = proverb_types::check_beside_prefix(types, &resolved, 1, true, target);
        assert!(batch.errors() > 0, "{source}");
        for workers in [1, 4] {
            let (checked, _) =
                proverb_types::check_for_export(types, &resolved, workers, target, None);
            assert_eq!(checked.render(&resolved), batch.render(&resolved));
            assert_eq!(checked.exported_functions(), 0);
            assert!(proverb_types::typed_out::into_trees(&resolved, checked).is_empty());
        }
    }
}

#[test]
fn receiving_a_tree_does_not_admit_a_target_with_a_bad_body() {
    let (std, types) = prefix();
    let sources =
        PackageSource::from_example("fn good() -> u32 { 42u32 } fn unused() -> u32 { true }");
    let parsed = parse_all(&sources, 1);
    let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
    let target = proverb_target::Target::host();
    let (reference, _) = proverb_types::check_for_export(types, &resolved, 1, target, None);
    assert!(reference.errors() > 0);
    let names = std::sync::Mutex::new(Vec::new());
    let ready = |_: proverb_types::ExportSlot, tree: &proverb_typed::TypedDecl| {
        let path = tree.path_of(tree.path).to_owned();
        names.lock().unwrap().push(path);
    };
    let (checked, _) = proverb_types::check_and_stream(types, &resolved, 4, target, None, &ready);
    assert_eq!(names.into_inner().unwrap(), ["example::good"]);
    assert_eq!(checked.exported_functions(), 0);
    assert_eq!(checked.errors(), reference.errors());
    assert_eq!(checked.render(&resolved), reference.render(&resolved));
}

#[test]
fn foreign_call_errors_survive_releasing_the_type_maps() {
    use proverb_types::typed_out::declaration_errors;
    let (std, types) = prefix();
    let sources = PackageSource::from_example(
        r#"import c "cache.h" { fn reset_cache(); fn unused(); }
        fn reset_twice() { reset_cache(); reset_cache(); }
        fn main() {}"#,
    );
    let parsed = parse_all(&sources, 1);
    let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
    let target = proverb_target::Target::host();
    let batch = proverb_types::check_beside_prefix(types, &resolved, 1, true, target);
    assert_eq!(batch.errors(), 0, "{}", batch.render(&resolved));
    let expected = declaration_errors(&resolved, &batch);
    assert_eq!(expected.len(), 1);
    let (file, error) = &expected[0];
    assert_eq!(error.code, codes::UNTRUSTED_FOREIGN);
    let source = resolved.world.file(*file).source();
    let text = |span: proverb_syntax::Span| &source.text[span.start as usize..span.end as usize];
    assert_eq!(text(error.primary.span), "reset_cache");
    assert_eq!(error.secondary.len(), 2);
    assert!(
        error
            .secondary
            .iter()
            .all(|site| text(site.span) == "reset_cache()")
    );
    assert!(error.secondary[0].span.start < error.secondary[1].span.start);
    // Exercise typed replay independently of the driver's decision to
    // publish a package's pending artifacts only after admission.
    let cache = Memory::default();
    for (workers, hits) in [(1, 0), (4, 2)] {
        let (checked, reuse) = proverb_types::check_for_export(
            types,
            &resolved,
            workers,
            target,
            Some((&cache, true)),
        );
        assert_eq!(reuse.bodies.reused, hits);
        assert!(reuse.differs.is_empty() && reuse.signatures_differ.is_empty());
        assert!(checked.bodies.is_empty() && checked.logical.is_empty());
        assert_eq!(declaration_errors(&resolved, &checked), expected);
    }
}

#[test]
fn written_contract_arguments_take_precedence_over_defaults() {
    let head = r#"
        use std::logical::Snap; use std::perm::Fungible;
        struct Tag<T> {}
        impl<T> Fungible for Tag<T> {
            fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ }
        }
        fn use_tag<T = u32>() needs(v: &Tag<T>) {}
        fn get<T = u32>() -> T needs(v: &Tag<T>) { loop {} }
    "#;
    for (body, errors) in [
        ("use_tag() # (&x);", 0),
        ("use_tag() # {v: &x};", 0),
        ("use_tag<bool>() # (&x);", 0),
        ("use_tag<u32>() # (&x);", 1),
        ("let value: bool = get() # (&x);", 0),
        ("let value: u32 = get() # (&x);", 1),
        ("let value: u32 = get() # (_);", 0),
        ("let value: bool = get() # (_);", 0),
        ("let value: bool = get();", 0),
    ] {
        let source = format!("{head} fn caller(x: &Tag<bool>) {{ {body} }}");
        let (resolved, checked) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let shown = checked.render(&resolved);
        assert_eq!(checked.errors(), errors, "{body}: {shown}");
        if errors != 0 {
            assert!(
                shown.contains("P0200") && shown.contains("bool") && shown.contains("u32"),
                "{body}: {shown}"
            );
        }
    }
}

#[test]
fn contract_arguments_follow_the_result_and_later_uses_in_scope() {
    let check = |text: &str, missing: bool| {
        let (resolved, checked) = after_prefix(PackageSource::from_example(text));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let shown = checked.render(&resolved);
        assert_eq!(checked.errors(), usize::from(missing), "{shown}");
        if missing {
            assert!(
                shown.contains("supply an explicit argument for k"),
                "{shown}"
            );
        }
    };
    for text in [
        include_str!("../../../../litmus/fn-contract/result-index-from-context.accept.prvb"),
        include_str!("../../../../litmus/fn-contract/needed-permission-from-context.accept.prvb"),
        include_str!("../../../../litmus/fn-contract/result-type-from-context.accept.prvb"),
        include_str!("../../../../litmus/fn-contract/inferred-from-a-later-use.accept.prvb"),
        include_str!("../../../../litmus/fn-contract/default-after-context.accept.prvb"),
    ] {
        check(text, false);
    }
    for text in [
        include_str!("../../../../litmus/fn-contract/result-index-not-from-scope.reject.prvb"),
        include_str!("../../../../litmus/fn-contract/inferred-from-a-later-block.reject.prvb"),
    ] {
        check(text, true);
    }
    // A proof hole leaves the index to ordinary inference.
    let source = "use std::lifetime::{Lifetime, Ref};
        fn make<k: Lifetime>() -> Ref<k, u32> needs(@(true)) gives(@(k === k)) { loop {} }
        fn caller<k: Lifetime>() -> Ref<k, u32> { make() # (_) }";
    check(source, false);
    check(&source.replace("make()", "make<k>()"), false);
    check(
        "use std::lifetime::{Lifetime, Ref};
        fn make<k: Lifetime>() -> Ref<k, u32> gives(@(k === k)) { loop {} }
        fn take<k: Lifetime>(x: Ref<k, u32>) needs(@(true)) {}
        fn pass<k: Lifetime>() { take<k>(make()) # (_); }",
        false,
    );
    check(
        "use std::lifetime::{Lifetime, Ref};
        fn same<k: Lifetime>(x: Ref<k, u32>) -> Ref<k, u32> gives(@(k === k)) { x }
        fn pass<k: Lifetime>(x: Ref<k, u32>) -> Ref<k, u32> { same(x) }",
        false,
    );
}

#[test]
fn signature_openings_preserve_the_visibility_of_one_layer() {
    let fixture: serde_json::Value = serde_json::from_str(include_str!(
        "../../../../litmus-packages/unfold-term/signature-private-field.reject.json"
    ))
    .unwrap();
    let source = fixture["files"]["app/src/lib.prvb"].as_str().unwrap();
    let check = |text: &str, hidden: Option<&str>| {
        let (resolved, checked) = after_prefix(PackageSource::from_example(text));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let shown = checked.render(&resolved);
        assert_eq!(checked.errors(), usize::from(hidden.is_some()), "{shown}");
        if let Some(name) = hidden {
            assert!(shown.contains("private") && shown.contains(name), "{shown}");
        }
    };
    check(source, Some("`b`"));
    check(&source.replace(", b: u32", ", pub b: u32"), None);
    check(
        &source.replace("pub logic fn ordered_eq", "logic fn ordered_eq"),
        None,
    );
    // A visible helper remains opaque even if its own body reads a private field.
    let helper = source.replace(
        "p.a <= p.b }",
        "Self::helper(p) }\n    pub logic fn helper(p: ModelOf<Pair>) -> Prop { p.a <= p.b }",
    );
    check(&helper, None);
    check(
        &helper.replace("pub logic fn helper", "logic fn helper"),
        Some("`helper`"),
    );
    check(
        &source.replace(
            "-> @(Self::ordered(p) === unfold!(Self::ordered(p))) { _ }",
            "-> Prop { unfold!(Self::ordered(p)) }",
        ),
        None,
    );
}

use proverb_types::identity::Identity;
use proverb_types::replay::{Revision, SourceCache};
type Key = (&'static str, Identity, Identity, Revision);
#[derive(Default)]
struct Memory(
    std::sync::Mutex<std::collections::HashMap<Key, Vec<u8>>>,
    Option<proverb_types::replay::ResidentBodies>,
);
impl SourceCache for Memory {
    fn resident(&self) -> Option<&proverb_types::replay::ResidentBodies> {
        self.1.as_ref()
    }

    fn read(
        &self,
        stage: &'static str,
        archive: Identity,
        slot: Identity,
        revision: Revision,
    ) -> Option<Vec<u8>> {
        self.0
            .lock()
            .unwrap()
            .get(&(stage, archive, slot, revision))
            .cloned()
    }
    fn write(
        &self,
        stage: &'static str,
        archive: Identity,
        slot: Identity,
        revision: Revision,
        bytes: Vec<u8>,
    ) {
        self.0
            .lock()
            .unwrap()
            .insert((stage, archive, slot, revision), bytes);
    }
}

#[test]
fn decoded_file_signatures_survive_eviction_after_collection() {
    let (std, types) = prefix();
    let mut cache = Memory(Default::default(), Some(Default::default()));
    for (workers, hits) in [(1, 0), (4, 1)] {
        let sources = PackageSource::from_example(
            "struct Token {}
             trait Read { fn read(self) -> u32; }
             impl Read for Token { fn read(self) -> u32 { 3u32 } }
             fn run(x: Token) -> u32 { x.read() }",
        );
        let parsed = parse_all(&sources, workers);
        let resolved = proverb_resolve::resolve_beside(std, sources, parsed, workers);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let (checked, reuse) = proverb_types::check_for_export(
            types,
            &resolved,
            workers,
            proverb_target::Target::host(),
            Some((&cache, true)),
        );
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        assert!(reuse.signatures_differ.is_empty());
        assert_eq!(reuse.signatures.reused, hits);
        cache.1 = reuse.resident;
        assert_eq!(cache.1.as_ref().unwrap().signature_hits, hits);
        // No portable directory or payload can satisfy the next request.
        cache.0.lock().unwrap().clear();
    }
}

#[test]
fn decoded_file_signatures_follow_numbering_and_external_aliases() {
    let (std, types) = prefix();
    let mut cache = Memory(Default::default(), Some(Default::default()));
    // Adding a declaration in a.prvb changes R's number in b.prvb.
    // It also shifts the function that identifies an opaque result.
    // Changing Word then changes only an answer read by b.prvb.
    let mut prior = None;
    for (extra, word, hits) in [
        (false, "u32", 0),
        (false, "u32", 2),
        (false, "u32", 2),
        (true, "u32", 0),
        (true, "u32", 2),
        (true, "u32", 2),
        (true, "u64", 0),
        (true, "u64", 2),
        (true, "u64", 2),
        (false, "u64", 0),
    ] {
        let added = if extra { "fn added() {}" } else { "" };
        let first = format!("pub(mod) type Word = {word}; {added}");
        let sources = vec![PackageSource {
            layout: Default::default(),
            name: "example".into(),
            standard: false,
            shown_under: String::new(),
            files: vec![
                ("a.prvb".into(), first.into()),
                (
                    "b.prvb".into(),
                    "struct R {} fn keep(x: R) -> R { x } fn width(x: Word) -> Word { x }
                     fn hidden() -> Some<|S: Copy| -> S> { 1u32 }
                     fn caller() -> Some<|T: Copy| -> T> { hidden() }"
                        .into(),
                ),
            ],
        }];
        let parsed = parse_all(&sources, 2);
        let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 2);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let id = resolved
            .world
            .items
            .iter()
            .rfind(|(_, item)| item.name == "R")
            .unwrap()
            .0;
        if let Some((old, was_extra)) = prior.replace((id, extra)) {
            assert_eq!(id != old, extra != was_extra);
        }
        let (checked, reuse) = proverb_types::check_for_export(
            types,
            &resolved,
            2,
            proverb_target::Target::host(),
            Some((&cache, true)),
        );
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        assert!(reuse.differs.is_empty() && reuse.signatures_differ.is_empty());
        cache.1 = reuse.resident;
        assert_eq!(
            cache.1.as_ref().unwrap().signature_hits,
            hits,
            "extra={extra} id={}",
            id.0
        );
    }
}

#[test]
fn replayed_opening_checks_the_current_definition() {
    let (std, types) = prefix();
    let cache = Memory::default();
    // Both the opener and the private helper hit on the edit. Even
    // when all three bodies hit, exposure must inspect today's definition.
    for (workers, expression, hits, errors) in [
        (1, "true", 0, 0),
        (4, "hidden()", 2, 1),
        (2, "hidden()", 3, 1),
        (2, "true", 3, 0),
    ] {
        let sources = PackageSource::from_example(&format!(
            "pub fn check() needs(@(unfold!(predicate()))) {{}}
            logic fn hidden() -> Prop {{ true }}
            pub logic fn predicate() -> Prop {{ {expression} }}"
        ));
        let parsed = parse_all(&sources, workers);
        let resolved = proverb_resolve::resolve_beside(std, sources, parsed, workers);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let (checked, reuse) = proverb_types::check_for_export(
            types,
            &resolved,
            workers,
            proverb_target::Target::host(),
            Some((&cache, true)),
        );
        let shown = checked.render(&resolved);
        assert_eq!(checked.errors(), errors, "{shown}");
        assert_eq!(reuse.bodies.reused, hits, "{shown}");
        assert!(reuse.differs.is_empty() && reuse.signatures_differ.is_empty());
        if errors != 0 {
            assert!(shown.contains("private helper `hidden`"), "{shown}");
        }
    }
}

#[test]
fn exporting_a_type_cannot_drop_a_requested_implementation() {
    use proverb_types::typed_out::emit_all;
    let fixture: serde_json::Value = serde_json::from_str(include_str!(
        "../../../../litmus-packages/impl-termination/derive-field-without.reject.json"
    ))
    .unwrap();
    let source = fixture["files"]["app/src/lib.prvb"].as_str().unwrap();
    for (text, missing) in [
        (source, Some("Clone")),
        (
            "use std::clone::Clone as Duplicate; #[derive(Duplicate)] struct S {}",
            Some("Duplicate"),
        ),
        ("trait Copy {} #[derive(Copy)] struct S {}", Some("Copy")),
        (
            "use std::marker::Copy as Duplicate; #[derive(Duplicate)] struct S {}",
            None,
        ),
        ("#[derive(Model, Copy)] struct S { x: u32 }", None),
        ("#[derive(Logical)] struct S { n: Nat }", None),
        ("#[derive(!Discard)] struct S {}", None),
    ] {
        let (resolved, checked) = after_prefix(PackageSource::from_example(text));
        assert_eq!(resolved.errors(), 0, "{text}: {}", resolved.render());
        assert_eq!(checked.errors(), 0, "{text}: {}", checked.render(&resolved));
        let failures: Vec<_> = emit_all(&resolved, &checked)
            .into_iter()
            .filter_map(|(_, t)| t.err())
            .collect();
        assert_eq!(
            failures.len(),
            usize::from(missing.is_some()),
            "{text}: {failures:?}"
        );
        if let Some(name) = missing {
            assert!(failures[0].what.contains(name), "{text}: {failures:?}");
        }
    }
}

#[test]
fn trusted_returns_require_the_same_root_by_value() {
    let package = |name: &str| {
        let text = fs::read_to_string(
            here().join(format!("../../../litmus-packages/trust-roots/{name}.json")),
        )
        .unwrap();
        let fixture: serde_json::Value = serde_json::from_str(&text).unwrap();
        fixture["files"]["app/src/lib.prvb"]
            .as_str()
            .unwrap()
            .to_owned()
    };
    let grant = package("import-mints-root.reject");
    let wrapper = package("import-mints-root-in-field.reject");
    let returned = package("import-returns-root-taken.accept");
    for (text, root) in [
        (grant.clone(), Some("Abort")),
        (wrapper.clone(), Some("Abort")),
        (returned, None),
        (grant.replace("gives", "needs(&Abort) gives"), Some("Abort")),
        (grant.replace("gives", "needs(Heap) gives"), Some("Abort")),
        (grant.replace("Abort", "Globals"), Some("Globals")),
        (grant.replace("Abort", "Heap"), Some("Heap")),
        (
            grant
                .replace("Abort", "Heap")
                .replace("fn grant", "fn start"),
            Some("Heap"),
        ),
        (
            format!(
                "use std::perm::Abort as Stop; {}",
                grant.replace("Abort", "Stop")
            ),
            Some("Abort"),
        ),
        // The local namesake is an ordinary result. A contract entry
        // would independently require a Fungible implementation.
        (
            format!(
                "struct Abort {{}} {}",
                grant.replace("gives(Abort)", "-> Abort")
            ),
            None,
        ),
        (
            format!(
                "struct Wrap<T: ?Discard> {{ value: T }} {}",
                grant.replace("gives(Abort)", "-> Wrap<Heap>")
            ),
            Some("Heap"),
        ),
        (wrapper.replace("authority: Abort", "authority: u32"), None),
        (
            wrapper.replace("-> CanStop", "-> CanStop needs(Abort)"),
            None,
        ),
        (
            grant.replace("gives", "needs(&mut Abort) gives"),
            Some("Abort"),
        ),
        (
            grant.replace("gives(Abort)", "-> (u32, Heap)"),
            Some("Heap"),
        ),
        (
            format!(
                "enum E {{ Empty, Full(Globals) }} {}",
                grant.replace("gives(Abort)", "-> E")
            ),
            Some("Globals"),
        ),
        (
            format!(
                "use std::mem::Ptr; struct Wrap<T: ?Discard> {{ ptr: Ptr<T> }} {}",
                grant.replace("gives(Abort)", "-> Wrap<Heap>")
            ),
            None,
        ),
    ] {
        let (resolved, checked) = after_prefix(PackageSource::from_example(&text));
        assert_eq!(resolved.errors(), 0, "{text}: {}", resolved.render());
        let report = checked.render(&resolved);
        assert_eq!(
            checked.errors(),
            usize::from(root.is_some()),
            "{text}: {report}"
        );
        if let Some(name) = root {
            assert!(
                report.contains(&format!(
                    "a trusted declaration cannot give {name} it does not take"
                )),
                "{text}: {report}"
            );
        }
    }
}

#[test]
fn trusted_declarations_leave_other_modules_permissions_alone() {
    let source = |items: &str, sig: &str| {
        format!(
            "use foundation::corp::{{AllocId, Claim, Corp, Fresh, Holding}}; \
             use foundation::mem::Loc; use foundation::perm::{{Asset, Charter, Share}}; \
             use std::heap::Grant; use std::mem::Ptr; \
             struct Pool {{}} const POOL: AllocId = AllocId::of<Pool>(); {items} \
             import c \"pool.h\" {{ trusted \"the pool's own books\" fn pool{sig}; }}"
        )
    };
    let slot = "pub struct Slot<a: Loc> { pub g: Grant<u32, a, 1> }";
    let block = "#[derive(!Discard)] struct Block<a: Loc, k: AllocId> { f: Fresh<a, 64, 8, k> }";
    let live = "#[derive(Phantom, !Discard)] pub struct Live { _seal: () }";
    let gives = |name: &str| format!("cannot give `{name}`");
    let changes = |name: &str| format!("cannot change `{name}`");
    let open = |name: &str| format!("`{name}` can be any allocator");
    let cases = [
        // given, at any depth and in either place a result is written
        (
            "",
            "() -> (a: Loc, g: Grant<u32, a, 1>)",
            Some(gives("Grant")),
        ),
        (
            "",
            "<a: Loc>() gives(Grant<u32, a, 1>)",
            Some(gives("Grant")),
        ),
        (
            slot,
            "() -> Option<(a: Loc, s: Slot<a>)>",
            Some(gives("Grant")),
        ),
        (slot, "<a: Loc>() -> [Slot<a>; 2]", Some(gives("Grant"))),
        (
            "",
            "<S: Charter, K: Corp<Stake = S>, x: S>() -> Holding<S, K, x>",
            Some(gives("Holding")),
        ),
        (
            "",
            "<K: ?Discard, I: Logical + Copy, G: ?Discard, i: I>() -> Claim<K, I, G, i>",
            Some(gives("Claim")),
        ),
        // changed
        (
            "",
            "<a: Loc>(g: &mut Grant<u32, a, 1>)",
            Some(changes("Grant")),
        ),
        (
            "",
            "<a: Loc>() needs(&mut Grant<u32, a, 1>)",
            Some(changes("Grant")),
        ),
        (
            "",
            "<a: Loc>(f: &mut Fresh<a, 64, 8, POOL>)",
            Some(changes("Fresh")),
        ),
        // taken, by a declaration that does not say whose it was
        (
            "",
            "<a: Loc, from: AllocId>(f: Fresh<a, 64, 8, from>)",
            Some(open("from")),
        ),
        (
            block,
            "<a: Loc, from: AllocId>(f: Option<Block<a, from>>)",
            Some(open("from")),
        ),
        (
            "",
            "<a: Loc>() needs(Fresh<a, 64, 8, {AllocId::of<Pool>()}>)",
            Some("is not a named constant".to_string()),
        ),
        // new memory, from any allocator
        ("", "() -> Option<(a: Loc, f: Fresh<a, 64, 8, POOL>)>", None),
        (
            "",
            "() -> (a: Loc, f: Fresh<a, 64, 8, {AllocId::of<Pool>()}>)",
            None,
        ),
        // back to the one it names
        ("", "<a: Loc>(f: Fresh<a, 64, 8, POOL>)", None),
        (block, "<a: Loc>(f: Option<Block<a, POOL>>)", None),
        // lent, or taken and not given back
        (
            "",
            "<a: Loc, from: AllocId>(f: &Fresh<a, 64, 8, from>)",
            None,
        ),
        ("", "<a: Loc>(g: &Grant<u32, a, 1>)", None),
        ("", "<a: Loc>(g: Grant<u32, a, 1>)", None),
        // a claim at an asset, and the module's own permission
        (
            "",
            "<C: Charter, l: Asset<C>, x: C>() -> Share<C, l, x>",
            None,
        ),
        (live, "(f: &mut Live) -> (g: Live)", None),
        // a pointer to a permission, or its value in logic, holds none
        (
            "struct Slots<a: Loc> { p: Ptr<Grant<u32, a, 1>>, n: Snap<Grant<u32, a, 1>> }",
            "<a: Loc>() -> Slots<a>",
            None,
        ),
    ];
    for (items, sig, error) in cases {
        let text = source(items, sig);
        let (resolved, checked) = after_prefix(PackageSource::from_example(&text));
        assert_eq!(resolved.errors(), 0, "{sig}: {}", resolved.render());
        let report = checked.render(&resolved);
        let Some(what) = error else {
            assert_eq!(checked.errors(), 0, "{sig}: {report}");
            continue;
        };
        // a contract entry that is not `Fungible` has an error of its own
        assert_eq!(report.matches("error[P0290]").count(), 1, "{sig}: {report}");
        assert!(report.contains(&what), "{sig}: {report}");
    }
}

#[test]
fn associated_permissions_require_the_interfaces_fungible_bound() {
    let source = r#"trait Pred<T> { type Needs; fn test(&self, x: &T) -> bool needs(&Needs); }"#;
    let std = "use std::perm::Fungible;";
    for (prefix, ty, contract, valid) in [
        ("", "Needs", "needs(&Needs)", false),
        ("", "Kept", "gives(Kept)", false),
        ("", "Needs", "", true),
        (std, "Needs: Fungible", "needs(&Needs)", true),
        (
            "use std::perm::Fungible as F;",
            "Kept: F",
            "gives(Kept)",
            true,
        ),
        (
            "trait Fungible {}",
            "Needs: Fungible",
            "needs(&Needs)",
            false,
        ),
        (
            "use std::perm::Fungible; trait Strong: Fungible {}",
            "Needs: Strong",
            "needs(&Needs)",
            true,
        ),
        (std, "Needs; type Other: Fungible", "needs(&Needs)", false),
        (std, "Needs; type Other: Fungible", "needs(&Other)", true),
    ] {
        let text = format!(
            "{prefix} {}",
            source
                .replace("type Needs;", &format!("type {ty};"))
                .replace("needs(&Needs)", contract)
        );
        let (resolved, checked) = after_prefix(PackageSource::from_example(&text));
        assert_eq!(resolved.errors(), 0, "{text}: {}", resolved.render());
        let report = checked.render(&resolved);
        assert_eq!(checked.errors(), usize::from(!valid), "{text}: {report}");
        if !valid {
            assert!(
                report.contains("is not bounded by Fungible") && report.contains("P0225"),
                "{text}: {report}"
            );
        }
    }
}

#[test]
fn required_members_are_checked_even_in_an_unused_implementation() {
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    let interface = "trait Value { type T; fn load(&self) -> u32; fn more(&self) -> u32 { 1u32 } }";
    let mut rendered = String::new();
    for (decl, body, errors) in [
        (interface, "", 1),
        (interface, "..", 0),
        (interface, "type T; fn load(&self) -> u32 { 1u32 }", 1),
        (interface, "type T = u32; fn load(&self) -> u32 { 1u32 }", 0),
        ("trait Value { type T = u32; }", "", 0),
        (
            "// file: trait.prvb\npub(mod) trait Value { type T; }\n// file: impl.prvb\n",
            "",
            1,
        ),
    ] {
        let source = format!("{decl}\nstruct S {{}}\nimpl Value for S {{ {body} }}");
        let sources = PackageSource::from_example(&source);
        let parsed = parse_all(&sources, 1);
        let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let batch = proverb_types::check_beside_prefix(types, &resolved, 1, true, target);
        assert_eq!(
            batch.errors(),
            errors,
            "{source}\n{}",
            batch.render(&resolved)
        );
        rendered.push_str(&batch.render(&resolved));
        let (checked, _) = proverb_types::check_for_export(types, &resolved, 4, target, None);
        assert_eq!(checked.render(&resolved), batch.render(&resolved));
        if errors != 0 {
            assert!(proverb_types::typed_out::into_trees(&resolved, checked).is_empty());
        }
    }
    let mut wrong = vec![];
    recorded(
        &here().join("tests/required-members.txt"),
        &format!("{}\n", rendered.trim_end()),
        &mut wrong,
    );
    assert!(wrong.is_empty(), "{rendered}");
}

#[test]
fn inherited_associated_types_use_the_selected_head_and_respect_overrides() {
    use proverb_typed::{DeclKind, IntTy, Ty};
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    let source = "// file: interface.prvb
        pub(mod) trait Value<A> { type Output = A; type Owner = Self; }
        // file: impl.prvb
        struct S {}
        impl Value<u32> for S {}
        impl Value<bool> for S { type Output = u64; }
        fn read(x: <S as Value<u32>>::Output) -> u32 { x }
        fn other(x: <S as Value<bool>>::Output) -> u64 { x }";
    let sources = PackageSource::from_example(source);
    let parsed = parse_all(&sources, 1);
    let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    for workers in [1, 4] {
        let (checked, _) = proverb_types::check_for_export(types, &resolved, workers, target, None);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let mut outputs = Vec::new();
        for (_, tree) in proverb_types::typed_out::into_trees(&resolved, checked) {
            let tree = tree.unwrap();
            let DeclKind::Impl(imp) = &tree.kind else {
                continue;
            };
            assert_eq!(imp.assoc_tys.len(), 2);
            let value = |name| {
                let (_, ty) = imp.assoc_tys.iter().find(|(n, _)| n == name).unwrap();
                &tree.tys[ty.0 as usize]
            };
            assert_eq!(value("Owner"), &tree.tys[imp.self_ty.0 as usize]);
            outputs.push(value("Output").clone());
        }
        assert_eq!(outputs, [Ty::Int(IntTy::U32), Ty::Int(IntTy::U64)]);
    }
}

#[test]
fn inherited_associated_types_still_require_the_declared_classes() {
    let (std, types) = prefix();
    let sources = PackageSource::from_example(
        "trait Family { type Out: Copy = Self; } struct MoveOnly {} impl Family for MoveOnly {}",
    );
    let parsed = parse_all(&sources, 1);
    let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let batch = proverb_types::check_beside_prefix(
        types,
        &resolved,
        1,
        true,
        proverb_target::Target::host(),
    );
    let report = batch.render(&resolved);
    assert!(report.contains("is not `Copy`"), "{report}");
}

#[test]
fn logic_rejects_runtime_calls_before_checking_argument_modes() {
    for attr in ["", "#[attr(Erase)]"] {
        let source = format!(
            "#[derive(Phantom)] struct Token {{}}
             {attr} fn observe(_x: &Token) {{}}
             logic fn bad(t: Snap<Token>) -> @(observe(t) === ()) {{ _ }}"
        );
        let resolved = resolve(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = check(&resolved, 1);
        let diagnostics = checked.render(&resolved);
        assert_eq!(checked.errors(), 1, "{diagnostics}");
        assert!(diagnostics.contains("P0230"), "{diagnostics}");
    }
}

#[test]
fn opening_a_logic_function_does_not_open_its_arguments() {
    let source = "fn value() -> u32 { 0 }
        logic fn same(n: Nat) -> Nat { n }
        logic fn bad() -> Nat { unfold!(same(value())) }";
    let resolved = resolve(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = check(&resolved, 1);
    let diagnostics = checked.render(&resolved);
    assert_eq!(checked.errors(), 1, "{diagnostics}");
    assert!(diagnostics.contains("P0230"), "{diagnostics}");
}

#[test]
fn logical_arguments_are_not_silently_discarded_on_non_functions() {
    for ty in [
        "Nat<Prop>",
        "A<Nat>",
        "A(0)",
        "bool<Nat>",
        "Prop<u32>",
        "Int<A>",
    ] {
        let source = format!("logic fn bad<A: Logical + Copy>(n: {ty}) -> Nat {{ 42 }}");
        let resolved = resolve(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = check(&resolved, 1);
        let diagnostics = checked.render(&resolved);
        assert_eq!(checked.errors(), 1, "{ty}: {diagnostics}");
        assert!(diagnostics.contains("P0201"), "{ty}: {diagnostics}");
    }
}

#[test]
fn final_reads_require_a_postcondition_and_an_exclusive_borrow() {
    for (source, valid) in [
        (
            "fn f(x:&mut bool) gives(@(final!(x) === true)) { x=true; }",
            true,
        ),
        ("fn f(x:bool) gives(@(final!(x) === true)) {}", false),
        ("fn f(x:&bool) gives(@(final!(x) === true)) {}", false),
        ("fn f(x:&mut bool) needs(@(final!(x) === false)) {}", false),
        (
            "fn f(x:&mut bool) needs(@(model!(final!(x)) === true)) {}",
            false,
        ),
        (
            "fn f(x:&mut bool) { let h=prove!(final!(x) === true); }",
            false,
        ),
    ] {
        let resolved = resolve(PackageSource::from_example(source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = check(&resolved, 1);
        let diagnostics = checked.render(&resolved);
        assert_eq!(
            checked.errors(),
            usize::from(!valid),
            "{source}: {diagnostics}"
        );
        if !valid {
            assert!(diagnostics.contains("P0202"), "{source}: {diagnostics}");
        }
    }
}

#[test]
fn unfolding_uses_the_selected_implementation_in_either_order() {
    let default = "impl Value for Wrapper<u8> {}";
    let explicit = "impl Value for Wrapper<u32> { logic fn value() -> Nat { 1 } }";
    for (a, b) in [(default, explicit), (explicit, default)] {
        for (ty, allowed) in [("u32", true), ("u8", false)] {
            let code = format!(
                "struct Wrapper<T> {{ value: T }}
                trait Value {{ logic fn value() -> Nat {{ 0 }} }}
                {a}
                {b}
                impl Wrapper<u32> {{
                    logic fn opened() -> Nat {{ unfold!(<Wrapper<{ty}> as Value>::value()) }}
                }}"
            );
            let resolved = resolve(PackageSource::from_example(&code));
            assert_eq!(resolved.errors(), 0, "{}", resolved.render());
            for checked in [check(&resolved, 1), check_with_locals(&resolved, 2)] {
                assert_eq!(
                    checked.errors(),
                    usize::from(!allowed),
                    "{}",
                    checked.render(&resolved)
                );
                if !allowed {
                    assert!(checked.render(&resolved).contains("P0250"));
                }
            }
        }
    }
}

#[test]
fn an_implementation_where_clause_constrains_default_method_selection() {
    for (header, missing) in [
        ("impl<T: Marker> Keep for W<T>", "u32"),
        ("impl<T> Keep for W<T> where T: Marker", "u32"),
        ("impl<T: Ord> Keep for W<T>", "W<u8>"),
    ] {
        let source = format!(
            r#"
            trait Marker {{ }}
            trait Keep {{ fn get(&self) -> u32 {{ 42 }} }}
            struct W<T> {{ value: T }}
            {header} {{ }}
            impl Marker for u8 {{ }}
            fn good(w: &W<u8>) -> u32 {{ w.get() }}
            fn bad(w: &W<{missing}>) -> u32 {{ w.get() }}
        "#
        );
        let resolved = resolve(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        for checked in [check(&resolved, 1), check_with_locals(&resolved, 2)] {
            let rendered = checked.render(&resolved);
            assert_eq!(checked.errors(), 1, "{source}\n{rendered}");
            assert!(
                rendered.contains("P0225") && rendered.contains(&format!("W<{missing}>")),
                "{rendered}"
            );
        }
    }
}

#[test]
fn pointer_sized_identity_cannot_supply_fixed_width_trait_evidence() {
    for fixed in ["u32", "u64"] {
        let source = format!(
            r#"
            trait Flag {{ fn value(&self) -> u32; }}
            impl Flag for usize {{ fn value(&self) -> u32 {{ 42 }} }}
            fn read<T: Flag>(x: &T) -> u32 {{ x.value() }}
            fn main() -> u32 {{ let x = 1{fixed}; read(&x) }}
        "#
        );
        let resolved = resolve(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 1, "{}", checked.render(&resolved));
        assert!(
            checked.render(&resolved).contains("P0225"),
            "usize evidence leaked to {fixed}"
        );
    }
}

#[test]
fn malformed_class_requirements_are_rejected_at_declaration() {
    for source in [
        "trait Bad { type Out: Copy<u32>; }",
        "trait Bad { type Out: Copy(7); }",
        "trait Bad { type Out: ?Discard(7); }",
        "trait Bad { type Out: ?Discard<u32>; }",
        "trait Bad<T: Copy<u32>> { }",
    ] {
        let resolved = resolve(PackageSource::from_example(source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        for checked in [check(&resolved, 1), check_with_locals(&resolved, 2)] {
            let rendered = checked.render(&resolved);
            assert!(rendered.contains("P0201"), "{source}\n{rendered}");
        }
    }
}

#[test]
fn a_trait_parameter_requirement_is_checked_on_unused_implementations() {
    for header in ["Keep<T: Marker>", "Keep<T> where T: Marker", "Keep<T: Ord>"] {
        let source = format!(
            "trait Marker {{}} impl Marker for u8 {{}} struct W {{}}
             trait {header} {{ fn get(&self) -> u32 {{ 42 }} }}
             impl Keep<u8> for W {{}}
             impl Keep<W> for W {{}}"
        );
        let resolved = resolve(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        for checked in [check(&resolved, 1), check_with_locals(&resolved, 2)] {
            let rendered = checked.render(&resolved);
            assert_eq!(checked.errors(), 1, "{source}\n{rendered}");
            assert!(
                rendered.contains("P0225") && rendered.contains("W:"),
                "{rendered}"
            );
        }
    }
}

#[test]
fn replay_relocates_a_named_permission_output_with_its_call() {
    let (std, types) = prefix();
    let cache = Memory::default();
    let mut previous = None;
    for (workers, extra) in [(1, ""), (4, "fn extra() {}")] {
        let source = format!(
            "use std::lifetime::{{Alive, Lifetime}};
            {extra}
            fn pass<k: Lifetime>() needs(Alive<k>) gives(Alive<k>) {{}}
            fn caller<k: Lifetime>() needs(own: Alive<k>) gives(Alive<k>) {{
                let _ # returned = pass<k>() # (own);
                pass<k>() # (returned);
            }}"
        );
        let sources = PackageSource::from_example(&source);
        let parsed = parse_all(&sources, workers);
        let resolved = proverb_resolve::resolve_beside(std, sources, parsed, workers);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let (checked, reuse) = proverb_types::check_with_cache(
            &resolved,
            workers,
            proverb_target::Target::host(),
            &cache,
            true,
            Some(types),
        );
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        assert!(reuse.differs.is_empty() && reuse.signatures_differ.is_empty());
        let names: Vec<_> = checked
            .sigs
            .fns
            .iter()
            .zip(&checked.bodies)
            .filter(|(f, _)| f.name == "caller")
            .filter_map(|(_, body)| body.as_ref())
            .flat_map(|body| body.calls.values())
            .flat_map(|call| call.output_names.iter().copied())
            .collect();
        let [(0, token)] = names[..] else {
            panic!("{names:?}")
        };
        if let Some(old) = previous {
            assert!(reuse.bodies.reused >= 2);
            assert_ne!(old, token);
        }
        previous = Some(token);
    }
}

/// A stored body is read back at another place in its file after an edit
/// above it. Each type in it that names a syntax node, as the argument of
/// a written index does, has to name the same node there: its trees are
/// those that a check from nothing gives.
#[test]
fn a_stored_body_follows_an_edit_above_it() {
    let (std, types) = prefix();
    let mut cases = vec![(
        "indices".to_string(),
        "use std::lifetime::Scope;
            struct Of<n: Nat> { x: u32, is: @(x === n) }
            struct Pair { n: Nat, x: Of<{n}> }
            fn make<n: Nat>(x: u32, is: @(x === n)) -> Of<n> { Of { x, is } }
            fn same<n: Nat>(a: &Of<n>, b: &Of<n>) {}
            fn an_argument(x: u32, small: @(x < 10)) -> u32 {
                let y = x + 1;
                let made = make<{x + 1}>(y, _);
                made.x
            }
            fn a_local(x: u32) -> u32 {
                let n: Nat = x;
                let made = make<{n}>(x, _);
                made.x
            }
            fn a_field(pair: &Pair) { same(&pair.x, &pair.x); }
            const FULL: Nat = 10;
            fn a_constant(of: &Of<FULL>) { same(&of, &of); }
            fn a_scope<S: Scope<Inside = u32>>(s: &S) -> u32 { using s as v { v } }"
            .to_string(),
    )];
    for path in sorted(&here().join("tests/typed")) {
        if path.extension().is_some_and(|e| e == "prvb") {
            cases.push((
                path.display().to_string(),
                fs::read_to_string(&path).unwrap(),
            ));
        }
    }
    let program = |text: &str| {
        let sources = PackageSource::from_example(text);
        let parsed = parse_all(&sources, 1);
        let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        resolved
    };
    let check = |resolved: &proverb_resolve::Resolved, cache: &Memory| {
        let host = proverb_target::Target::host();
        let (checked, reuse) =
            proverb_types::check_with_cache(resolved, 1, host, cache, false, Some(types));
        assert_eq!(checked.errors(), 0, "{}", checked.render(resolved));
        (checked, reuse.bodies.reused)
    };
    let names: Vec<String> = cases.iter().map(|(name, _)| name.clone()).collect();
    every(&names, |i| {
        let (name, text) = &cases[i];
        let cache = Memory::default();
        check(&program(text), &cache);
        let moved = program(&format!("fn added_above() {{}}\n{text}"));
        let (stored, reused) = check(&moved, &cache);
        assert!(reused > 0, "{name}");
        let (fresh, _) = check(&moved, &Memory::default());
        let trees = |checked| proverb_types::typed_out::emit_all(&moved, checked);
        assert!(trees(&stored) == trees(&fresh), "{name}");
    });
}

#[test]
fn forwarding_a_dictionary_preserves_receiver_and_class_requirements() {
    let source = "
        trait Marker {}
        fn take<T: Marker + Copy>(value: &T) {}
        fn pass<T: Marker + Copy>(value: &T) { take(&value); }
        fn wrong_receiver<T: Marker, U: Copy>(t: &T, value: &U) { take(&value); }
        fn missing_copy<T: Marker>(value: &T) { take(&value); }
        fn drop_value<T: Marker>(value: &T) {}
        fn missing_discard<T: ?Discard + Marker>(value: &T) { drop_value(&value); }";
    let r = resolve(PackageSource::from_example(source));
    assert_eq!(r.errors(), 0, "{}", r.render());
    for checked in [check(&r, 1), check_with_locals(&r, 4)] {
        let rendered = checked.render(&r);
        assert_eq!(checked.errors(), 3, "{rendered}");
        assert_eq!(
            checked
                .files
                .iter()
                .flat_map(|f| &f.diags)
                .filter(|d| d.code == codes::GENERIC_REQUIREMENT)
                .count(),
            3,
            "{rendered}"
        );
        for name in ["wrong_receiver", "missing_copy", "missing_discard"] {
            assert!(rendered.contains(name), "{rendered}");
        }
    }
}

#[test]
fn associated_permission_bounds_follow_a_renamed_fungible_trait() {
    let source = r#"
        use std::perm::Shareable;
        trait Pred { type Needs: Shareable; fn test(&self) -> bool needs(&Needs); }
    "#;
    let mut packages = proverb_resolve::with_std(PackageSource::from_example(source));
    // `Fungible` is declared in `foundation` and re-exported by `std`
    for library in packages.iter_mut().filter(|p| p.standard) {
        for (_, text) in &mut library.files {
            *text = text.replace("Fungible", "Shareable").into();
        }
    }
    let resolved = resolve(packages);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    for checked in [check(&resolved, 1), check_with_locals(&resolved, 4)] {
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    }
}

#[test]
fn primitive_operations_reject_generic_arguments() {
    for (args, expected) in [("", 0), ("<bool>", 6)] {
        let source = format!(
            "
            fn size(xs: &[u32]) -> usize {{ xs.len{args}() }}
            fn bits(x: f32) -> u32 {{ x.to_bits{args}() }}
            fn float(x: u32) -> f32 {{ f32::from_bits{args}(x) }}
            fn float_base(x: u32) -> f32 {{ f32{args}::from_bits(x) }}
            fn letter_base(x: u32) -> char {{ char{args}::from(x) }}
            fn letter(x: u32) -> char {{ char::from{args}(x) }}"
        );
        let resolved = resolve(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        for checked in [check(&resolved, 1), check_with_locals(&resolved, 4)] {
            let rendered = checked.render(&resolved);
            assert_eq!(checked.errors(), expected, "{rendered}");
            let wrong = checked
                .files
                .iter()
                .flat_map(|file| &file.diags)
                .filter(|d| d.code == codes::WRONG_COUNT)
                .count();
            assert_eq!(wrong, expected, "{rendered}");
        }
    }
}

#[test]
fn replay_relocates_primitive_calls_and_their_operands() {
    use proverb_types::BuiltinOp;
    let (std, types) = prefix();
    let cache = Memory::default();
    let mut previous = None;
    for (workers, extra) in [(1, ""), (4, "fn extra() {}")] {
        let source = format!(
            "{extra}
            fn count(xs: &[u32]) -> usize {{ xs.len() }}
            fn roundtrip(x: u32) -> u32 {{ f32::from_bits(x).to_bits() }}
            fn letter(code: u32) -> char {{ char::from(code) }}"
        );
        let sources = PackageSource::from_example(&source);
        let parsed = parse_all(&sources, workers);
        let resolved = proverb_resolve::resolve_beside(std, sources, parsed, workers);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let (checked, reuse) = proverb_types::check_with_cache(
            &resolved,
            workers,
            proverb_target::Target::host(),
            &cache,
            true,
            Some(types),
        );
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        assert!(reuse.differs.is_empty() && reuse.signatures_differ.is_empty());
        let client = proverb_resolve::FileId((resolved.world.files.len() - 1) as u32);
        let file = resolved.world.file(client);
        let mut found = Vec::new();
        // The prefix can contain its own builtins (e.g. slice lengths).
        // Node indices are local to the file that owns the function.
        for (id, body) in checked.bodies.iter().enumerate() {
            let Some(body) = body else { continue };
            if checked.sigs.fns[id].file != client {
                continue;
            }
            for (&call, &(op, operand)) in &body.builtins {
                let text = |index| file.parsed.tree.node(index).text(&file.text);
                found.push((call, op, text(call), text(operand)));
            }
        }
        found.sort_by_key(|entry| entry.0);
        let calls: Vec<_> = found
            .iter()
            .map(|&(_, op, call, operand)| (op, call, operand))
            .collect();
        assert_eq!(
            calls,
            [
                (BuiltinOp::Length, "xs.len()", "xs"),
                (
                    BuiltinOp::FloatToBits,
                    "f32::from_bits(x).to_bits()",
                    "f32::from_bits(x)"
                ),
                (BuiltinOp::FloatFromBits, "f32::from_bits(x)", "x"),
                (BuiltinOp::CharFrom, "char::from(code)", "code"),
            ]
        );
        if let Some(old) = previous {
            assert!(reuse.bodies.reused >= 3);
            assert_ne!(old, found[0].0);
        }
        previous = Some(found[0].0);
    }
}

#[test]
fn a_generic_model_definition_applies_at_its_declared_head() {
    // Compare only the carriers here. The proof itself is a separate
    // obligation, and a model type supplies no equality of values.
    for (head, actual, passes) in [
        ("Wrap<T>", "bool", true),
        ("Wrap<T>", "u32", false),
        ("Wrap<(T, T)>", "bool", false),
    ] {
        let text = format!(
            r#"
            use std::logical::Model;
            struct Wrap<T> {{ value: T }}
            impl<T> Model for {head} {{
                type M = bool;
                logic fn model(s: Snap<Self>) -> bool {{ true }}
            }}
            fn same(r: Wrap<u32>, b: {actual}) {{ prove!(model!(r) === model!(b)); }}
        "#
        );
        let r = resolve(PackageSource::from_example(&text));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let checked = check_with_locals(&r, 1);
        assert_eq!(
            checked.errors() == 0,
            passes,
            "{text}: {}",
            checked.render(&r)
        );
        if !passes {
            assert!(
                checked.render(&r).contains("P0200"),
                "{}",
                checked.render(&r)
            );
        }
    }
}

#[test]
fn a_method_on_the_model_needs_only_the_types_own_bounds() {
    for (extra, passes) in [("", true), (" + Stronger", false)] {
        let text = format!(
            r#"
            use std::logical::Model;
            trait Parent {{}}
            trait Source: Parent {{}}
            trait Stronger {{}}
            struct Value<T: Source> {{ inner: T }}
            #[derive(Logical, Copy)]
            pub struct Reading {{ ok: bool }}
            impl Reading {{
                pub logic fn ready(self) -> bool {{ self.ok }}
            }}
            impl<T: Source{extra}> Model for Value<T> {{
                type M = Reading;
                logic fn model(s: Snap<Self>) -> Reading {{ Reading {{ ok: true }} }}
            }}
            impl<T: Source> Value<T> {{
                fn ready(&self) -> bool {{ false }}
            }}
            fn use_it<T: Source>(x: &Value<T>) needs(@(x.ready())) {{}}
            "#
        );
        let r = resolve(PackageSource::from_example(&text));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let checked = check_with_locals(&r, 1);
        assert_eq!(checked.errors() == 0, passes, "{}", checked.render(&r));
        if !passes {
            assert!(
                checked.render(&r).contains("P0230"),
                "{}",
                checked.render(&r)
            );
        }
    }
}

#[test]
fn replay_keeps_logical_definitions_separate_from_erased_functions() {
    let (std, types) = prefix();
    let cache = Memory::default();
    let sources = PackageSource::from_example(
        "use std::lifetime::{Alive, Lifetime};
         logic fn zero() -> Nat { 0 }
         #[attr(Erase)] fn pass<k: Lifetime>(a: Alive<k>) -> Alive<k> { a }",
    );
    let parsed = parse_all(&sources, 1);
    let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let target = proverb_target::Target::host();
    // Only the client bodies enter the store on this pass.
    let (cold, reuse) =
        proverb_types::check_for_export(types, &resolved, 1, target, Some((&cache, true)));
    assert_eq!(cold.errors(), 0, "{}", cold.render(&resolved));
    assert_eq!(reuse.bodies.recomputed, 2);
    let (checked, reuse) =
        proverb_types::check_with_cache(&resolved, 4, target, &cache, true, Some(types));
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    assert!(reuse.differs.is_empty() && reuse.signatures_differ.is_empty());
    assert_eq!(reuse.bodies.reused, 2);
    let n = checked.bodies.len();
    assert!(checked.logical[n - 2].is_some() && checked.bodies[n - 2].is_none());
    assert!(checked.logical[n - 1].is_none() && checked.bodies[n - 1].is_some());
}

#[test]
fn a_logical_type_parameter_in_a_fungible_impl_preserves_other_trait_queries() {
    let (resolved, checked) = after_prefix(PackageSource::from_example(
        "use std::iter::Iterator;
         use std::marker::Logical;
         use std::perm::Fungible;
         struct Tag<T: Logical> { mark: u8 }
         struct Held { tag: Tag<Nat> }
         impl Fungible for Held {
             fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { loop {} }
         }
         fn check_item<I: Iterator>(source: I) {
             for value in source { let _wrong: bool = value; }
         }",
    ));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let errors = checked.render(&resolved);
    assert_eq!(checked.errors(), 1, "{errors}");
    assert!(
        errors.contains("P0200") && errors.contains("Iterator>::Item"),
        "{errors}"
    );
}

#[test]
fn a_field_of_a_logical_type_parameter_preserves_other_trait_queries() {
    let (resolved, checked) = after_prefix(PackageSource::from_example(
        "use std::perm::{Asset, Charter, Fungible, Share};
         #[derive(Phantom, !Discard)]
         struct Right<R: ?Discard + Charter, key: Asset<R>> {
             stake: R,
             empty: @(stake === R::empty()),
             share: Share<R, key, stake>,
         }
         impl<R: ?Discard + Charter, key: Asset<R>> Fungible for Right<R, key> {
             fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { loop {} }
         }
         fn total() { for i in 0usize..8usize { let _wrong: bool = i; } }",
    ));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let errors = checked.render(&resolved);
    assert_eq!(checked.errors(), 1, "{errors}");
    assert!(
        errors.contains("P0200") && errors.contains("usize"),
        "{errors}"
    );
}

#[test]
fn dependent_indices_in_a_fungible_impl_preserve_other_trait_queries() {
    let (resolved, checked) = after_prefix(PackageSource::from_example(
        "use std::perm::{Asset, Charter, Share};
         use std::iter::Iterator;
         fn use_deed<R: ?Discard + Charter, key: Asset<R>, stake: R>()
             needs(&Share<R, key, stake>) {}
         fn check_item<I: Iterator>(source: I) {
             for value in source { let _wrong: bool = value; }
         }",
    ));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let errors = checked.render(&resolved);
    assert_eq!(checked.errors(), 1, "{errors}");
    assert!(
        errors.contains("P0200") && errors.contains("Iterator>::Item"),
        "{errors}"
    );
}

#[test]
fn extending_one_primitive_shares_other_receivers_and_isolates_siblings() {
    use proverb_types::{IntTy, Kind};
    use std::sync::Arc;

    let (_, first) = after_prefix(PackageSource::from_example("fn main() -> u32 { 0 }"));
    let (resolved, extended) = after_prefix(PackageSource::from_example(
        "trait Read { fn read_local(self) -> u32; }
         impl Read for u32 { fn read_local(self) -> u32 { self } }
         fn main() -> u32 { 42u32.read_local() }",
    ));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    assert_eq!(extended.errors(), 0, "{}", extended.render(&resolved));
    let (_, sibling) = after_prefix(PackageSource::from_example("fn main() -> u32 { 1 }"));
    let u32_key = Kind::Int(IntTy::U32);
    let u64_key = Kind::Int(IntTy::U64);
    let before = &first.sigs.primitive_methods;
    let after = &extended.sigs.primitive_methods;
    assert!(Arc::ptr_eq(&before[&u64_key], &after[&u64_key]));
    assert!(Arc::ptr_eq(
        &before[&u32_key],
        &sibling.sigs.primitive_methods[&u32_key]
    ));
    assert!(!before[&u32_key].contains_key("read_local"));
    assert_eq!(after[&u32_key]["read_local"].len(), 1);
    for (name, candidates) in before[&u32_key].iter() {
        assert_eq!(&after[&u32_key][name], candidates);
    }
}

#[test]
fn sibling_identity_indices_match_clean_numbering_and_reverse_lookups() {
    use proverb_resolve::{FileId, ItemId};
    use proverb_types::identity::Identities;
    let (std, _) = prefix();
    let count = std.resolved().world.items.len();
    assert!(count > 0);
    let mut previous = None;
    for name in ["left", "right"] {
        let (resolved, checked) = after_prefix(PackageSource::from_example(&format!(
            "fn {name}() -> u32 {{ 1u32 }}"
        )));
        let world = &resolved.world;
        let ids = &checked.sigs.identities;
        let clean = Identities::new(world, 1);
        assert_eq!(ids.item_counts(), (count, world.items.len() - count));
        for i in 0..world.files.len() {
            let file = FileId(i as u32);
            let root = clean.file(file);
            assert_eq!(ids.file(file), root);
            assert_eq!(ids.file_of(&root), clean.file_of(&root));
        }
        for (id, item) in world.items.iter() {
            assert_eq!(ids.item_identity(id), clean.item_identity(id));
            let Some(key) = clean.item_identity(id) else {
                continue;
            };
            assert_eq!(ids.of(item.file, item.node), Some(key));
            assert_eq!(ids.locate(&key), clean.locate(&key));
            assert_eq!(ids.item_of(&key), clean.item_of(&key));
            assert_eq!(
                ids.module_mark(item.file, item.node),
                clean.module_mark(item.file, item.node)
            );
        }
        if let Some(old) = previous {
            assert_eq!(ids.locate(&old), None);
        }
        previous = Some(ids.item_identity(ItemId(count as u32)).unwrap());
    }
}

#[test]
fn layout_queries_in_proofs_use_the_logical_language_items() {
    let (resolved, checked) = after_prefix(PackageSource::from_example(
        "use std::mem::{size_of as bytes, align_of};
         logic fn size() -> Nat { bytes<u32>() }
         logic fn alignment() -> Nat { align_of<u32>() }
         fn runtime() -> usize { bytes<u32>() }",
    ));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));

    let (resolved, checked) = after_prefix(PackageSource::from_example(
        "fn size_of<T>() -> usize { 0 } logic fn forged() -> Nat { size_of<u32>() }",
    ));
    assert!(checked.render(&resolved).contains("P0230"));
}

#[test]
fn snapshot_dot_requires_a_logical_snapshot_receiver() {
    let (resolved, checked) = after_prefix(PackageSource::from_example(
        "struct Flag { on: bool }
         impl Flag {
             logic fn same(self: Snap<Self>, other: Snap<Self>) -> Prop { self.on == other.on }
         }
         logic fn compare(a: Snap<Flag>, b: Snap<Flag>) -> Prop { a.same(b) }",
    ));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let (resolved, checked) = after_prefix(PackageSource::from_example(
        "struct Flag { on: bool }
         impl Flag { fn consume(self) -> bool { self.on } }
         logic fn forged(a: Snap<Flag>) -> bool { a.consume() }",
    ));
    assert!(checked.render(&resolved).contains("P0203"));
}

#[test]
fn integer_snapshot_projections_require_matching_signedness() {
    let source = r#"
        logic fn word(x: Snap<u32>) -> Nat { x.as_nat() }
        logic fn offset(x: Snap<isize>) -> Int { x.as_int() }
        fn main() {}
    "#;
    for (text, accepted) in [
        (source.to_owned(), true),
        (source.replace("as_nat", "as_int"), false),
        (source.replace("as_int", "as_nat"), false),
        (source.replace("Snap<u32>", "Snap<bool>"), false),
    ] {
        let resolved = resolve(PackageSource::from_example(&text));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = check(&resolved, 1);
        let diagnostics = checked.render(&resolved);
        if accepted {
            assert_eq!(checked.errors(), 0, "{diagnostics}");
        } else {
            assert!(diagnostics.contains("P0203"), "{diagnostics}");
        }
    }
}

#[test]
fn mutable_access_requires_the_whole_grant() {
    let source = r#"
use foundation::mem::{Loc, FULL, HALF};
use std::heap::{Grant, Slot};
fn edit<a: Loc>(p: Ptr<u32>, g: &mut Grant<u32, a, FULL>)
    needs(@(p.loc() === a), @(matches!(snap!(g).slot(), Slot::Init(_))))
{
    let mut e = g.get_mut(p);
    e = 42u32;
}
fn main() {}
"#;
    for fraction in ["FULL", "HALF"] {
        let text = source.replace("a, FULL>", &format!("a, {fraction}>"));
        let r = resolve(PackageSource::from_example(&text));
        assert_eq!(r.errors(), 0, "{}", r.render());
        for checked in [check(&r, 1), check_with_locals(&r, 1)] {
            let msg = checked.render(&r);
            if fraction == "FULL" {
                assert_eq!(checked.errors(), 0, "{msg}");
            } else {
                assert_eq!(checked.errors(), 1, "{msg}");
                assert!(
                    msg.contains("P0200") && msg.contains("found `Grant<u32, a, HALF>`"),
                    "{msg}"
                );
            }
        }
    }
}

#[test]
fn shorthand_self_must_match_the_impl_index() {
    let source = r#"
use foundation::mem::{Frac, FULL, HALF};
struct Rights<f: Frac> {}
impl Rights<FULL> {
    fn use_whole(self) {}
}
fn attempt(r: Rights<HALF>) { r.use_whole(); }
fn main() {}
"#;
    for fraction in ["FULL", "HALF"] {
        let text = source.replace("Rights<HALF>", &format!("Rights<{fraction}>"));
        let r = resolve(PackageSource::from_example(&text));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let checked = check_with_locals(&r, 1);
        let msg = checked.render(&r);
        if fraction == "FULL" {
            assert_eq!(checked.errors(), 0, "{msg}");
        } else {
            assert_eq!(checked.errors(), 1, "{msg}");
            assert!(
                msg.contains("P0200") && msg.contains("Rights<FULL>"),
                "{msg}"
            );
        }
    }
}

#[test]
fn a_half_cannot_be_retagged_or_used_for_an_indexed_write() {
    for code in [
        r#"fn retag<a: Loc>(p: Ptr<u32>, g: Grant<u32, a, HALF>, old: Snap<u32>)
             -> (q: Ptr<f32>, new: Snap<f32>, out: Grant<f32, a, FULL>)
           { convert_at<u32, u32, f32>(a, g, p, old) }"#,
        r#"fn write<a: Loc>(p: Ptr<u32>, g: &mut Grants<u32, a, 1, HALF>)
           { g.get_mut(p, 0) = 42u32; }"#,
    ] {
        let source = format!(
            "use foundation::mem::{{Loc, FULL, HALF}}; use std::heap::{{convert_at, Grant, Grants}}; {code} fn main() {{}}"
        );
        for fraction in ["FULL", "HALF"] {
            let text = source.replace(", HALF>", &format!(", {fraction}>"));
            let r = resolve(PackageSource::from_example(&text));
            assert_eq!(r.errors(), 0, "{}", r.render());
            let checked = check_with_locals(&r, 1);
            let msg = checked.render(&r);
            if fraction == "FULL" {
                assert_eq!(checked.errors(), 0, "{msg}");
            } else {
                assert_eq!(checked.errors(), 1, "{msg}");
                assert!(msg.contains("P0200") && msg.contains("HALF>"), "{msg}");
            }
        }
    }
}

#[test]
fn abstract_models_do_not_supply_snapshots() {
    let source = r#"
use std::logical::{Model, ModelOf};
struct Wrapper<T> { t: T }
impl<T> Model for Wrapper<T> {
    type M = Snap<T>;
    logic fn model(s: Snap<Self>) -> Snap<T> { s.t }
}
trait Produce {
    type Item;
    logic fn first(x: ModelOf<Self::Item>, y: ModelOf<Self>) -> ModelOf<Self::Item>;
}
struct Token<T> { value: T }
impl<T> Produce for Token<T> {
    type Item = Wrapper<T>;
    logic fn first(x: ModelOf<Wrapper<T>>, y: ModelOf<Self>) -> ModelOf<Wrapper<T>> { x }
}
"#;
    for (body, errors) in [("x", 0), ("y.value", 1)] {
        let program = source.replace("{ x }", &format!("{{ {body} }}"));
        let (resolved, checked) = after_prefix(PackageSource::from_example(&program));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let diagnostics = checked.render(&resolved);
        assert_eq!(checked.errors(), errors, "{body}: {diagnostics}");
        if errors != 0 {
            assert!(diagnostics.contains("P0200"), "{diagnostics}");
            assert!(diagnostics.contains("Snap<T>"), "{diagnostics}");
        }
    }

    let source = r#"
use std::logical::ModelOf;
logic fn logical_snapshot<T: Logical + Copy>(v: T) -> Snap<T> { v }
logic fn full<T>(v: Snap<T>) -> Snap<T> { v }
logic fn wrong<T>(v: ModelOf<T>) -> Snap<T> { snap!(v) }
"#;
    let (resolved, checked) = after_prefix(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let diagnostics = checked.render(&resolved);
    assert_eq!(checked.errors(), 1, "{diagnostics}");
    assert!(diagnostics.contains("P0200"), "{diagnostics}");
    assert!(diagnostics.contains("fn wrong"), "{diagnostics}");
}

#[test]
fn a_projected_slice_uses_its_own_model_in_an_associated_call() {
    for (input, errors) in [("ModelOf<[T]>", 0), ("ModelOf<u32>", 1)] {
        let source = r#"
use std::logical::ModelOf;
trait Part<T: ?Discard> {
    type Out: ?Discard;
    logic fn shows(v: ModelOf<Self::Out>) -> Prop;
}
struct Span {}
impl<T: ?Discard> Part<[T]> for Span {
    type Out = [T];
    logic fn shows(v: ModelOf<[T]>) -> Prop { v === v }
}
logic fn observe<T: ?Discard>(v: INPUT) -> Prop {
    <Span as Part<[T]>>::shows(v)
}
"#
        .replace("INPUT", input);
        let (resolved, checked) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let diagnostics = checked.render(&resolved);
        assert_eq!(checked.errors(), errors, "{input}: {diagnostics}");
        if errors != 0 {
            assert!(diagnostics.contains("P0200"), "{diagnostics}");
        }
    }
}

/// `mod.spec.items`: a trusted declaration in a spec of `std` is complete
/// without a body, so the implementation does not write it.
#[test]
fn a_trusted_declaration_in_a_spec_of_std_is_written_once() {
    let mut packages = with_std(PackageSource::from_example("fn main() {}"));
    let files = packages
        .iter_mut()
        .filter(|p| p.standard && p.name == "std")
        .flat_map(|p| &mut p.files);
    let mut declaration = String::new();
    for (path, text) in files {
        if path.ends_with("lifetime/api.prvb") {
            let text: &str = text;
            let start = text.find("trusted \"End consumes the capability").unwrap();
            let end = start + text[start..].find(';').unwrap();
            declaration = text[start..=end].to_string();
        } else if path.ends_with("lifetime/body.prvb") {
            assert!(!declaration.is_empty() && !text.contains("trusted "));
            *text = format!("{}{declaration}", **text).into();
        }
    }
    let rendered = resolve(packages).render();
    assert!(
        rendered.contains("`end` is complete in the spec"),
        "{rendered}"
    );
}

/// `mod.std.trusted.checked`: privacy keeps other modules from building a
/// reference, and this keeps the rest of `std::lifetime` from it.
#[test]
fn only_the_three_projections_build_or_change_a_reference() {
    let built = "this function cannot build a `Ref`";
    let marked = "pub trusted \"Project: a part of a shared place is valid while the whole is\"";
    let relabel = "fn relabel<k: Lifetime, j: Lifetime, T: ?Discard>(";
    // what is added to the module, what replaces the mark of
    // `project_ref`, and the error, if any
    let cases = [
        (String::new(), marked, None),
        (
            format!("{relabel}r: Ref<j, T>) -> Ptr<T> {{ r.pointer }}"),
            marked,
            None,
        ),
        (
            format!(
                "{relabel}r: Ref<j, T>) -> Ref<k, T> {{ \
                 Ref {{ pointer: r.pointer, captured: r.captured }} }}"
            ),
            marked,
            Some(built),
        ),
        // a fourth function marked `trusted`
        (
            "trusted \"any reason\" fn forge<k: Lifetime, T>(x: &T) -> Ref<k, T> { \
             using x.lend() as r { \
             return Ref { pointer: r.pointer, captured: r.captured } } }"
                .to_string(),
            marked,
            Some(built),
        ),
        // one of the three without the mark
        (String::new(), "pub", Some(built)),
        (
            format!(
                "{relabel}mut a: RefMut<k, T>, b: RefMut<j, T>) -> RefMut<k, T> {{ \
                 a.pointer = b.pointer; a }}"
            ),
            marked,
            Some("a field of a `RefMut` cannot be assigned"),
        ),
        (
            format!(
                "{relabel}mut a: RefMut<k, T>, b: RefMut<j, T>) -> RefMut<k, T> {{ \
                 {{ let p = &mut a.pointer; p = b.pointer; }} a }}"
            ),
            marked,
            Some("a field of a `RefMut` cannot be borrowed by `&mut`"),
        ),
        (
            format!(
                "{relabel}mut a: RefMut<k, T>, b: RefMut<j, T>) -> RefMut<k, T> {{ \
                 match &mut a {{ RefMut {{ pointer, .. }} => {{ pointer = b.pointer; }} }} a }}"
            ),
            marked,
            Some("a field of a `RefMut` cannot be borrowed by `&mut`"),
        ),
    ];
    for (added, mark, error) in cases {
        let mut packages = with_std(PackageSource::from_example("fn main() {}"));
        let std = packages
            .iter_mut()
            .find(|p| p.standard && p.name == "std")
            .unwrap();
        let (_, text) = std
            .files
            .iter_mut()
            .find(|(path, _)| path.ends_with("lifetime/api.prvb"))
            .unwrap();
        assert_eq!(text.matches(marked).count(), 1);
        *text = (text.replace(marked, mark) + &added).into();
        let resolved = resolve(packages);
        assert_eq!(resolved.errors(), 0, "{added}: {}", resolved.render());
        let checked = check(&resolved, 1);
        let rendered = checked.render(&resolved);
        assert_eq!(
            checked.errors(),
            usize::from(error.is_some()),
            "{added}: {rendered}"
        );
        if let Some(error) = error {
            assert!(rendered.contains("error[P0115]"), "{rendered}");
            assert!(rendered.contains(error), "{added}: {rendered}");
        }
    }
}

#[test]
fn a_static_is_never_written() {
    let cases = [
        ("fn f() { TABLE[0] = 1; }", "cannot be assigned"),
        ("fn f() { TABLE[0] += 1; }", "cannot be assigned"),
        ("fn f() { let x = &mut TABLE; }", "cannot be borrowed"),
        (
            "fn g(x: &mut [u32; 2]) {} fn f() { g(&mut TABLE); }",
            "cannot be borrowed",
        ),
        (
            "fn f(x: &mut u32) -> &mut u32 { &mut TABLE[0] }",
            "cannot be borrowed",
        ),
        (
            "fn f(x: &mut u32) -> &mut u32 { TABLE[0] }",
            "cannot be borrowed",
        ),
    ];
    for (body, error) in cases {
        let source = format!("static TABLE: [u32; 2] = [1, 2];\n{body}");
        let (resolved, checked) = after_prefix(PackageSource::from_example(&source));
        let rendered = checked.render(&resolved);
        assert_eq!(checked.errors(), 1, "{body}: {rendered}");
        assert!(rendered.contains("error[P0228]"), "{body}: {rendered}");
        assert!(rendered.contains(error), "{body}: {rendered}");
    }
    let (resolved, checked) = after_prefix(PackageSource::from_example(
        "static TABLE: [u32; 2] = [1, 2]; fn f(x: &u32) -> &u32 { TABLE[0] }",
    ));
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
}

#[test]
fn a_write_to_an_immutable_element_is_reported_once() {
    for (source, error) in [
        (
            "fn f() { let a = [1u32, 2]; a[0] = 3; }",
            "`a[0]` cannot be assigned",
        ),
        (
            "fn f() { let a = [[1u32]]; a[0][0] += 3; }",
            "`a[0][0]` cannot be assigned",
        ),
        (
            "fn f(a: &[u32; 2]) -> &mut u32 { a[0] }",
            "`a[0]` cannot be borrowed by `&mut`",
        ),
        (
            "fn f(a: &[u32; 2]) -> &mut u32 { &mut a[0] }",
            "`a[0]` cannot be borrowed by `&mut`",
        ),
    ] {
        let (resolved, checked) = after_prefix(PackageSource::from_example(source));
        let rendered = checked.render(&resolved);
        assert_eq!(checked.errors(), 1, "{source}: {rendered}");
        assert!(rendered.contains("error[P0210]"), "{source}: {rendered}");
        assert!(rendered.contains(error), "{source}: {rendered}");
    }
}

#[test]
fn declared_tags_are_distinct_and_fit_before_conversion_to_bits() {
    for source in [
        "#[repr(u8)] enum Kind { A = 1, B = 0, C }",
        "#[repr(u8)] enum Kind { A = 255, B }",
        "#[repr(i8)] enum Kind { A = -129 }",
        "#[repr(u8)] enum Kind { A = -1 }",
        "#[repr(u64)] enum Kind { A = 18446744073709551616 }",
        "enum Kind { A = 1 }",
        "union Kind { A(u32) = 1 }",
    ] {
        let (resolved, checked) = after_prefix(PackageSource::from_example(source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let shown = checked.render(&resolved);
        assert!(shown.contains("P0342"), "{source}\n{shown}");
    }
}

#[test]
fn representation_counts_instantiated_fields_and_open_parameters() {
    let declarations = "
        struct Un<T> { x: T }
        struct Bytes<const N: usize> { buffer: [u8; N] }
    ";
    for (case, expected) in [
        ("#[repr(transparent)] struct S { a: u32, b: Un<()> }", None),
        (
            "#[repr(transparent)] struct S { x: Un<Un<()>>, y: Un<u32> }",
            None,
        ),
        (
            "#[repr(transparent)] struct S { a: Bytes<0>, b: Bytes<1> }",
            None,
        ),
        ("#[repr(u8)] enum E { A, B(Un<()>) }", None),
        ("#[repr(u8)] enum E { A, B(Un<u32>) }", Some("P0296")),
        (
            "#[repr(transparent)] struct S { x: Un<()>, y: Un<u32>, z: u8 }",
            Some("P0296"),
        ),
        (
            "#[repr(transparent)] struct S<T> { a: u32, b: [T; 0] }",
            Some("P0296"),
        ),
        (
            "#[repr(transparent)] struct S<const N: usize> { a: u32, b: [(); N] }",
            Some("P0296"),
        ),
        (
            "#[repr(C)] struct R { a: u32, b: Un<()> } fn offset() -> usize { offset_of!(R, b) }",
            Some("P0329"),
        ),
    ] {
        let source = format!("{declarations}\n{case}");
        let (resolved, checked) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let shown = checked.render(&resolved);
        assert_eq!(
            checked.errors(),
            usize::from(expected.is_some()),
            "{case}\n{shown}"
        );
        if let Some(code) = expected {
            assert!(shown.contains(code), "{case}\n{shown}");
        }
    }
}

#[test]
fn alignment_follows_only_parts_stored_by_value() {
    for (query, cycle) in [
        ("align_of<(S, u8)>()", true),
        ("size_of<[S; 2]>()", true),
        ("align_of<Outer>()", true),
        ("size_of<Pair<S>>()", true),
        ("size_of<Alias>()", true),
        ("size_of<Ptr<S>>()", false),
        ("align_of<Indirect<S>>()", false),
        ("size_of<Pair<u32>>()", false),
    ] {
        let source = format!(
            "use std::mem::{{size_of, align_of, Ptr}};
            struct Pair<T> {{ left: T, right: T }}
            struct Outer {{ inner: Pair<S> }}
            struct Indirect<T> {{ ptr: Ptr<T> }}
            type Alias = [S; 2];
            #[repr(align({query}))]
            struct S {{ n: u8 }}"
        );
        let (r, c) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(r.errors(), 0, "{query}: {}", r.render());
        assert_eq!(c.errors(), usize::from(cycle), "{query}: {}", c.render(&r));
        if cycle {
            let out = c.render(&r);
            assert!(
                out.contains("P0296") && out.contains("depends on its own layout"),
                "{query}: {out}"
            );
        }
    }
}

#[test]
fn unsized_wrappers_are_places() {
    let declarations = "
        #[repr(transparent)] struct Path { text: str }
        #[repr(transparent)] struct Buffer<T> { data: [T] }
    ";
    for (source, accepted) in [
        ("fn text(p: &Path) -> &str { &p.text }", true),
        (
            "fn bytes(b: &mut Buffer<u8>) -> &mut [u8] { &mut b.data }",
            true,
        ),
        ("fn take(p: Path) {}", false),
        ("fn give(p: &Buffer<u8>) -> Buffer<u8> { p }", false),
        ("fn local(p: &Path) { let x = p; }", false),
        // Plain records keep the existing slice descriptor. Only the
        // transparent tail may be unsized in a fixed layout.
        ("struct Entry { bytes: [u8] }", true),
        ("#[repr(C)] struct Entry { bytes: [u8] }", false),
        ("struct Entry { path: Path }", false),
        (
            "#[repr(transparent)] struct Bad { text: str, marker: () }",
            false,
        ),
    ] {
        let source = format!("{declarations}\n{source}");
        let (resolved, checked) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let shown = checked.render(&resolved);
        assert_eq!(
            checked.errors(),
            usize::from(!accepted),
            "{source}\n{shown}"
        );
        if !accepted {
            assert!(shown.contains("P0263"), "{source}\n{shown}");
        }
    }
}

#[test]
fn byte_classes_are_derived_from_the_declaration_not_just_storage() {
    let imports = "use foundation::mem::{FromBytes, TryFromBytes, IntoBytes};";
    let mut wrong = vec![];
    for (case, reason) in [
        (
            "#[derive(FromBytes)] struct Free { a: u8 }",
            "has no fixed layout",
        ),
        (
            "#[repr(C)] #[derive(FromBytes)] struct Bad { a: bool }",
            "`bool`",
        ),
        (
            "#[repr(C)] #[derive(FromBytes)] struct Bad<T> { a: T }",
            "`T` is not known",
        ),
        (
            "#[repr(C)] #[derive(IntoBytes)] struct Bad<T: IntoBytes> { a: T, b: u16 }",
            "between `a` and `b`",
        ),
        (
            "#[repr(C)] #[derive(IntoBytes)] struct Gap { a: u8, b: u32 }",
            "3 bytes after `a`",
        ),
        (
            "#[repr(C)] #[derive(IntoBytes)] struct Gap { x: u32, a: u8 }",
            "3 bytes after `a`",
        ),
        (
            "#[repr(C)] #[derive(IntoBytes)] struct Fine { a: u8, b: [u32; 0] }",
            "",
        ),
        (
            "#[repr(C, align(N))] #[derive(IntoBytes)] struct Gap<const N: usize> { a: u32 }",
            "may be bytes after `a`",
        ),
        ("#[repr(u8)] #[derive(FromBytes)] enum E { A, B }", "tag"),
        (
            "#[repr(C, u8)] #[derive(IntoBytes)] enum E { A, B(u8) }",
            "`B` has a payload",
        ),
        (
            "#[repr(C)] #[derive(TryFromBytes)] struct P { a: u8, h: @(a < 10) }",
            "has no `#[check",
        ),
        (
            "#[repr(C)] #[derive(FromBytes)] struct P { a: u8, h: @(a < 10) }",
            "`h` is a proof",
        ),
        (
            "struct P { a: u8, #[check(a < 10)] h: @(a < 10) }",
            "does not derive",
        ),
        (
            "struct Key { seal: () } #[repr(C)] #[derive(FromBytes)] struct Locked { n: u32, k: Key }",
            "`Key`",
        ),
        (
            "struct Key { seal: () } #[repr(C)] #[derive(TryFromBytes)] struct Locked { k: [Key;0] }",
            "`[Key; 0]`",
        ),
        (
            "#[repr(C)] #[derive(FromBytes)] struct Fine { n: u8, m: u32 }",
            "",
        ),
        (
            "#[repr(C)] #[derive(TryFromBytes,IntoBytes)] struct Fine { n: bool, m: u8 }",
            "",
        ),
        (
            "#[repr(C)] #[derive(IntoBytes)] struct Fine<T: IntoBytes> { a: T, b: T }",
            "",
        ),
        (
            "#[repr(C)] #[derive(FromBytes, TryFromBytes)] struct Fine { n: u32 }",
            "",
        ),
        (
            "#[repr(u8)] #[derive(IntoBytes,TryFromBytes)] enum E { A, B = 9 }",
            "",
        ),
        (
            "#[repr(transparent)] #[derive(IntoBytes)] struct W<T: IntoBytes> { item: T } #[repr(C)] #[derive(IntoBytes)] struct S { a: W<u16>, b: W<u16> }",
            "",
        ),
        (
            "#[repr(C)] #[derive(FromBytes)] struct N { a: u32 } fn need<T: TryFromBytes>() {} fn f() { need<N>() }",
            "",
        ),
        (
            "#[repr(C)] #[derive(TryFromBytes)] struct P { n: u8, #[check(n < 10)] h: @(n < 10) }",
            "",
        ),
        (
            "#[repr(C)] #[derive(IntoBytes,FromBytes)] struct Arr<const N: usize> { a: [u8; N] }",
            "",
        ),
    ] {
        let source = format!("{imports}\n{case}");
        let (r, c) = after_prefix(PackageSource::from_example(&source));
        let text = format!("{}{}", r.render(), c.render(&r));
        if r.errors() != 0
            || (if reason.is_empty() {
                c.errors() != 0
            } else {
                !text.contains("P0341") || !text.contains(reason)
            })
        {
            wrong.push(format!("{case}: {reason}\n{text}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn byte_class_identity_follows_the_resolved_trait() {
    for (src, code) in [
        (
            "use foundation::mem::FromBytes as All; struct Key {} impl All for Key {}",
            Some("P0223"),
        ),
        (
            "use foundation::mem::FromBytes as All; #[repr(C)] #[derive(All)] struct Key { x: bool }",
            Some("P0341"),
        ),
        (
            "trait FromBytes {} struct Key {} impl FromBytes for Key {}",
            None,
        ),
    ] {
        let (r, c) = after_prefix(PackageSource::from_example(src));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let text = c.render(&r);
        if let Some(code) = code {
            assert!(text.contains(code), "{src}\n{text}");
        } else {
            assert_eq!(c.errors(), 0, "{text}");
        }
    }
}

#[test]
fn some_results_lower_after_the_caller_is_checked() {
    use proverb_types::typed_out::emit_all;
    let (std, types) = prefix();
    let sources = PackageSource::from_example(
        "pub fn caller() -> Some<|R: Copy| -> R> { choose(1u32) }
         pub fn choose<A: Copy>(a: A) -> Some<|S: Copy| -> S> { a }
         pub fn use_it() { let _a = caller(); }",
    );
    let parsed = parse_all(&sources, 1);
    let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let target = proverb_target::Target::host();
    let batch = proverb_types::check_beside_prefix(types, &resolved, 1, true, target);
    assert_eq!(batch.errors(), 0, "{}", batch.render(&resolved));
    let expected = emit_all(&resolved, &batch);
    assert_eq!(expected.len(), 3);
    let caller = expected
        .iter()
        .map(|(_, tree)| tree.as_ref().unwrap())
        .find(|tree| tree.path_of(tree.path).ends_with("::caller"))
        .expect("the caller must be emitted");
    let proverb_typed::DeclKind::Fn(f) = &caller.kind else {
        panic!("expected a function")
    };
    assert!(matches!(caller.ty(f.ret), proverb_typed::Ty::Int(_)));
    for workers in [1, 4] {
        let (checked, _) = proverb_types::check_for_export(types, &resolved, workers, target, None);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        assert_eq!(emit_all(&resolved, &checked), expected);
    }
}

#[test]
fn some_identity_tracks_the_function_and_its_arguments() {
    let (resolved, checked) = after_prefix(PackageSource::from_example(
        "fn a() -> Some<|S: Copy| -> S> { b() }
         fn b() -> Some<|S: Copy| -> S> { a() }
         fn c<T: Copy>(x: T) -> Some<|S: Copy| -> S> { x }
         fn d() -> Some<|S: Copy| -> S> { 1u32 }
         fn e() -> Some<|S: Copy| -> S> { 1u32 }
         fn different() { let mut x = d(); x = e(); }
         fn instantiations() { let mut x = c(0u32); x = c(1u64); }
         fn same() { let mut x = c(0u32); x = c(1u32); }",
    ));
    let rendered = checked.render(&resolved);
    assert_eq!(checked.errors(), 4, "{rendered}");
    for message in [
        "a -> b -> a",
        "b -> a -> b",
        "expected `S of d`, found `S of e`",
        "expected `S of c<u32>`, found `S of c<u64>`",
    ] {
        assert!(rendered.contains(message), "{rendered}");
    }
}

#[test]
fn some_caller_tracks_an_edit_to_the_hidden_type() {
    use proverb_types::typed_out::emit_all;
    let (std, types) = prefix();
    let mut cache = Memory(Default::default(), Some(Default::default()));
    let target = proverb_target::Target::host();
    for (step, word) in ["u32", "u32", "u64", "u64", "u32"].into_iter().enumerate() {
        let sources = PackageSource::from_example(&format!(
            "fn caller() -> Some<|T: Copy| -> T> {{ hidden() }}
             fn hidden() -> Some<|S: Copy| -> S> {{ 1{word} }}
             pub fn use_it() {{ let _a = caller(); }}"
        ));
        let parsed = parse_all(&sources, 1);
        let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let batch = proverb_types::check_beside_prefix(types, &resolved, 1, true, target);
        assert_eq!(batch.errors(), 0, "{}", batch.render(&resolved));
        let (checked, reuse) =
            proverb_types::check_for_export(types, &resolved, 4, target, Some((&cache, false)));
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        assert_eq!(
            emit_all(&resolved, &checked),
            emit_all(&resolved, &batch),
            "{word}"
        );
        // The bodies determine the concrete representation, but the
        // signatures are identical throughout these same-width edits.
        assert_eq!(
            reuse.resident.as_ref().unwrap().signature_hits,
            usize::from(step != 0),
            "step {step}, hidden type {word}"
        );
        cache.1 = reuse.resident;
    }
}

/// Each borrowed match opens fresh types, even for the same place
/// (`gen.any.destructure.fresh`). Reusing one opening is fine.
#[test]
fn borrowing_the_same_trait_value_twice_gives_independent_types() {
    let source = r#"
use std::mem::Ptr;
pub trait Show { fn show(&self) -> u32; }
pub struct Holder<T> { t: Ptr<T> }
pub type AnyShow = Any<|S: Show| -> Holder<S>>;

pub fn same<T: Show>(_a: &Holder<T>, _b: &Holder<T>) -> u32 { 42 }

pub fn twice(v: &AnyShow) -> u32 {
    match &v {
        Any::<S>(h) => match &v {
            Any::<T>(g) => same(&h, &g)
        }
    }
}
"#;
    for (program, errors) in [
        (source.replace("same(&h, &g)", "same(&h, &h)"), 0),
        (source.to_owned(), 1),
    ] {
        let (resolved, checked) = after_prefix(PackageSource::from_example(&program));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let output = checked.render(&resolved);
        assert_eq!(checked.errors(), errors, "{output}");
        if errors == 1 {
            assert!(
                output.contains("error[P0200]: expected `Holder<S>`, found `Holder<T>`"),
                "{output}"
            );
        }
    }
}

#[test]
fn replay_relocates_trait_value_witnesses_and_evidence() {
    use proverb_types::{CallImpl, Kind, View};
    let (std, types) = prefix();
    let cache = Memory::default();
    let mut previous = None;
    for extra in ["", "trait Other {} struct Extra {} impl Other for Extra {}"] {
        let source = format!(
            "use std::mem::Ptr;
             {extra}
             pub trait Show {{}}
             pub struct Point {{}}
             impl Show for Point {{}}
             pub struct Holder<T> {{ t: Ptr<T> }}
             pub type AnyShow = Any<|S: Show| -> Holder<S>>;
             pub fn hide(x: Holder<Point>) -> AnyShow {{ Any(x) }}"
        );
        let sources = PackageSource::from_example(&source);
        let parsed = parse_all(&sources, 1);
        let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let (checked, reuse) = proverb_types::check_with_cache(
            &resolved,
            1,
            proverb_target::Target::host(),
            &cache,
            true,
            Some(types),
        );
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        assert!(reuse.differs.is_empty() && reuse.signatures_differ.is_empty());
        let (sig, body) = checked
            .sigs
            .fns
            .iter()
            .zip(&checked.bodies)
            .find(|(sig, _)| sig.name == "hide")
            .unwrap();
        let body = body.as_ref().unwrap();
        let [built] = body.constructions.as_slice() else {
            panic!("expected one construction: {:?}", body.constructions);
        };
        let file = resolved.world.file(sig.file);
        assert_eq!(file.parsed.tree.node(built.node).text(&file.text), "Any(x)");
        let view = View {
            global: &checked.sigs.interner,
            local: &body.local,
        };
        let [witness] = built.witnesses[..] else {
            panic!()
        };
        let Kind::Adt(point, _) = view.kind(witness) else {
            panic!()
        };
        assert_eq!(resolved.world.item(point).name, "Point");
        let [CallImpl::Impl { id, .. }] = built.impls[..] else {
            panic!()
        };
        assert!(body.implementations.contains(&id));
        let implementation = &checked.sigs.impls[id.0 as usize];
        assert_eq!(implementation.interface.as_ref().unwrap().1, "Show");
        assert!(matches!(view.kind(implementation.self_ty), Kind::Adt(p, _) if p == point));
        use proverb_typed as t;
        use proverb_types::typed_out;
        let tree = typed_out::emit_all(&resolved, &checked)
            .into_iter()
            .filter(|(f, _)| *f == sig.file.0)
            .map(|(_, tree)| tree.unwrap())
            .find(|d| d.path_of(d.path).ends_with("::hide"))
            .expect("a tree for hide");
        let t::DeclKind::Fn(f) = &tree.kind else {
            panic!()
        };
        let tail = f.body.as_ref().unwrap().tail.as_ref().unwrap();
        let t::ExprKind::AnyMk {
            witnesses, impls, ..
        } = &tail.kind
        else {
            panic!("expected a trait value construction")
        };
        let [w] = witnesses[..] else { panic!() };
        let t::Ty::Adt { path, .. } = tree.ty(w) else {
            panic!()
        };
        assert!(tree.path_of(*path).ends_with("::Point"));
        let [t::ImplRef::Impl { path, .. }] = impls[..] else {
            panic!()
        };
        assert_eq!(
            tree.path_of(path),
            typed_out::impl_path(&resolved, &checked.sigs, id)
        );
        if let Some((node, old_point, old_id)) = previous {
            assert!(reuse.bodies.reused >= 1);
            assert_ne!(node, built.node);
            assert_ne!(old_point, point);
            assert_ne!(old_id, id);
        }
        previous = Some((built.node, point, id));
    }
}

#[test]
fn failed_trait_value_construction_keeps_only_the_valid_calls_evidence() {
    let source = r#"
use std::mem::Ptr;
pub trait Show {}
pub struct Point {}
impl Show for Point {}
pub struct Quiet {}
pub struct Holder<T> { t: Ptr<T> }
pub type AnyShow = Any<|S: Show| -> Holder<S>>;
pub fn hide(x: Holder<Point>, y: Holder<Quiet>) -> (AnyShow, AnyShow) {
    (AnyShow(x), AnyShow(y))
}
"#;
    let (std, types) = prefix();
    let sources = PackageSource::from_example(source);
    let parsed = parse_all(&sources, 1);
    let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_beside_prefix(
        types,
        &resolved,
        1,
        true,
        proverb_target::Target::host(),
    );
    let output = checked.render(&resolved);
    assert_eq!(checked.errors(), 1, "{output}");
    assert!(
        output.contains("error[P0225]: `Quiet` does not implement `Show`"),
        "{output}"
    );
    let (sig, body) = checked
        .sigs
        .fns
        .iter()
        .zip(&checked.bodies)
        .find(|(sig, _)| sig.name == "hide")
        .unwrap();
    let body = body.as_ref().unwrap();
    let [built] = body.constructions.as_slice() else {
        panic!(
            "expected only the valid construction: {:?}",
            body.constructions
        );
    };
    let file = resolved.world.file(sig.file);
    assert_eq!(
        file.parsed.tree.node(built.node).text(&file.text),
        "AnyShow(x)"
    );
    assert_eq!(built.impls.len(), 1);
}

#[test]
fn rehidden_witnesses_retain_open_keys_and_array_lengths() {
    let (resolved, checked) = after_prefix(PackageSource::from_example(
        r#"
use std::lifetime::{Lifetime, Ref};
use std::mem::Ptr;
trait Show { fn show(&self) -> u32; }
struct Holder<T> { t: Ptr<T> }
type Shown = Any<|S: Show| -> Holder<S>>;
type Tagged<k: Lifetime> = Any<|S: Show| -> (Holder<S>, Ref<k, u32>)>;
fn keep<k: Lifetime>(x: Tagged<k>) -> Tagged<k> {
    let Any::<S>(p) = x;
    Any(p)
}
fn lose<k: Lifetime>(x: Tagged<k>) -> Shown {
    let Any::<S>(p) = x;
    Any(p.0)
}
impl<const N: usize> Show for [u8; N] {
    fn show(&self) -> u32 { 0 }
}
fn concrete(x: Holder<[u8; 3]>) -> Shown { Any(x) }
fn variable<const N: usize>(x: Holder<[u8; N]>) -> Shown { Any(x) }
fn lose_direct<k: Lifetime>(x: Any<|S: Show| -> (Holder<S>, Ref<k, u32>)>) -> Shown {
    let Any::<S>(p) = x;
    Any(p.0)
}
"#,
    ));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let rendered = checked.render(&resolved);
    assert_eq!(checked.errors(), 3, "{rendered}");
    assert_eq!(rendered.matches("may hold `k`").count(), 2, "{rendered}");
    assert!(rendered.contains("is not `Closed`"), "{rendered}");
}

#[test]
fn some_inside_any_keeps_the_callers_open_parameters() {
    let (resolved, checked) = after_prefix(PackageSource::from_example(
        r#"
use std::marker::Phantom;
trait Format { fn decode(bits: u32) -> u32; }
#[derive(Phantom)]
struct Marker<F> {}
type Message = Any<|F: Format| -> Marker<F>>;
fn tag<T: Format>(x: Marker<T>) -> Some<|S: Format| -> Marker<S>> { x }
fn direct<T: Format>(x: Marker<T>) -> Message { Any(tag(x)) }
fn indirect<T: Format>(x: Marker<T>) -> Message {
    let m: Some<|S: Format| -> Marker<S>> = tag(x);
    Any(m)
}
fn closed<T: Format + Closed>(x: Marker<T>) -> Message { Any(tag(x)) }
"#,
    ));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let rendered = checked.render(&resolved);
    assert_eq!(checked.errors(), 2, "{rendered}");
    assert_eq!(rendered.matches("is not `Closed`").count(), 2, "{rendered}");
}

#[test]
fn const_fn_checks_the_callers_own_body_using_signatures() {
    for (source, count) in [
        (
            "fn g() -> u32 { 1 } const fn f() -> u32 { if false { g() } else { 1 } } const fn h() -> u32 { f() }",
            1,
        ),
        (
            "const fn f() -> u32 { g() } const fn g() -> u32 { f() } fn h() -> u32 { f() }",
            0,
        ),
        ("trait Start { const fn start() -> u32; }", 1),
        (
            "trait Start { fn start() -> u32; } struct S {} impl Start for S { const fn start() -> u32 { 0 } }",
            1,
        ),
        ("const fn f(p: fn() -> u32) -> u32 { p() }", 1),
        ("fn g() -> u32 { 0 } const fn f() -> fn() -> u32 { g }", 0),
        ("const fn read(xs: &[u32]) -> usize { xs.len() }", 0),
        (
            "const fn add(x: u32) -> u32 { if x < 5 { x + 1 } else { x } }",
            0,
        ),
        ("const fn one() -> u32;", 1),
    ] {
        let resolved = resolve(PackageSource::from_example(source));
        assert_eq!(resolved.errors(), 0, "{source}\n{}", resolved.render());
        let checked = check(&resolved, 1);
        let text = checked.render(&resolved);
        assert_eq!(checked.errors(), count, "{source}\n{text}");
        assert_eq!(
            text.matches("error[P0299]").count(),
            count,
            "{source}\n{text}"
        );
    }
}

#[test]
fn const_fn_in_a_spec_is_repeated_in_the_implementation() {
    for (spec, body) in [("const ", "const "), ("", "const "), ("const ", "")] {
        let source = format!(
            "spec mod m {{ pub {spec}fn one() -> u32; }} impl mod m {{ {body}fn one() -> u32 {{ 1 }} }}"
        );
        let (std, types) = prefix();
        let client = proverb_resolve::organization::read_embedded_script(
            "client",
            &source,
            &Default::default(),
        )
        .unwrap();
        let resolved = proverb_resolve::resolve_organized_beside(
            std,
            vec![client.source],
            client.parsed,
            client.modules.into_iter().map(Some).collect(),
            vec![Default::default()],
            1,
        );
        if spec == body {
            assert_eq!(resolved.errors(), 0, "{}", resolved.render());
            let checked = proverb_types::check_beside_prefix(
                types,
                &resolved,
                1,
                true,
                proverb_target::Target::host(),
            );
            assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        } else {
            assert_eq!(resolved.errors(), 1, "{}", resolved.render());
            assert!(
                resolved.render().contains("marks it `const`"),
                "{}",
                resolved.render()
            );
        }
    }
}

#[test]
fn const_fn_supplied_operations_and_implicit_calls() {
    for (source, accepted) in [
        ("const fn root() -> u32 needs(&Globals) { 1 }", true),
        (
            "use std::ops::abort; const fn half(n: u32) -> u32 needs(&Abort) { if n % 2 == 1 { abort() } n / 2 }",
            true,
        ),
        (
            "const fn fill() -> [u32; 4] { let mut t = [0u32; 4]; let mut i = 0usize; while i < 4 { t[i] = 1; i += 1; } t }",
            true,
        ),
        (
            "use std::mem::size_of; const fn bytes() -> usize { size_of<u32>() }",
            true,
        ),
        ("const fn bad(b: bool) needs(&Abort) { assert!(b); }", false),
        (
            "trait Sized2 { fn size(&self) -> u32; } struct Box2 { n: u32 } impl Sized2 for Box2 { fn size(&self) -> u32 { self.n } } const fn size_of_box(b: &Box2) -> u32 { b.size() }",
            false,
        ),
        ("const fn count() { for _i in 0..10u32 {} }", false),
        (
            "fn size_of() -> usize { 0 } const fn bytes() -> usize { size_of() }",
            false,
        ),
    ] {
        let (resolved, checked) = after_prefix(PackageSource::from_example(source));
        assert_eq!(resolved.errors(), 0, "{source}\n{}", resolved.render());
        let errors = checked.render(&resolved);
        assert_eq!(
            checked.errors(),
            usize::from(!accepted),
            "{source}\n{errors}"
        );
        assert_eq!(
            errors.contains("error[P0299]"),
            !accepted,
            "{source}\n{errors}"
        );
    }
}

#[test]
fn a_pointer_model_receiver_is_already_a_logical_value() {
    use proverb_typed::{DeclKind, ExprKind};
    let (std, types) = prefix();
    let sources = PackageSource::from_example(
        "use std::logical::ModelOf;
         use std::mem::Ptr;
         impl Ptr<u8> {
             logic fn read(self: Snap<Self>) -> Nat { 1 }
             logic fn inspect(self: ModelOf<Self>) -> Nat { self.read() }
         }",
    );
    let parsed = parse_all(&sources, 1);
    let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_beside_prefix(
        types,
        &resolved,
        1,
        true,
        proverb_target::Target::host(),
    );
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let tree = proverb_types::typed_out::emit_all(&resolved, &checked)
        .into_iter()
        .map(|(_, tree)| tree.unwrap())
        .find(|d| d.path_of(d.path).ends_with("::inspect"))
        .unwrap();
    let DeclKind::LogicFn(f) = &tree.kind else {
        panic!()
    };
    let tail = f.body.as_ref().unwrap().tail.as_ref().unwrap();
    let ExprKind::Call { args, .. } = &tail.kind else {
        panic!("{tail:?}")
    };
    assert!(matches!(args[0].kind, ExprKind::Local(_)), "{args:?}");
}

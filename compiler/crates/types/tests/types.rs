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
        let (std, types) = prefix();
        let parsed = parse_all(&sources, 1);
        let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
        let checked = proverb_types::check_with_prefix_using(
            types,
            &resolved,
            1,
            true,
            std.target(),
            Some(proverb_elab::macro_code::prepare),
        );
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
        (codes, errors, dump)
    });
    for (case, (codes, errors, dump)) in cases.iter().zip(checks) {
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
                recorded(&here().join("tests/library-types.txt"), shared, &mut wrong);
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

#[test]
fn module_fragment_helpers_preserve_their_category() {
    let program = r#"
use std::macros::{Expr, Inits};
fn choose(a: Inits, b: Inits, both: bool) -> Inits {
    if both { a + b } else { b }
}
fn assemble(seed: Inits) -> Inits {
    let mut xs = Inits::new();
    xs += choose(seed, seed, true);
    xs
}
macro fn keep(x: Expr<u32>) -> Expr<u32> {
    let _ = assemble(Inits::new());
    x
}
fn main() -> u32 { keep!(43u32) }
"#;
    for category in [
        "Inits", "Stmts", "Fields", "Variants", "Arms", "Items", "Elems", "Params", "Args",
        "Generics", "Bounds",
    ] {
        let source = program.replace("Inits", category);
        let (r, checked) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(r.errors(), 0, "{source}\n{}", r.render());
        assert_eq!(checked.errors(), 0, "{source}\n{}", checked.render(&r));
    }
    for source in [
        "use std::macros::Field; struct Runtime { field: Field }",
        "use std::macros::{Field, Fragments}; type Wrapped = Fragments<Field>; struct Runtime { field: Wrapped }",
        "use std::macros::{Inits, Fields}; fn swapped(xs: Inits) -> Fields { xs }",
        "use std::macros::{Inits, Fields}; fn combine(a: Inits, b: Fields) -> Inits { a + b }",
        "use std::macros::{Inits, Expr}; macro fn bad(x: Expr<u32>) -> Expr<u32> { let xs = Inits::new(); `{ $xs $x }` }",
        "use std::macros::Inits; fn build() -> Inits { Inits::new() } fn runtime() { let _ = build(); }",
    ] {
        let (r, checked) = after_prefix(PackageSource::from_example(source));
        assert_eq!(r.errors(), 0, "{source}\n{}", r.render());
        assert!(checked.errors() > 0, "{source}");
    }
}

#[test]
fn statement_splices_report_the_actual_fragment_category() {
    for category in [
        "Inits", "Stmts", "Fields", "Variants", "Arms", "Items", "Elems", "Params", "Args",
        "Generics", "Bounds",
    ] {
        let source = format!(
            "use std::macros::{{{category}, Expr}}; macro fn build() -> Expr<u32> {{ let xs = {category}::new(); `{{ $xs 0u32 }}` }}"
        );
        let (r, checked) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(r.errors(), 0, "{source}\n{}", r.render());
        let report = checked.render(&r);
        if category == "Stmts" {
            assert_eq!(checked.errors(), 0, "{report}");
        } else {
            assert_eq!(checked.errors(), 1, "{report}");
            assert!(
                report.contains(&format!(
                    "{category} cannot be placed where statements are expected"
                )),
                "{report}"
            );
        }
    }
}

#[test]
fn module_fragment_categories_have_no_runtime_representation() {
    for source in [
        "use std::macros::Inits; struct Bad { xs: Inits }",
        "use std::macros::Params; fn bad() { let _ = Params::new(); }",
        "use std::macros::Generics; type Bad = Generics; struct X { xs: Bad }",
        "use std::macros::Bounds; fn bad() -> Bounds { loop {} } fn runtime() { let _ = bad(); }",
        "use std::macros::Args; fn bad() { let _ = Args {}; }",
        "use std::macros::Elems; fn bad(xs: Elems) {} fn runtime() { let _ = bad; }",
        "use std::macros::Arms; struct Bad { xs: Arms }",
        "use std::macros::FieldOf; struct Bad { x: FieldOf<u32, bool> }",
        "use std::macros::FieldOf; fn bad() { let _ = FieldOf {}; }",
        "use std::macros::Param; fn bad() { let _ = Param {}; }",
        "use std::macros::Generic; fn bad(x: Generic) {} fn runtime() { let _ = bad; }",
        "use std::macros::Init; fn bad() { let _ = Init {}; }",
        "use std::macros::Arm; fn bad() { let _ = Arm {}; }",
        "use std::macros::Elem; fn bad() { let _ = Elem {}; }",
        "use std::macros::Arg; fn bad() { let _ = Arg {}; }",
        "use std::macros::Bound; fn bad() { let _ = Bound {}; }",
    ] {
        let (resolved, checked) = after_prefix(PackageSource::from_example(source));
        assert_eq!(resolved.errors(), 0, "{source}\n{}", resolved.render());
        let errors: Vec<_> = checked
            .files
            .iter()
            .flat_map(|f| &f.diags)
            .filter(|d| !d.is_warning())
            .map(|d| d.code)
            .collect();
        assert_eq!(
            errors,
            [codes::MACRO_STAGE],
            "{source}\n{}",
            checked.render(&resolved)
        );
    }
    let source = "use std::macros::Generic; fn helper(x: Generic) {} struct Param {} struct Args { x: Param } fn ok() -> Args { Args { x: Param {} } }";
    let (resolved, checked) = after_prefix(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
}

#[test]
fn module_computed_member_errors_stay_inside_the_unsupported_operation() {
    for (body, code, token) in [
        ("e.parts[0usize]", codes::NO_MEMBER, "parts"),
        (
            "let other = e; other.args[0usize]",
            codes::NO_MEMBER,
            "args",
        ),
        ("e.as_value<i64>().unwrap()", codes::NO_MEMBER, "as_value"),
        (
            "if true { e } else { e.children() }",
            codes::NO_MEMBER,
            "children",
        ),
        // The bad member owns the diagnostic now that fixed arrays support indexing.
        (
            "let _x = e.fake; let a = [e]; a[0usize]",
            codes::NO_MEMBER,
            "fake",
        ),
    ] {
        let source = format!(
            "use std::macros::Expr;\nmacro fn take(e: Expr<i64>) -> Expr<i64> {{ {body} }}"
        );
        let (resolved, checked) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let errors: Vec<_> = checked
            .files
            .iter()
            .flat_map(|f| &f.diags)
            .filter(|d| !d.is_warning())
            .collect();
        assert_eq!(errors.len(), 1, "{}", checked.render(&resolved));
        let error = errors[0];
        assert_eq!(error.code, code, "{}", checked.render(&resolved));
        let span = error.primary.span;
        assert_eq!(
            &source[span.start as usize..span.end as usize],
            token,
            "{body}"
        );
    }
}

/// Use the real embedded library. A lookalike user type named Expr cannot
/// grant its caller access to the compiler's expression type.
#[test]
fn fixed_expression_macros_check_both_sides_of_the_boundary() {
    let cases = [
        (
            "macro fn keep(x: Expr<u32>) -> Expr<u32> { `$x` }\nfn f() -> u32 { keep!(1u32) }",
            &[][..],
        ),
        (
            "macro fn keep<T>(x: Expr<T>) -> Expr<T> { `$(x)` }\nfn f() -> u64 { keep!(4) }",
            &[],
        ),
        (
            "macro fn keep(x: Expr<u32>) -> Expr<u32> { `{ let x = $x; x }` }",
            &[],
        ),
        (
            "macro fn twice(x: Expr<u32>) -> Expr<u32> { `$x + $x` }\nfn f() -> u32 { twice!(twice!(3u32)) }",
            &[],
        ),
        (
            "macro fn keep(x: Expr<u32>) -> Expr<u32> { `$x` }\nfn f() -> u32 { keep!(true) }",
            &[codes::MISMATCH],
        ),
        (
            "macro fn keep(x: Expr<u32>) -> Expr<u32> { `$x` }\nfn f() -> u32 { keep!(1, 2) }",
            &[codes::WRONG_COUNT],
        ),
        (
            "macro fn keep(x: Expr<u32>) -> Expr<u32> { `$x` }\nfn f() -> u32 { keep!() }",
            &[codes::WRONG_COUNT],
        ),
        (
            "macro fn bad(x: Expr<u32>) -> Expr<u32> { `true` }\nfn a() -> u32 { bad!(1) }\nfn b() -> u32 { bad!(2) }",
            &[codes::MISMATCH],
        ),
        (
            "macro fn bad(x: Expr<u32>) -> Expr<u32> { `x` }",
            &[codes::MACRO_STAGE],
        ),
        (
            "macro fn bad(x: Expr<u32>) -> Expr<u32> { `return $x` }",
            &[codes::MACRO_EXIT],
        ),
        (
            "macro fn bad() -> Expr<u32> { `break` }",
            &[codes::MACRO_EXIT],
        ),
        (
            "macro fn bad() -> Expr<u32> { `continue` }",
            &[codes::MACRO_EXIT],
        ),
        (
            "macro fn bad(x: Expr<u32>) -> Expr<u32> { `$x?` }",
            &[codes::MACRO_EXIT],
        ),
        ("macro fn bad() -> Expr<u32> { 3u32 }", &[codes::MISMATCH]),
        (
            "macro fn bad(..x: Expr<u32>) -> Expr<u32> { `1u32` }",
            &[codes::MACRO_UNSUPPORTED],
        ),
        (
            "const N: u32 = 4u32; const M: u32 = N; macro fn fixed() -> Expr<u32> { `$M` } fn f() -> u32 { fixed!() }",
            &[],
        ),
        (
            "const N: u32 = 4u32; macro fn xor(n: u32) -> Expr<u32> { `$(n ^ N)` } fn f() -> u32 { xor!(5u32) }",
            &[],
        ),
        (
            "const N: bool = true; macro fn bad() -> Expr<u32> { `$N` }",
            &[codes::MISMATCH],
        ),
        (
            "macro fn bad(x: Expr<u32>) -> Expr<u32> { `$(x + 1)` }",
            &[codes::NO_OPERATOR],
        ),
        (
            "macro fn bad(x: Expr<u32>) -> Expr<u32> { `$(x + x)` }",
            &[codes::NO_OPERATOR],
        ),
        (
            "macro fn add(e: Expr<u32>, n: u32) -> Expr<u32> { `$e + $(n + 1u32)` }\nfn f(x: u32) -> u32 { add!(x, 2u32 * 4u32) }",
            &[],
        ),
        (
            "macro fn bad() -> Expr<u32> { `` }",
            &[codes::MACRO_UNSUPPORTED],
        ),
        (
            "macro fn keep(x: Expr<u32>) -> Expr<u32> { `$x` }\nfn f() -> u32 { keep(1u32) }",
            &[codes::MACRO_USE],
        ),
        (
            "fn plain(x: u32) -> u32 { x }\nfn f() -> u32 { plain!(1u32) }",
            &[codes::MACRO_USE],
        ),
        (
            "use std::macros::Name; macro fn label(x: Name) -> Name { x }",
            &[codes::MACRO_UNSUPPORTED],
        ),
        (
            "use std::macros::Name; fn label(x: Name) -> Name { x }",
            &[],
        ),
        (
            "macro fn bad() -> u32 { `1u32` }",
            &[codes::MACRO_UNSUPPORTED],
        ),
        (
            "macro fn bad() -> (&u32, &u32) { `1u32` }",
            &[codes::MACRO_UNSUPPORTED],
        ),
        ("fn f() -> u32 { `3u32` }", &[codes::MACRO_STAGE]),
        ("fn f() { let _x = Expr {}; }", &[codes::MACRO_STAGE]),
        (
            "macro fn selected(pair: (bool, (u32, u32))) -> Expr<u32> { let (flag, (x, y)) = pair; if flag { `$x` } else { `$y` } } fn chosen() -> u32 { selected!((false, (2u32, 43u32))) }",
            &[],
        ),
        (
            "macro fn selected(pair: (bool, (u32, u32))) -> Expr<u32> { let (flag, (x, y)) = pair; if flag { `$x` } else { `$y` } } fn chosen(b: bool) -> u32 { selected!((b, (2u32, 43u32))) }",
            &[codes::MACRO_STAGE],
        ),
        (
            "macro fn opaque(x: Expr<(u32, bool)>) -> Expr<(u32, bool)> { `$x` } fn opaque_use(n: u32) -> (u32, bool) { opaque!((n, false)) }",
            &[],
        ),
        (
            "#[derive(Copy, Literal)] struct Pair { a: u32, b: bool } #[derive(Copy, Literal)] enum Flag { Off, On(Pair) } macro fn packed(n: u32) -> Expr<Flag> { let p = Pair { a: n, b: true }; let flag = Flag::On(p); `$flag` } fn packed_use() -> Flag { packed!(43u32) }",
            &[],
        ),
        (
            "macro fn both(n: u32) -> Expr<(bool, u32)> { let p = (false, n); `$p` } fn both_use() -> (bool, u32) { both!(43u32) }",
            &[],
        ),
        (
            "macro fn rows(n: u32) -> Expr<[u32; 2]> { let row = [n, 1u32]; `$row` }",
            &[],
        ),
        (
            "#[derive(Copy)] struct Data { a: u32 } macro fn bad(n: u32) -> Expr<Data> { let d = Data { a: n }; `$d` }",
            &[codes::MACRO_STAGE],
        ),
        (
            "macro fn bad(e: Expr<u32>) -> Expr<(u32, bool)> { let d = (e, false); `$d` }",
            &[codes::MACRO_STAGE],
        ),
        ("fn f(x: Expr<u32>) {}", &[]),
        (
            "use std::macros::ConstArray;\nfn observed(e: Expr) -> bool { e.source == \"true\" }\nmacro fn written(e: Expr<bool>) -> Expr<bool> { if observed(e) { `true` } else { `false` } }\nmacro fn several(e: Expr<Any>, ..xs: ConstArray<Expr>) -> Expr<usize> { if observed(e) { let n = xs.len(); `$n` } else { `0usize` } }\nfn read() -> usize { several!(written!(true), 5u32, true, (false, 3u32)) }",
            &[],
        ),
        (
            "fn typed(e: Expr<u32>) -> Expr<u32> { e }\nmacro fn bad(e: Expr) -> Expr<u32> { typed(e) }",
            &[codes::MISMATCH],
        ),
        (
            "macro fn bad(e: Expr<bool>) -> Expr { e }",
            &[codes::MACRO_STAGE],
        ),
        (
            "macro fn bad(e: Expr) -> Expr<bool> { `$e` }",
            &[codes::MACRO_STAGE],
        ),
        (
            "struct Any {}\nmacro fn keep(e: Expr<Any>) -> Expr<Any> { `$e` } fn f() -> Any { keep!(false) }",
            &[codes::MISMATCH],
        ),
        (
            "fn fixed<T>(e: Expr<T>) -> Expr<bool> { `true` }\nmacro fn bad(e: Expr) -> Expr<bool> { fixed(e) }",
            &[codes::MACRO_STAGE],
        ),
        (
            "macro fn hidden(e: Expr) -> Expr<bool> { `true` }\nfn test() -> bool { hidden!(!5u32 && false) }",
            &[codes::MISMATCH],
        ),
        (
            "use std::macros::ConstArray;\nmacro fn first<T>(x: Expr<T>, ..xs: ConstArray<Expr<T>>) -> Expr<T> { `$x` }\nfn a() -> bool { first!(true) }\nfn b() -> u32 { first!(1u32, 2u32, 3u32) }",
            &[],
        ),
        (
            "use std::macros::ConstArray;\nmacro fn first<T>(x: Expr<T>, ..xs: ConstArray<Expr<T>>) -> Expr<T> { `$x` }\nfn b() -> u32 { first!(1u32, 2u32, false) }",
            &[codes::MISMATCH],
        ),
        (
            "use std::macros::ConstArray;\nmacro fn first(x: Expr<u32>, ..xs: ConstArray<Expr<u32>>) -> Expr<u32> { `$x` }\nfn b() -> u32 { first!() }",
            &[codes::WRONG_COUNT],
        ),
        (
            "use std::macros::ConstArray;\nmacro fn count(..xs: ConstArray<Expr<u32>>) -> Expr<usize> { `$(xs.len())` }\nfn n() -> usize { count!(1u32, 4u32) }",
            &[],
        ),
        (
            "use std::macros::ConstArray;\nmacro fn pick<T>(x: Expr<T>, ..xs: ConstArray<Expr<T>>) -> Expr<T> { if xs.is_empty() { x } else { match xs.rev().get(0usize) { Some(e) => e, None => x, } } }\nfn b() -> bool { pick!(true, false) }",
            &[],
        ),
        (
            "use std::macros::ConstArray;\nmacro fn pick(x: Expr<u32>, ..xs: ConstArray<Expr<u32>>) -> Expr<u32> { match xs.get(false) { Some(e) => e, None => x, } }",
            &[codes::MISMATCH],
        ),
        (
            "macro fn bad(n: u32) -> Expr<bool> { `$(n ^ 1u32)` }",
            &[codes::MISMATCH],
        ),
        (
            "macro fn bad(e: Expr<u32>, b: bool) -> Expr<bool> { `$if b { true } else { $e }` }",
            &[codes::MISMATCH],
        ),
        (
            "use std::macros::ConstArray;\nmacro fn collect(..xs: ConstArray<Expr<u32>>) -> Expr<u32> { `{ let mut a = 0u32; $for x in xs { let v = $x; a = a | v; } a }` } fn go() -> u32 { collect!(43u32, 1u32) | collect!() }",
            &[],
        ),
        (
            "use std::macros::ConstArray;\nmacro fn bad(..xs: ConstArray<Expr<u32>>) -> Expr<u32> { `{ $for x in xs { let v: bool = $x; } 0u32 }` } fn go() -> u32 { bad!() }",
            &[codes::MISMATCH],
        ),
        (
            "use std::macros::ConstArray;\nmacro fn bad(..xs: ConstArray<Expr<u32>>) -> Expr<u32> { `{ $for x in xs { let y = x; } 0u32 }` }",
            &[codes::MACRO_STAGE],
        ),
        (
            "use std::macros::ConstArray;\nmacro fn merge_bits(..xs: ConstArray<Expr<u32>>) -> Expr<u32> { let mut out: Expr<u32> = `0u32`; for x in xs { out = `$out | $x`; } out } fn go() -> u32 { merge_bits!(8u32, 35u32) | merge_bits!() }",
            &[],
        ),
        (
            "use std::macros::ConstArray;\nmacro fn choose(..xs: ConstArray<Expr<bool>>) -> Expr<bool> { for x in xs.rev() { return x; } `false` }",
            &[],
        ),
        (
            "use std::macros::ConstArray;\nmacro fn bits(..xs: ConstArray<u32>) -> Expr<u32> { let mut n = 0u32; for x in xs { n = n | x; } `$n` }",
            &[],
        ),
        (
            "use std::macros::ConstArray;\nmacro fn bad(..xs: ConstArray<Expr<u32>>) -> Expr<bool> { for x in xs { return x; } `false` }",
            &[codes::MISMATCH],
        ),
        (
            "use std::macros::ConstArray;\nfn size<U>(xs: ConstArray<Expr<U>>) -> usize { xs.len() }\nmacro fn count(..xs: ConstArray<Expr<u32>>) -> Expr<usize> { `$(size(xs))` }\nfn n() -> usize { count!(1u32, 4u32) }",
            &[],
        ),
        (
            "use std::macros::ConstArray;\nfn size(xs: ConstArray<Expr<bool>>) -> usize { xs.len() }\nfn bad() { let _f = size; }",
            &[codes::MACRO_STAGE],
        ),
        (
            "use std::macros::ConstArray;\nfn size(xs: ConstArray<u32>) -> usize { xs.len() } fn leak() { let _f = size; }",
            &[codes::MACRO_STAGE],
        ),
        (
            "use std::macros::ConstArray;\nfn tail(xs: ConstArray<u32>) -> u32 { match xs.rev().get(0usize) { Some(x) => x, None => 0u32, } }\nmacro fn num(..xs: ConstArray<u32>) -> Expr<u32> { `$(tail(xs))` }\nfn a() -> u32 { num!(1u32, 1u32 | 2u32) | num!() }",
            &[],
        ),
        (
            "use std::macros::ConstArray;\nmacro fn num(..xs: ConstArray<u32>) -> Expr<usize> { `$(xs.len())` }\nfn a(x: u32) -> usize { num!(1u32, 2u32, x) }",
            &[codes::MACRO_STAGE],
        ),
        (
            "use std::macros::ConstArray;\nmacro fn num(..xs: ConstArray<bool>) -> Expr<usize> { `$(xs.len())` }\nfn a() -> usize { num!(true, 2u32) }",
            &[codes::MISMATCH],
        ),
        (
            "use std::macros::ConstArray;\nfn forge() { let _xs = ConstArray {}; }",
            &[codes::MACRO_STAGE],
        ),
        (
            "fn take(p: (Expr<u32>, bool)) -> Expr<u32> { let (e, _) = p; e }\nmacro fn ok(e: Expr<u32>) -> Expr<u32> { take((e, false)) }",
            &[],
        ),
        (
            // Ordinary tuple checking reports both the argument and its
            // mismatched element. A builder follows the same rule.
            "fn take(p: (Expr<u32>, bool)) -> Expr<u32> { let (e, _) = p; e }\nmacro fn bad(e: Expr<bool>) -> Expr<u32> { take((e, false)) }",
            &[codes::MISMATCH, codes::MISMATCH],
        ),
        (
            "fn pair() -> (Expr<u32>, bool) { let t: Expr<u32> = `1u32`; (t, false) }\nfn runtime() { let _p = pair(); }",
            &[codes::MACRO_STAGE],
        ),
        (
            "fn probe(p: (bool, (u32, Expr<u32>))) -> bool { let (b, _) = p; b }\nfn runtime() { let _p = probe; }",
            &[codes::MACRO_STAGE],
        ),
        (
            "fn keep<U>(e: Expr<U>) -> Expr<U> { `{ let x: U = $e; x }` }\nmacro fn relay<T>(e: Expr<T>) -> Expr<T> { keep(e) }\nfn f() -> u32 { relay!(1u32) }",
            &[],
        ),
        (
            "fn id<U>(e: Expr<U>) -> Expr<U> { e }\nmacro fn keep<T>(x: Expr<T>) -> Expr<T> { id<T>(x) }\nfn f() -> u32 { keep!(4u32) }",
            &[],
        ),
        (
            "fn id<U>(e: Expr<U>) -> Expr<U> { e }\nmacro fn bad<T>(x: Expr<T>) -> Expr<T> { id<bool>(x) }",
            &[codes::MISMATCH, codes::MISMATCH],
        ),
        (
            "use std::mem::size_of;\nmacro fn bad<T>(x: Expr<T>) -> Expr<T> { let _n = size_of<T>(); x }",
            &[codes::MACRO_STAGE],
        ),
        (
            "fn flag(x: Expr<u32>, off: bool) -> bool { let _t: Expr<u32> = `$x`; !off }\nmacro fn keep(x: Expr<u32>) -> Expr<u32> { if flag(x, false) { x } else { `0u32` } }",
            &[],
        ),
        (
            "fn valid(n: u32) -> bool { n == 3u32 }\nmacro fn ok(n: u32) -> Expr<bool> { `$(valid(n))` }\nfn f() -> bool { ok!(3u32) && valid(2u32) }",
            &[],
        ),
        (
            "fn valid<T>(x: T) -> T { x }\nmacro fn bad() -> Expr<bool> { `$(valid(true))` }",
            &[codes::MACRO_STAGE],
        ),
        (
            "macro fn twice(e: Expr<bool>) -> Expr<bool> { let mut all: Expr<bool> = e; let mut flag = true; while flag { all = `$all && $e`; flag = false; } all }",
            &[],
        ),
        (
            "macro fn twice(e: Expr<bool>) -> Expr<bool> { let mut all = e; all = `$all && $e`; all }",
            &[codes::MACRO_STAGE],
        ),
        (
            "macro fn twice(e: Expr<bool>) -> Expr<bool> { let all: Expr<bool> = e; let mut all = all; all = `$all && $e`; all }",
            &[codes::MACRO_STAGE],
        ),
        (
            "macro fn first(e: Expr<bool>, keep: bool) -> Expr<bool> { if keep { return `$e`; } `false` }",
            &[],
        ),
        (
            "macro fn pick(e: Expr<bool>, on: bool) -> Expr<bool> { `true && $if on { $e } else { false }` }\nfn f() -> bool { pick!(false, true) }",
            &[],
        ),
        (
            "macro fn sample(e: Expr<bool>, on: bool) -> Expr<bool> { `{ let mut v = false; $match on { true => { v = $e; } } v }` }",
            &[],
        ),
        (
            "macro fn sample(e: Expr<bool>, on: bool) -> Expr<bool> { `{ $match on {} $e }` }",
            &[],
        ),
        (
            "macro fn sample(e: Expr<bool>, on: bool) -> Expr<bool> { `{ $match on { _ => {} } $e }` }",
            &[],
        ),
        (
            "macro fn sample(e: Expr<bool>, on: bool) -> Expr<bool> { `{ $match on { true => { let t: u32 = $e; } } $e }` }",
            &[codes::MISMATCH],
        ),
        (
            "macro fn sample(e: Expr<bool>, on: bool) -> Expr<bool> { `$match on { true => $e }` }",
            &[codes::NOT_EXHAUSTIVE],
        ),
        (
            "macro fn sample(e: Expr<bool>, on: bool) -> Expr<bool> { `true && $match on { true => $e }` }",
            &[codes::NOT_EXHAUSTIVE],
        ),
        (
            "macro fn sample(e: Expr<bool>, on: bool) -> Expr<bool> { `{ let v = $match on { true => $e }; v }` }",
            &[codes::NOT_EXHAUSTIVE],
        ),
        (
            "macro fn pick(e: Expr<bool>, on: bool) -> Expr<bool> { `true && $match on { true => $e, false => true }` }",
            &[],
        ),
        (
            "macro fn pick(e: Expr<bool>, on: bool) -> Expr<bool> { `true && $if on { $e } else { 1u32 }` }\nfn f() -> bool { pick!(true, true) }",
            &[codes::MISMATCH],
        ),
        (
            "macro fn keep(e: Expr<u32>, on: bool) -> Expr<u32> { `{ let n = $e; $if on { n } else { n | 1u32 } }` } fn f(n: u32) -> u32 { keep!(n, true) }",
            &[],
        ),
        (
            "macro fn pick(e: Expr<u32>, on: bool) -> Expr<u32> { `{ let n = $e; $match on { true => 8u32 | $if on { n } else { 0u32 }, false => n } }` }",
            &[],
        ),
        (
            "macro fn bad(e: Expr<bool>) -> Expr<bool> { `{ let n = $e; $if n { true } else { false } }` }",
            &[codes::MACRO_STAGE],
        ),
        (
            "macro fn keep(e: Expr<bool>, on: bool) -> Expr<bool> { `{ let mut v = false; $if on { let value = $e; v = value; } else $if false {} v }` }",
            &[],
        ),
        (
            "macro fn keep(e: Expr<bool>, on: bool) -> Expr<bool> { `{ $if on { let a = $e; } $e }` }",
            &[],
        ),
        (
            "macro fn bad(e: Expr<bool>, on: bool) -> Expr<bool> { `{ $if on { let v: u32 = $e; } $e }` } fn run() -> bool { bad!(true, false) }",
            &[codes::MISMATCH],
        ),
        (
            "macro fn bad(e: Expr<bool>, on: bool) -> Expr<bool> { `{ $if on { $e } $e }` }",
            &[codes::MISMATCH],
        ),
        (
            "macro fn bad(e: Expr<bool>, on: bool) -> Expr<bool> { `{ let n = $e; $if on { $n } else { false } }` }",
            &[codes::MACRO_STAGE],
        ),
        (
            "macro fn bad(e: Expr<bool>, on: bool) -> Expr<bool> { `{ let n = $e; $match on { m => m } }` }",
            &[codes::MACRO_STAGE],
        ),
        (
            "macro fn pick(e: Expr<u32>, n: u32) -> Expr<u32> { `$if n == 0u32 { $e } else $if n == 1u32 { $n } else { 2u32 }` }",
            &[],
        ),
        (
            "macro fn pick(e: Expr<bool>, on: bool) -> Expr<bool> { `$if on { $e } else $if false { 1u32 } else { false }` }\nfn f() -> bool { pick!(true, true) }",
            &[codes::MISMATCH],
        ),
        (
            "macro fn choose(e: Expr<u32>, n: u32) -> Expr<u32> { `$match n { 0u32 => $e, m if m > 5u32 => $m, _ => 30u32 }` }",
            &[],
        ),
        (
            "macro fn choose(e: Expr<u32>, n: u32) -> Expr<u32> { `$match n { 0u32 => $e, _ => false }` }\nfn f() -> u32 { choose!(3u32, 0u32) }",
            &[codes::MISMATCH],
        ),
        (
            r#"use std::macros::Name;
fn width(s: Name) -> Result<u32, Name> {
    if s == "wide" { Ok(64u32) } else { Err("unknown width") }
}
macro fn choose(name: Name) -> Expr<u32> {
    let w = match width(name) { Ok(n) => n, Err(_) => 32u32 };
    `$w`
}
fn run() -> u32 { choose!("wide") | choose!("other") }"#,
            &[],
        ),
        ("fn flag(x: Expr<u32>) -> bool { 1u32 }", &[codes::MISMATCH]),
        (
            r#"use std::macros::Error;
fn check(e: Expr<u32>, allow: bool) -> Result<Expr<u32>, Error> {
    let error = Error::at(e, "expected an allowed argument");
    if allow { Ok(e) } else { Err(error) }
}
macro fn allow(e: Expr<u32>, on: bool) -> Result<Expr<u32>, Error> {
    let value = check(e,on)?;
    Ok(value)
}
fn f() -> u32 { allow!(1u32, true) }"#,
            &[],
        ),
        (
            r#"use std::macros::Error; fn bad() { let _x = Error {}; }"#,
            &[codes::MACRO_STAGE],
        ),
        (
            r#"use std::macros::Error;
macro fn first(e: Expr<u32>) -> Result<Expr<u32>,Error> { Ok(e) }
fn use_it() -> u32 { first!(true) }"#,
            &[codes::MISMATCH],
        ),
        (
            r#"use std::macros::Name;
fn spelled(e: Expr<bool>) -> bool {
    let n = Name::of(e.source);
    e.source == "true" && n == "true"
}
macro fn check(e: Expr<bool>) -> Expr<bool> {
    if spelled(e) { `true` } else { `false` }
}
fn f() -> bool { check!(true) }"#,
            &[],
        ),
        (
            r#"use std::macros::Name; fn bad() { let _n = Name::of("a"); }"#,
            &[codes::MACRO_STAGE],
        ),
        (
            r#"use std::macros::Name as Label; use std::macros::concat as join;
fn with(n: Label) -> Label { join("with_", n) }
macro fn named() -> Expr<bool> {
    let n: Label = with("x");
    if n == "with_x" && n != "with_y" { `true` } else { `false` }
}
fn f() -> bool { named!() }"#,
            &[],
        ),
        (
            r#"use std::macros::Name; fn with(n: Name) -> Name { n } fn bad() { let _x = with("x"); }"#,
            &[codes::MACRO_STAGE],
        ),
        (
            r#"use std::macros::concat as join; fn bad() { let _x = join("a", "b"); }"#,
            &[codes::MACRO_STAGE],
        ),
        (
            r#"use std::macros::concat; fn bad() { let _x = concat; }"#,
            &[codes::MACRO_STAGE],
        ),
        (
            r#"use std::macros::Name; fn bad() { let _x = Name {}; }"#,
            &[codes::MACRO_STAGE],
        ),
        (
            r#"use std::macros::Name; fn bad() -> Name { 1u32 }"#,
            &[codes::MISMATCH],
        ),
        (
            r#"struct Name {} fn concat(x: Name, _y: Name) -> Name { x } fn f() -> Name { concat(Name {}, Name {}) }"#,
            &[],
        ),
        (
            "fn flag(x: Expr<u32>) -> bool { true }\nfn bad() { let _p = flag; }",
            &[codes::MACRO_STAGE],
        ),
        (
            "use std::macros::Stmts; fn one(x: Expr<u32>) -> Stmts { `let v = $x; let _ = v;` } macro fn m(x: Expr<u32>) -> Expr<bool> { let s: Stmts = ``; `{ $s $(one(x)) true }` }",
            &[],
        ),
        (
            "use std::macros::Stmts; fn bad(x: Expr<u32>) -> Stmts { `let v: bool = $x;` }",
            &[codes::MISMATCH],
        ),
        (
            "use std::macros::Stmts; macro fn m() -> Expr<bool> { let s: Stmts = ``; `{ let _ = $s; true }` }",
            &[codes::MACRO_STAGE],
        ),
        (
            "macro fn m(x: Expr<u32>) -> Expr<bool> { `{ $x true }` }",
            &[codes::MACRO_STAGE],
        ),
        (
            "use std::macros::Var; fn read(v: Var<u32>) -> Expr<u32> { `$v` } macro fn local(x: Expr<u32>) -> Expr<u32> { let v: Var<u32> = Var::new(\"slot\"); let r = read(v); `{ let $v = $x; $r }` }",
            &[],
        ),
        (
            "use std::macros::Var; fn wrong(v: Var<u32>) -> Expr<bool> { `{ let $v = false; true }` }",
            &[codes::MISMATCH],
        ),
        (
            "use std::macros::Var; fn wrong(v: Var<u32>) -> Expr<bool> { `$v` }",
            &[codes::MISMATCH],
        ),
        (
            "fn bad(v: Expr<u32>) -> Expr<bool> { `{ let $v = 1u32; true }` }",
            &[codes::MACRO_STAGE],
        ),
        (
            "macro fn bad(v: Expr<u32>) -> Expr<bool> { `{ let $v = 1u32; true }` }",
            &[codes::MACRO_STAGE],
        ),
        (
            "use std::macros::Var; fn bad(v: Var<u32>) -> Expr<bool> { `{ let x = 1u32; let $v = &x; true }` }",
            &[codes::MACRO_STAGE],
        ),
        (
            "use std::macros::{Var, Stmts}; fn update(v: Var<u32>) -> Stmts { `$v = 1u32; $v |= 2u32;` }",
            &[],
        ),
        (
            "use std::macros::{Var, Stmts}; fn wrong(v: Var<u32>) -> Stmts { `$v = false;` }",
            &[codes::MISMATCH],
        ),
        (
            "use std::macros::Stmts; fn wrong(v: Expr<u32>) -> Stmts { `$v = 2u32;` }",
            &[codes::NOT_A_PLACE],
        ),
        (
            "use std::macros::Var; fn forge() -> Var<u32> { Var {} }",
            &[codes::MACRO_STAGE],
        ),
        (
            "use std::macros::Var; fn bad() { let _ = Var::new(\"slot\"); }",
            &[codes::MACRO_STAGE],
        ),
        (
            "use std::macros::Stmts; fn bad() { let _ = Stmts {}; }",
            &[codes::MACRO_STAGE],
        ),
        (
            "use std::macros::Stmts; fn bad() { let _ = Stmts::new(); }",
            &[codes::MACRO_STAGE],
        ),
        (
            "use std::macros::Stmts; fn empty() -> Stmts { Stmts::new() }",
            &[],
        ),
        (
            "use std::macros::Stmts; fn join(mut a: Stmts, b: Stmts) -> Stmts { a += b; a + b }",
            &[],
        ),
        (
            "use std::macros::Stmts; macro fn f(x: Expr<u32>) -> Expr<u32> { let mut s: Stmts = Stmts::new(); s = ``; s += `let item = $x;`; `{ $s 43u32 }` }",
            &[],
        ),
        (
            "use std::macros::Stmts; macro fn f(x: Expr<u32>) -> Expr<u32> { let mut s: Stmts = ``; s += `let item: bool = $x;`; `{ $s 43u32 }` }",
            &[codes::MISMATCH],
        ),
        (
            "use std::macros::Stmts; fn bad(a: Stmts, b: Expr<bool>) -> Stmts { a + b }",
            &[codes::MISMATCH],
        ),
        (
            "fn bad(a: Expr<bool>, b: Expr<bool>) -> Expr<bool> { a + b }",
            &[codes::NO_OPERATOR],
        ),
        (
            r#"trusted "test" fn read() -> u32 { 1u32 }
macro fn make() -> Expr<u32> { let n = read(); `$n` }"#,
            &[codes::MACRO_STAGE],
        ),
        (
            r#"trusted "test" fn read() -> u32 { 1u32 }
macro fn make() -> Expr<u32> { `read()` }"#,
            &[],
        ),
        ("struct Stmts {} fn ordinary(x: Stmts) -> Stmts { x }", &[]),
        (
            "use std::macros::Fragments; fn bad(x: Fragments<()>) {}",
            &[codes::MACRO_STAGE],
        ),
        (
            "use std::macros::Fields; struct Bad { x: Fields }",
            &[codes::MACRO_STAGE],
        ),
        (
            "use std::macros::Fields; fn bad() { let _ = Fields {}; }",
            &[codes::MACRO_STAGE],
        ),
        (
            "use std::macros::Items; fn bad() { let _ = Items::new(); }",
            &[codes::MACRO_STAGE],
        ),
        (
            "use std::macros::Variants; type Bad = Variants; struct Container { list: Bad }",
            &[codes::MACRO_STAGE],
        ),
        (
            "use std::macros::Items; fn bad() -> Items { loop {} } fn runtime() { let _ = bad(); }",
            &[codes::MACRO_STAGE],
        ),
        (
            "fn helper(x: Expr<u32>) -> Expr<u32> { x }\nfn f() { let _p = helper; }",
            &[codes::MACRO_STAGE],
        ),
    ];
    for (source, expected) in cases {
        let text = format!("use std::macros::Expr;\n{source}");
        let (resolved, checked) = after_prefix(PackageSource::from_example(&text));
        assert_eq!(resolved.errors(), 0, "{text}\n{}", resolved.render());
        let errors: Vec<_> = checked
            .files
            .iter()
            .flat_map(|f| &f.diags)
            .filter(|d| !d.is_warning())
            .map(|d| d.code)
            .collect();
        assert_eq!(errors, expected, "{text}\n{}", checked.render(&resolved));
    }
    let (resolved, checked) = after_prefix(PackageSource::from_example(
        "struct Expr<T> {}\nmacro fn fake() -> Expr<u32> { `1u32` }",
    ));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    assert_eq!(checked.errors(), 1, "{}", checked.render(&resolved));
    assert!(checked.render(&resolved).contains("P0272"));
}

#[test]
fn fixed_pattern_macro_coverage_uses_the_placed_constructor() {
    for (body, arms, expected) in [
        ("`true`", "first!() => 43u32, false => 0u32,", &[][..]),
        (
            "let p: Pat<bool> = `false`; p",
            "first!() => 43u32, true => 0u32,",
            &[],
        ),
        ("`_`", "first!() => 43u32,", &[]),
        ("`true`", "first!() => 43u32,", &[codes::NOT_EXHAUSTIVE]),
        (
            "`true`",
            "first!() => 43u32, true => 1u32, false => 0u32,",
            &[codes::UNREACHABLE],
        ),
        (
            "`_`",
            "first!() => 43u32, true => 1u32,",
            &[codes::UNREACHABLE],
        ),
    ] {
        let src = format!(
            "// file: dep/lib.prvb\nuse std::macros::Pat;
pub macro fn first() -> Pat<bool> {{ {body} }}
// file: app/main.prvb
use dep::first;
fn f(x: bool) -> u32 {{ match x {{ {arms} }} }}"
        );
        let (resolved, checked) = after_prefix(PackageSource::from_example(&src));
        assert_eq!(resolved.errors(), 0, "{src}\n{}", resolved.render());
        let got: Vec<_> = checked
            .files
            .iter()
            .flat_map(|f| &f.diags)
            .filter(|d| !d.is_warning())
            .map(|d| d.code)
            .collect();
        assert_eq!(got, expected, "{src}\n{}", checked.render(&resolved));
    }
    for (body, expected) in [
        (
            "macro fn bad() -> Pat<bool> { `3u32` }",
            codes::MACRO_UNSUPPORTED,
        ),
        (
            "macro fn one() -> Pat<bool> { `true` } fn f(x: u32) { match x { one!() => (), _ => (), } }",
            codes::MISMATCH,
        ),
        (
            "macro fn one() -> Pat<bool> { `true` } fn f(x: bool) { match x { one!(x) => (), _ => (), } }",
            codes::MACRO_UNSUPPORTED,
        ),
        (
            "macro fn one() -> Pat<bool> { `true` } fn f() { one!(); }",
            codes::MACRO_UNSUPPORTED,
        ),
    ] {
        let src = format!("use std::macros::Pat;\n{body}");
        let (resolved, checked) = after_prefix(PackageSource::from_example(&src));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        assert!(
            checked
                .files
                .iter()
                .flat_map(|f| &f.diags)
                .any(|d| d.code == expected),
            "{src}\n{}",
            checked.render(&resolved)
        );
    }
}

#[test]
fn fixed_type_macros_check_declarations_and_positions() {
    let cases = [
        (
            "macro fn int_type() -> Type { let t: Type = `u32`; t } fn f(x: int_type!()) -> u32 { x }",
            None,
        ),
        (
            "macro fn pair() -> Type { `(u32, bool)` } fn f(x: (u32, bool)) -> pair!() { x }",
            None,
        ),
        (
            "macro fn int_type() -> Type { `u32` } fn f(x: int_type!()) -> bool { x }",
            Some(codes::MISMATCH),
        ),
        (
            "macro fn int_type() -> Type { `u32` } fn f(x: int_type!(true)) {}",
            Some(codes::WRONG_COUNT),
        ),
        (
            "macro fn int_type() -> Type { `u32` } fn f() { int_type!(); }",
            Some(codes::MACRO_UNSUPPORTED),
        ),
        (
            "macro fn val() -> Expr<u32> { `0u32` } fn f(x: val!()) {}",
            Some(codes::MACRO_UNSUPPORTED),
        ),
        (
            "macro fn invalid() -> Type { `invalid!()` }",
            Some(codes::MACRO_UNSUPPORTED),
        ),
        (
            "macro fn extra() -> Type { let x: Type = `bool`; `u32` }",
            Some(codes::MACRO_UNSUPPORTED),
        ),
        (
            "macro fn params(x: bool) -> Type { `u32` }",
            Some(codes::MACRO_UNSUPPORTED),
        ),
        ("fn f() { let x = Type {}; }", Some(codes::MACRO_STAGE)),
        ("struct Leak { t: Type }", Some(codes::MACRO_STAGE)),
    ];
    for (case, code) in cases {
        let src = format!("use std::macros::{{Expr, Type}};\n{case}");
        let (resolved, checked) = after_prefix(PackageSource::from_example(&src));
        assert_eq!(resolved.errors(), 0, "{src}\n{}", resolved.render());
        let errors: Vec<_> = checked
            .files
            .iter()
            .flat_map(|f| &f.diags)
            .filter(|d| !d.is_warning())
            .map(|d| d.code)
            .collect();
        assert_eq!(
            errors,
            code.into_iter().collect::<Vec<_>>(),
            "{src}\n{}",
            checked.render(&resolved)
        );
    }
    let (resolved, checked) = after_prefix(PackageSource::from_example(
        "use std::macros::Type; macro fn int_type() -> Type { let t = `u32`; t }",
    ));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    assert_eq!(checked.errors(), 1, "{}", checked.render(&resolved));
    assert!(
        checked
            .render(&resolved)
            .contains("this template needs a type: write let t: Type")
    );
    let (resolved, checked) = after_prefix(PackageSource::from_example(
        "struct Type {} macro fn fake() -> Type { `u32` }",
    ));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    assert!(
        checked.render(&resolved).contains("P0272"),
        "{}",
        checked.render(&resolved)
    );
}

#[test]
fn fixed_type_macro_replay_tracks_exported_signatures() {
    use proverb_types::{check_for_export, typed_out};
    let target = proverb_target::Target::host();
    let (std, types) = prefix();
    for resident in [false, true] {
        let mut memory = Memory(Default::default(), resident.then(Default::default));
        for (value, leaf) in [
            ("u32", "0"),
            ("u32", "8"),
            ("i32", "8"),
            ("u32", "8"),
            ("bool", "2"),
            ("u32", "0"),
        ] {
            let src = format!(
                "// file: dep/lib.prvb\nuse std::macros::Type;
pub macro fn word() -> Type {{ let t: Type = `{value}`; t }}
// file: app/main.prvb
use dep::word;
fn take(x: word!()) -> word!() {{ x }}
fn output() -> u32 {{ take(42u32) }}
fn leaf() -> u32 {{ {leaf}u32 }}"
            );
            let sources = PackageSource::from_example(&src);
            let parsed = parse_all(&sources, 1);
            let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
            assert_eq!(resolved.errors(), 0, "{}", resolved.render());
            let (warm, reuse) =
                check_for_export(types, &resolved, 2, target, Some((&memory, false)));
            let (fresh, _) = check_for_export(types, &resolved, 1, target, None);
            assert_eq!(warm.render(&resolved), fresh.render(&resolved), "{src}");
            assert_eq!(
                fresh.errors() == 0,
                value == "u32",
                "{src}\n{}",
                fresh.render(&resolved)
            );
            let got = typed_out::into_trees(&resolved, warm);
            assert_eq!(got, typed_out::into_trees(&resolved, fresh), "{src}");
            assert_eq!(got.len(), if value == "u32" { 3 } else { 0 }, "{src}");
            if resident {
                memory.1 = reuse.resident;
            }
        }
    }
}

#[test]
fn fixed_expression_macro_uses_its_packages_private_helper() {
    let src = r#"// file: dep/lib.prvb
use std::macros::Expr;
fn clamp(n: u32) -> u32 { n }
pub macro fn checked(e: Expr<u32>) -> Expr<u32> { `clamp($e)` }
// file: app/main.prvb
use dep::checked;
fn clamp(n: bool) -> bool { n }
fn f(e: u32) -> u32 { checked!(e) }
"#;
    let (resolved, checked) = after_prefix(PackageSource::from_example(src));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
}

#[test]
fn fixed_expression_macro_checks_a_private_field_in_its_original_scope() {
    let src = r#"// file: dep/lib.prvb
use std::macros::Expr;
pub struct Counter { n: u32 }
pub macro fn read(x: Expr<Counter>) -> Expr<u32> { `$x.n` }
pub macro fn id(x: Expr<u32>) -> Expr<u32> { `$x` }
// file: app/main.prvb
use dep::Counter;
use dep::read;
use dep::id;
fn f(x: Counter) -> u32 { read!(x) }
fn g(x: Counter) -> u32 { id!(x.n) }
"#;
    for public in [false, true] {
        let source = if public {
            src.replace("n: u32", "pub n: u32")
        } else {
            src.to_owned()
        };
        let (resolved, checked) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let errors = checked
            .files
            .iter()
            .flat_map(|f| &f.diags)
            .filter(|d| !d.is_warning())
            .map(|d| d.code)
            .collect::<Vec<_>>();
        let expected = if public {
            &[][..]
        } else {
            &[codes::MEMBER_NOT_VISIBLE][..]
        };
        assert_eq!(errors, expected, "{}", checked.render(&resolved));
        if !public {
            let message = checked.render(&resolved);
            assert!(message.contains("id!(x.n)"), "{message}");
        }
    }
}

#[test]
fn fixed_expression_macro_keeps_proposition_holes_in_argument_order() {
    use proverb_typed::{DeclKind, Ty};
    use proverb_types::{items::FnId, typed_out::emit_fn};

    let src = "use std::macros::Expr;
        macro fn known(p: Expr<Prop>, x: Expr<u32>) -> Expr<u32> { `{ prove!($p); $x }` }
        fn f(n: u32) -> u32 needs(@(n > 2u32)) { known!(n > 1u32, n) }";
    let (std, prefix) = prefix();
    let sources = PackageSource::from_example(src);
    let parsed = parse_all(&sources, 1);
    let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
    let checked = proverb_types::check_beside_prefix(
        prefix,
        &resolved,
        1,
        true,
        proverb_target::Target::host(),
    );
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let i = checked
        .sigs
        .fns
        .iter()
        .position(|f| f.name == "known")
        .unwrap();
    let decl = emit_fn(
        &resolved,
        &checked.sigs,
        checked.bodies[i].as_ref().unwrap(),
        FnId(i as u32),
    )
    .unwrap();
    let DeclKind::Fn(f) = &decl.kind else {
        panic!("expected a template")
    };
    assert!(f.generic.is_empty());
    assert_eq!(f.params.len(), 2);
    assert_eq!(decl.tys[f.params[0].ty.0 as usize], Ty::Prop);
    assert_eq!(f.params[1].ty, f.ret);
}

#[test]
fn fixed_expression_template_reaches_typed_placement() {
    use proverb_typed::{DeclKind, ExprKind as K, place::place_macros};
    use proverb_types::{items::FnId, typed_out::emit_fn};

    let src = r#"// file: dep/lib.prvb
use std::macros::Expr;
fn combine(a: u32, b: u32) -> u32 { a + b }
pub macro fn twice(e: Expr<u32>) -> Expr<u32> { `combine($e, $e)` }
pub macro fn keep<T>(e: Expr<T>) -> Expr<T> { `$e` }
pub macro fn square(e: Expr<u32>) -> Expr<u32> { `$e * $e` }
// file: app/main.prvb
use dep::twice;
use dep::keep;
use dep::square;
fn combine(a: bool) -> bool { a }
fn side(x: u32) -> u32 { x }
fn f(x: u32) -> u32 { twice!(keep!(side(x))) }
fn g(x: u32) -> u32 { square!(side(x)) }
"#;
    let (std, prefix) = prefix();
    let sources = PackageSource::from_example(src);
    let parsed = parse_all(&sources, 1);
    let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
    let checked = proverb_types::check_beside_prefix(
        prefix,
        &resolved,
        1,
        true,
        proverb_target::Target::host(),
    );
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let tree = |name: &str| {
        let i = checked
            .sigs
            .fns
            .iter()
            .enumerate()
            .filter(|(_, f)| f.name == name)
            .map(|(i, _)| i)
            .max()
            .unwrap();
        let body = checked.bodies[i].as_ref().unwrap();
        emit_fn(&resolved, &checked.sigs, body, FnId(i as u32)).unwrap()
    };
    let expected = proverb_types::typed_out::emit_all(&resolved, &checked);
    let runtime = expected
        .iter()
        .map(|(_, t)| t.as_ref().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(
        runtime.len(),
        5,
        "macro definitions escaped into runtime exports"
    );
    let target = proverb_target::Target::host();
    let mut cache = Memory(Default::default(), Some(Default::default()));
    for (threads, verify) in [(1, false), (4, false), (2, true)] {
        let observed = std::sync::Mutex::new(Vec::new());
        let (client, reuse) = proverb_types::check_and_stream(
            prefix,
            &resolved,
            threads,
            target,
            Some((&cache, verify)),
            &|slot, decl| {
                let mut calls = observed.lock().unwrap();
                assert!(runtime.contains(&decl), "published raw tree {decl:?}");
                calls.push(slot.index);
            },
        );
        assert_eq!(client.errors(), 0, "{}", client.render(&resolved));
        assert!(reuse.differs.is_empty());
        let mut calls = observed.into_inner().unwrap();
        assert_eq!(calls.len(), runtime.len());
        calls.sort_unstable();
        calls.dedup();
        assert_eq!(calls.len(), runtime.len());
        assert_eq!(
            proverb_types::typed_out::emit_all(&resolved, &client),
            expected
        );
        assert_eq!(
            proverb_types::typed_out::into_trees(&resolved, client),
            expected
        );
        cache.1 = reuse.resident;
    }
    let macros = [tree("twice"), tree("keep"), tree("square")];
    let find = |path: &str| macros.iter().find(|m| m.path_of(m.path) == path);
    // Reuse one failed computation at two uses. A call in an
    // argument may itself have been placed before the outer failure.
    // Lookup records only the argument number. The caller supplies
    // the source node, and all changes to its tables must roll back.
    let rejection = proverb_typed::place::ExpansionFailure {
        argument: Some(0),
        reason: "expected a different input".into(),
    };
    let mut sites = Vec::new();
    for caller in ["f", "g"] {
        let original = tree(caller);
        let mut copy = original.clone();
        let err = proverb_typed::place::try_place_macros(
            &mut copy,
            100,
            &|p| find(p).is_some(),
            &|path, _, _| {
                if matches!(path, "dep::twice" | "dep::square") {
                    Err(rejection.clone())
                } else {
                    Ok(find(path).map(proverb_typed::place::Template::Fixed))
                }
            },
        )
        .unwrap_err();
        assert_eq!(err.what, rejection.reason);
        assert_eq!(copy, original);
        let DeclKind::Fn(f) = &copy.kind else {
            unreachable!()
        };
        let outer = f.body.as_ref().unwrap().tail.as_ref().unwrap();
        assert_ne!(outer.node, err.node);
        sites.push(err.node);
    }
    assert_ne!(sites[0], sites[1]);
    for (name, expected) in [("f", 2), ("g", 1)] {
        let mut d = tree(name);
        assert_eq!(place_macros(&mut d, 100, &find), Ok(expected), "{d:#?}");
        assert!(runtime.contains(&&d));
        let DeclKind::Fn(f) = &d.kind else {
            panic!("expected function")
        };
        let tail = f.body.as_ref().unwrap().tail.as_ref().unwrap();
        let args = match &tail.kind {
            K::Call { callee, args, .. } if name == "f" => {
                assert_eq!(d.path_of(callee.item), "dep::combine");
                args
            }
            K::Prim { args, .. } if name == "g" => args,
            other => panic!("unexpected body of {name}: {other:?}"),
        };
        assert_eq!(args.len(), 2);
        assert_eq!(args[0], args[1]);
        let K::Call { callee, .. } = &args[0].kind else {
            panic!("argument lost")
        };
        assert_eq!(d.path_of(callee.item), "app::side");
        assert_ne!(tail.node, args[0].node);
    }
}

#[test]
fn fixed_expression_replay_places_the_current_transitive_template() {
    use proverb_typed::{DeclKind, ExprKind, Lit};
    use proverb_types::{check_for_export, typed_out};

    let target = proverb_target::Target::host();
    let (std, types) = prefix();
    for resident in [false, true] {
        let mut memory = Memory(Default::default(), resident.then(Default::default));
        for (value, leaf) in [
            ("1u32", "0"),
            ("1u32", "2"),
            ("9u32", "2"),
            ("false", "2"),
            ("7u32", "2"),
            ("1u32", "0"),
        ] {
            // One change to the inner template never changes either signature,
            // the outer template, or the text of the caller.
            let src = format!(
                "use std::macros::Expr;\n\
                macro fn inner() -> Expr<u32> {{ `{value}` }}\n\
                macro fn outer() -> Expr<u32> {{ `inner!()` }}\n\
                fn f() -> u32 {{ outer!() }}\n\
                fn leaf() -> u32 {{ {leaf}u32 }}"
            );
            let sources = PackageSource::from_example(&src);
            let parsed = parse_all(&sources, 1);
            let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
            assert_eq!(resolved.errors(), 0, "{}", resolved.render());
            let (warm, reuse) =
                check_for_export(types, &resolved, 2, target, Some((&memory, false)));
            let (fresh, _) = check_for_export(types, &resolved, 1, target, None);
            assert_eq!(warm.render(&resolved), fresh.render(&resolved), "{src}");
            let got = typed_out::into_trees(&resolved, warm);
            assert_eq!(got, typed_out::into_trees(&resolved, fresh), "{src}");
            if value == "false" {
                assert!(got.is_empty(), "rejected source exported a tree");
            } else {
                assert_eq!(got.len(), 2, "{src}");
                let d = got[0].1.as_ref().unwrap();
                let DeclKind::Fn(f) = &d.kind else {
                    panic!("expected function")
                };
                let tail = f.body.as_ref().unwrap().tail.as_ref().unwrap();
                assert_eq!(
                    tail.kind,
                    ExprKind::Lit(Lit::Int(value.trim_end_matches("u32").into())),
                    "{src}"
                );
            }
            if resident {
                memory.1 = reuse.resident;
            }
        }
    }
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
        // Macros have function numbers even when their trees are private
        // to placement. Check each of those numbers against resolution too.
        if matches!(
            item.kind,
            proverb_resolve::ItemKind::Fn | proverb_resolve::ItemKind::Macro
        ) || constant
        {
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
        let (std, types) = prefix();
        let sources = PackageSource::from_example(&text);
        let parsed = parse_all(&sources, 1);
        let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
        let checked = proverb_types::check_beside_prefix_using(
            types,
            &resolved,
            1,
            false,
            std.target(),
            Some(proverb_elab::macro_code::prepare),
        );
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
fn fixed_expression_macro_replay_tracks_arguments_and_definition() {
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    for resident in [false, true] {
        let mut cache = Memory(Default::default(), resident.then(Default::default));
        // The last edit restores the original program. The cache holds old
        // entries so that rejection must never depend on the previous run.
        for (template, arg, leaf, hits, errors) in [
            ("$x", "1u32", "0u32", 0, 0),
            ("$x", "1u32", "0u32", 4, 0),
            ("$x", "1u32", "222u32", 3, 0),
            ("$x", "false", "222u32", 3, 1),
            ("$x", "2u32", "222u32", 3, 0),
            ("true", "2u32", "222u32", 2, 1),
            ("$x + 1u32", "2u32", "222u32", 2, 0),
            ("$x", "1u32", "0u32", 4, 0),
        ] {
            let text = format!(
                "use std::macros::Expr;\n\
                macro fn take(x: Expr<u32>) -> Expr<u32> {{ `{template}` }}\n\
                fn caller() -> u32 {{ take!({arg}) }}\n\
                fn leaf() -> u32 {{ {leaf} }}\n\
                fn still() -> u32 {{ 19u32 }}"
            );
            let sources = PackageSource::from_example(&text);
            let parsed = parse_all(&sources, 1);
            let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
            assert_eq!(resolved.errors(), 0, "{}", resolved.render());
            let (checked, reuse) =
                proverb_types::check_for_export(types, &resolved, 2, target, Some((&cache, true)));
            let shown = checked.render(&resolved);
            assert_eq!(checked.errors(), errors, "{text}\n{shown}");
            if errors > 0 {
                assert!(shown.contains("P0200"), "{shown}");
            }
            assert!(
                reuse.differs.is_empty() && reuse.signatures_differ.is_empty(),
                "{text}\n{shown}"
            );
            assert_eq!(
                reuse.bodies.reused, hits,
                "resident {resident}\n{text}\n{shown}"
            );
            assert_eq!(reuse.bodies.recomputed, 4 - hits, "{text}");
            if resident {
                cache.1 = reuse.resident;
                let saved = cache.1.as_ref().unwrap();
                if template == "$x" && leaf == "222u32" {
                    assert!(saved.hits >= 1, "no resident hits: {text}");
                }
            }
        }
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
    // Clone is registered now. Even without an evaluator we must
    // reject both the direct request and its alias before export.
    for text in [
        source,
        "use std::clone::Clone as Duplicate; #[derive(Duplicate)] struct S {}",
    ] {
        let (resolved, checked) = after_prefix(PackageSource::from_example(text));
        assert_eq!(resolved.errors(), 0, "{text}: {}", resolved.render());
        let report = checked.render(&resolved);
        assert_eq!(checked.errors(), 1, "{text}: {report}");
        assert!(
            report.contains("P0272") && report.contains("no macro evaluator"),
            "{text}: {report}"
        );
    }
    for (text, missing) in [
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

const DECLARING: &str = r#"// file: dep/lib.prvb
use std::macros::{Impl, Struct};
fn seed() -> u32 { 43u32 }
pub macro fn attach<S>(s: Struct<S>) -> Impl<S> {
    `impl S {
        pub fn attached_value(&self) -> u32 { seed() }
        pub fn attached_flag(&self) -> bool { true }
    }`
}
// file: app/main.prvb
use dep::attach;
fn seed() -> bool { false }
fn first(a: Alpha) -> u32 { a.attached_value() }
fn second(b: Beta) -> bool { b.attached_flag() }
#[derive(attach)] struct Alpha {}
#[derive(attach)] struct Beta {}
struct Gamma {}
"#;

#[test]
fn declaring_methods_are_checked_once_and_indexed_by_subject() {
    // Shared checking must handle a full body with local bindings and
    // definition-site calls, even without an evaluator in this checker.
    let source = DECLARING.replace(
        "{ seed() }",
        "{ let x = seed(); if true { x } else { seed() } }",
    );
    let (resolved, checked) = after_prefix(PackageSource::from_example(&source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    for name in ["attached_value", "attached_flag"] {
        assert_eq!(
            checked.sigs.fns.iter().filter(|f| f.name == name).count(),
            1
        );
    }
    let (resolved, checked) = after_prefix(PackageSource::from_example(&format!(
        "{DECLARING}fn third(c: Gamma) -> u32 {{ c.attached_value() }}"
    )));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    assert_eq!(checked.errors(), 1, "{}", checked.render(&resolved));
    assert!(
        checked
            .files
            .iter()
            .flat_map(|f| &f.diags)
            .any(|d| d.code == codes::NO_MEMBER),
        "{}",
        checked.render(&resolved)
    );
}

#[test]
fn declaring_checks_unused_bodies_and_reports_duplicate_names_at_the_use() {
    for (source, expected) in [
        (
            DECLARING
                .split("// file: app")
                .next()
                .unwrap()
                .replace("{ seed() }", "{ false }"),
            codes::MISMATCH,
        ),
        (
            DECLARING.replace("derive(attach)", "derive(attach, attach)"),
            codes::METHOD_CLASH,
        ),
        (
            format!("{DECLARING}impl Beta {{ fn attached_value(&self) -> u32 {{ 1u32 }} }}"),
            codes::METHOD_CLASH,
        ),
        (
            DECLARING.replace("struct Alpha", "enum Alpha"),
            codes::MACRO_STAGE,
        ),
        (
            DECLARING
                .replace("impl S {", "impl Alpha {")
                .replace("fn seed() -> u32", "struct Alpha {} fn seed() -> u32"),
            codes::MACRO_STAGE,
        ),
        (
            DECLARING.replace("{ seed() }", "{ self.attached_value() }"),
            codes::MACRO_STAGE,
        ),
    ] {
        let (resolved, checked) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{source}\n{}", resolved.render());
        assert!(
            checked
                .files
                .iter()
                .flat_map(|f| &f.diags)
                .any(|d| d.code == expected),
            "{source}\n{}",
            checked.render(&resolved)
        );
    }
}

#[test]
fn declaring_replay_forgets_removed_uses_and_tracks_method_edits() {
    use proverb_types::{check_for_export, typed_out};
    let (std, types) = prefix();
    for resident in [false, true] {
        let mut memory = Memory(Default::default(), resident.then(Default::default));
        for (source, ok) in [
            (DECLARING.to_owned(), true),
            (DECLARING.replace("43u32", "44u32"), true),
            (
                DECLARING.replace("derive(attach)] struct Beta", "derive(Copy)] struct Beta"),
                false,
            ),
            (
                DECLARING.replace("pub fn attached_flag", "pub fn changed"),
                false,
            ),
            (
                DECLARING.replace(
                    "pub fn attached_flag(&self) -> bool { true }",
                    "pub fn attached_flag(&self) -> u32 { 3u32 }",
                ),
                false,
            ),
            (DECLARING.to_owned(), true),
        ] {
            let sources = PackageSource::from_example(&source);
            let parsed = parse_all(&sources, 1);
            let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
            assert_eq!(resolved.errors(), 0, "{}", resolved.render());
            let target = proverb_target::Target::host();
            let (warm, reuse) =
                check_for_export(types, &resolved, 2, target, Some((&memory, false)));
            let (fresh, _) = check_for_export(types, &resolved, 1, target, None);
            assert_eq!(warm.render(&resolved), fresh.render(&resolved), "{source}");
            assert_eq!(
                fresh.errors() == 0,
                ok,
                "{source}\n{}",
                fresh.render(&resolved)
            );
            let trees = typed_out::into_trees(&resolved, warm);
            assert_eq!(trees, typed_out::into_trees(&resolved, fresh), "{source}");
            assert_eq!(!trees.is_empty(), ok, "{source}");
            if resident {
                memory.1 = reuse.resident;
            }
        }
    }
}

#[test]
fn declaring_generic_and_enum_subjects_share_methods_but_check_each_call() {
    let declarations = r#"use std::macros::{Impl, Decl, Enum, Struct};
macro fn tag<S>(s: Decl<S>) -> Impl<S> {
    `impl S {
        pub fn pass(&self, x: S) -> S { x }
        pub fn answer() -> u32 { 43u32 }
    }`
}
macro fn cases<S>(s: Enum<S>) -> Impl<S> {
    `impl S { pub fn flag(&self) -> bool { true } }`
}
#[derive(tag)]
struct Wrap<T> { item: T }
#[derive(tag, cases)]
enum Flag<T> { Empty, Value(T) }
"#;
    let calls = r#"
fn numbers(w: Wrap<u32>, x: Wrap<u32>) -> Wrap<u32> { w.pass(x) }
fn bits(w: Wrap<bool>, x: Wrap<bool>) -> Wrap<bool> { w.pass(x) }
fn check(v: Flag<u32>, other: Flag<u32>) -> bool { v.pass(other).flag() }
fn associated() -> u32 { Wrap<u32>::answer() }"#;
    let src = format!("{declarations}{calls}");
    let (resolved, checked) = after_prefix(PackageSource::from_example(&src));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    assert_eq!(
        checked.sigs.fns.iter().filter(|f| f.name == "pass").count(),
        1
    );

    for (source, expected) in [
        (
            src.replace("x: Wrap<bool>", "x: Wrap<u32>"),
            codes::MISMATCH,
        ),
        (
            src.replace("s: Decl<S>", "s: Struct<S>"),
            codes::MACRO_STAGE,
        ),
        (
            src.replace("#[derive(tag)]", "#[derive(tag, cases)]"),
            codes::MACRO_STAGE,
        ),
        (src.replace("-> S { x }", "-> S { s }"), codes::MACRO_STAGE),
        (src.replace("-> S { x }", "-> S { true }"), codes::MISMATCH),
    ] {
        let (resolved, checked) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{source}\n{}", resolved.render());
        assert!(
            checked
                .files
                .iter()
                .flat_map(|f| &f.diags)
                .any(|d| d.code == expected),
            "{source}\n{}",
            checked.render(&resolved)
        );
    }
}

const FIELD_COUNTS: &str = include_str!("field-counts.prvb");

#[test]
fn declaring_observations_are_checked_before_a_derive() {
    let definition = FIELD_COUNTS.split("// file: app").next().unwrap();
    // Enum is now a supported view. Check the repaired operand as
    // well as the precise diagnostic for using a struct's field list.
    let valid = definition
        .replace("Struct", "Enum")
        .replace("fields", "variants");
    let (resolved, checked) = after_prefix(PackageSource::from_example(&valid));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    // Match the precise operand diagnostic with no installed client.
    // The compiler must still reject an unsupported descriptor before
    // publishing the method.
    for (source, code, location, reason) in [
        (
            definition.replace("fields", "variants"),
            codes::NO_MEMBER,
            "3:41",
            "has no field `variants`",
        ),
        (
            definition.replace("len()", "len(0u32)"),
            codes::WRONG_COUNT,
            "3:51",
            "`len` takes 0 arguments",
        ),
        (
            definition.replace("usize", "u32"),
            codes::MISMATCH,
            "3:37",
            "expected `u32`, found `usize`",
        ),
        (
            definition.replace("Struct", "Enum"),
            codes::NO_MEMBER,
            "3:41",
            "`Enum<S>` has no field `fields`",
        ),
        (
            definition.replace("s.fields.len()", "true"),
            codes::MISMATCH,
            "3:39",
            "expected `usize`, found `bool`",
        ),
    ] {
        let (resolved, checked) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{source}\n{}", resolved.render());
        let rendered = checked.render(&resolved);
        let errors: Vec<_> = checked
            .files
            .iter()
            .flat_map(|f| &f.diags)
            .filter(|d| !d.code.is_warning())
            .map(|d| d.code)
            .collect();
        assert_eq!(errors, [code], "{source}\n{rendered}");
        assert!(
            rendered.contains(reason) && rendered.contains(&format!("dep/lib.prvb:{location}\n")),
            "{source}\n{rendered}"
        );
    }
}

const DECLARING_CHAIN: &str = r#"use std::macros::{Impl, Struct};
macro fn answer<S>(s: Struct<S>) -> Impl<S> {
    `impl S { pub fn value(&self) -> u32 { seed() } }`
}
macro fn source<S>(s: Struct<S>) -> Impl<S> {
    `impl S { pub fn read(&self) -> u32 { 43u32 } }`
}
#[derive(answer)] struct A {}
#[derive(source)] struct B {}
fn seed() -> u32 { good() }
fn good() -> u32 { 42u32 }
fn later() -> u32 { edge(B {}) }
fn edge(b: B) -> u32 { b.read() }
fn caller(a: A) -> u32 { a.value() }
"#;

#[test]
fn declaring_closure_rejects_a_new_path_to_an_unchanged_reader() {
    use proverb_types::{check_for_export, typed_out};
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    let path = DECLARING_CHAIN.replace("{ good() }", "{ later() }");
    for resident in [false, true] {
        let mut memory = Memory(Default::default(), resident.then(Default::default));
        for (source, ok) in [
            (DECLARING_CHAIN.to_owned(), true),
            (path.clone(), false),
            (path.replace("{ b.read() }", "{ 41u32 }"), true),
            (path.clone(), false),
            (DECLARING_CHAIN.to_owned(), true),
            (
                DECLARING_CHAIN.replace("{ good() }", "{ edge(B {}) }"),
                false,
            ),
            (DECLARING_CHAIN.to_owned(), true),
        ] {
            let sources = PackageSource::from_example(&source);
            let parsed = parse_all(&sources, 1);
            let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
            assert_eq!(resolved.errors(), 0, "{}", resolved.render());
            let (warm, reuse) =
                check_for_export(types, &resolved, 2, target, Some((&memory, false)));
            let (fresh, _) = check_for_export(types, &resolved, 1, target, None);
            assert_eq!(warm.render(&resolved), fresh.render(&resolved), "{source}");
            assert_eq!(
                fresh.errors(),
                usize::from(!ok),
                "{source}\n{}",
                fresh.render(&resolved)
            );
            if !ok {
                assert!(
                    fresh
                        .render(&resolved)
                        .contains("depends on a generated method")
                );
            }
            let trees = typed_out::into_trees(&resolved, warm);
            assert_eq!(trees, typed_out::into_trees(&resolved, fresh), "{source}");
            assert_eq!(!trees.is_empty(), ok, "{source}");
            if resident {
                memory.1 = reuse.resident;
            }
        }
    }
}

#[test]
fn declaring_closure_follows_the_receiver_package_of_imported_templates() {
    let src = r#"// file: dep/lib.prvb
use std::macros::{Impl, Struct};
pub macro fn source<S>(s: Struct<S>) -> Impl<S> {
    `impl S { pub fn read(&self) -> u32 { 43u32 } }`
}
#[derive(source)] pub struct Imported {}
// file: app/main.prvb
use dep::{source, Imported};
use std::macros::{Impl, Struct};
macro fn answer<S>(s: Struct<S>) -> Impl<S> {
    `impl S { pub fn value(&self) -> u32 { seed() } }`
}
#[derive(answer)] struct A {}
#[derive(source)] struct B {}
fn seed() -> u32 { let b = Imported {}; b.read() }
"#;
    for (source, ok) in [
        (src.to_owned(), true),
        (src.replace("= Imported {}", "= B {}"), false),
    ] {
        let (resolved, checked) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let (_, types) = prefix();
        let (export, _) = proverb_types::check_for_export(
            types,
            &resolved,
            2,
            proverb_target::Target::host(),
            None,
        );
        assert_eq!(
            checked.render(&resolved),
            export.render(&resolved),
            "{source}"
        );
        assert_eq!(
            checked.errors() == 0,
            ok,
            "{source}\n{}",
            checked.render(&resolved)
        );
        if !ok {
            assert!(
                checked
                    .render(&resolved)
                    .contains("depends on a generated method")
            );
        }
    }
}

fn live_module(text: &str) -> proverb_resolve::Inputs {
    use proverb_resolve::organization::{FileInput, ModuleInput};
    use proverb_resolve::{CrateEdges, Inputs, Vis};
    let mut inputs = Inputs::default();
    let file = FileInput {
        path: "lib.prvb".into(),
        text: text.into(),
        parsed: proverb_syntax::parse_module(text),
        module: ModuleInput {
            logical_path: vec![],
            physical_path: "lib.prvb".into(),
            visibility: Vis::Public,
            declared_in: None,
            block: None,
        },
    };
    inputs.push("root".into(), vec![std::sync::Arc::new(file)].into());
    inputs.edges.push(CrateEdges {
        library: true,
        ..Default::default()
    });
    inputs
}

#[test]
fn live_closed_macro_repairs_clear_signature_errors_of_the_same_width() {
    use proverb_types::{check_for_export, typed_out};
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    for (original, good, bad) in [
        (
            "use std::macros::Pat;
          macro fn first() -> Pat<bool> { `true` }
          fn choose(x: bool) -> u32 { match x { first!() => 43u32, false => 17u32, } }
          fn spare() -> u32 { 1u32 }",
            "true",
            "1u32",
        ),
        (
            "use std::macros::Type;
          macro fn word() -> Type { `bool` }
          fn choose(x: word!()) -> bool { x }
          fn spare() -> u32 { 1u32 }",
            "bool",
            "&u32",
        ),
    ] {
        let mut session = proverb_resolve::ResolutionSession::default();
        let mut memory = Memory(Default::default(), Some(Default::default()));
        let invalid = original.replace(&format!("`{good}`"), &format!("`{bad}`"));
        assert_eq!(original.len(), invalid.len());
        let leaf = original.replace("1u32", "2u32");
        for (src, ok) in [
            (original, true),
            (invalid.as_str(), false),
            (original, true),
            (leaf.as_str(), true),
        ] {
            let (resolved, _) = session.resolve(std, live_module(src), 1);
            assert_eq!(resolved.errors(), 0, "{}", resolved.render());
            memory.1.as_mut().unwrap().advance(&resolved, 2, |_| false);
            let (warm, reuse) =
                check_for_export(types, &resolved, 1, target, Some((&memory, false)));
            let (fresh, _) = check_for_export(types, &resolved, 1, target, None);
            assert_eq!(warm.render(&resolved), fresh.render(&resolved), "{src}");
            assert_eq!(warm.errors() == 0, ok, "{src}\n{}", warm.render(&resolved));
            assert_eq!(
                typed_out::into_trees(&resolved, warm),
                typed_out::into_trees(&resolved, fresh),
                "{src}"
            );
            if src == leaf {
                assert_eq!(reuse.signatures.recomputed, 0);
            }
            memory.1 = reuse.resident;
        }
    }
}

const GENERATED_HEADERS: &str = include_str!("../../testkit/tests/source-runs/macro-module.prvb");

#[test]
fn module_headers_live_names_and_templates_follow_the_current_batch() {
    use proverb_types::{check_for_export, typed_out};
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    let mut session = proverb_resolve::ResolutionSession::default();
    let mut memory = Memory(Default::default(), Some(Default::default()));
    let src = format!("{GENERATED_HEADERS}\nfn spare() -> u32 {{ 1u32 }}");
    let changed = src
        .replace("AView", "ACopy")
        .replace("\"View\"", "\"Copy\"");
    let renamed = changed.replace("Tag", "New");
    let leaf = src.replace("1u32", "7u32");
    for program in [&src, &leaf, &changed, &renamed, &src] {
        let (resolved, _) = session.resolve(std, live_module(program), 1);
        assert_eq!(resolved.errors(), 0, "{program}\n{}", resolved.render());
        memory.1.as_mut().unwrap().advance(&resolved, 2, |_| false);
        let (warm, reuse) = check_for_export(types, &resolved, 2, target, Some((&memory, false)));
        assert_eq!(warm.errors(), 0, "{program}\n{}", warm.render(&resolved));
        let mut inputs = live_module(program);
        session.address(&mut inputs);
        let other = inputs.resolve(Some(std), 1);
        let (fresh, _) = check_for_export(types, &other, 1, target, None);
        assert_eq!(fresh.errors(), 0, "{}", fresh.render(&other));
        // number_as preserves item slots across a rename. An independent
        // resolution allocates them in source order. Compare every tree
        // including node addresses, independent of that permutation.
        let mut got = typed_out::into_trees(&resolved, warm);
        let mut expected = typed_out::into_trees(&other, fresh);
        for trees in [&mut got, &mut expected] {
            trees.sort_by_key(|(file, t)| (*file, t.as_ref().unwrap().node.0));
        }
        assert_eq!(got, expected, "{program}");
        if program == &leaf {
            let saved = reuse.resident.as_ref().unwrap();
            assert!(saved.sparse);
            assert_eq!(saved.visited, 1);
        }
        memory.1 = reuse.resident;
    }
    for bad in [
        src.replace("#[derive(view)]", ""),
        src.replace("tag!(\"Tag\");", ""),
        src.replace("\"View\"", "\"Copy\""),
    ] {
        let (resolved, _) = session.resolve(std, live_module(&bad), 1);
        assert_ne!(resolved.errors(), 0, "{bad}");
    }
}

#[test]
fn module_headers_in_a_dependency_are_available_to_a_written_client() {
    let src = r#"// file: dep/lib.prvb
use std::macros::{Struct, concat};
pub macro fn view<S>(s: Struct<S>) -> Struct {
    `pub struct $(concat(s.name, "View")) {}`
}
#[derive(view)] pub struct A {}
// file: app/lib.prvb
use dep::AView;
fn make() -> AView { AView {} }
"#;
    let (resolved, checked) = after_prefix(PackageSource::from_example(src));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let hidden = src.replace("pub struct $", "struct $");
    let (std, _) = prefix();
    let input = PackageSource::from_example(&hidden);
    let parsed = parse_all(&input, 1);
    let gone = proverb_resolve::resolve_beside(std, input, parsed, 1);
    assert_ne!(gone.errors(), 0);
}

#[test]
fn module_headers_reject_a_declaring_read_even_when_callees_are_unchanged() {
    let source = r#"use std::macros::{Name, Struct, Impl};
macro fn record(name: Name) -> Struct { `struct $name {}` }
record!("Made");
struct Real {}
macro fn answer<S>(s: Struct<S>) -> Impl<S> {
    `impl S { pub fn value(&self) -> u32 { seed() } }`
}
#[derive(answer)] struct Receiver {}
fn seed() -> u32 { let p = Real {}; 43u32 }
fn caller(a: Receiver) -> u32 { a.value() }
fn unrelated() -> u32 { let q = Made {}; 1u32 }
"#;
    check_early_reads(source);
}

#[test]
fn module_template_helpers_stay_in_the_declaring_closure() {
    // No generated method exists here. An unused quote still checks
    // its complete local call graph and can become invalid on an edit.
    let source = r#"use std::macros::{Name, Struct, Fn};
macro fn record(name: Name) -> Struct { `struct $name {}` }
record!("Made");
struct Real {}
macro fn make(n: Name) -> Fn { `pub fn $n() -> u32 { seed() }` }
pub fn seed() -> u32 { nested() }
fn nested() -> u32 { let p = Real {}; 43u32 }
fn unrelated() -> u32 { let q = Made {}; 1u32 }
"#;
    check_early_reads(source);
    check_early_reads(&format!("{source}make!(\"go\");"));
}

fn check_early_reads(source: &str) {
    use proverb_types::{check_for_export, typed_out};
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    let mut memory = Memory(Default::default(), Some(Default::default()));
    let mut session = proverb_resolve::ResolutionSession::default();
    let bad = source.replace("p = Real", "p = Made");
    let indirect =
        source.replace("let p = Real {};", "let p = read();") + "fn read() -> Made { Made {} }";
    for (program, ok) in [
        (source, true),
        (bad.as_str(), false),
        (source, true),
        (indirect.as_str(), false),
        (source, true),
    ] {
        let (resolved, _) = session.resolve(std, live_module(program), 1);
        assert_eq!(resolved.errors(), 0, "{program}\n{}", resolved.render());
        memory.1.as_mut().unwrap().advance(&resolved, 2, |_| false);
        let (warm, reuse) = check_for_export(types, &resolved, 1, target, Some((&memory, false)));
        let (fresh, _) = check_for_export(types, &resolved, 2, target, None);
        assert_eq!(warm.render(&resolved), fresh.render(&resolved), "{program}");
        assert_eq!(
            warm.errors() == 0,
            ok,
            "{program}\n{}",
            warm.render(&resolved)
        );
        if !ok {
            assert!(
                warm.render(&resolved)
                    .contains("depends on a generated name"),
                "{}",
                warm.render(&resolved)
            );
        }
        assert_eq!(
            typed_out::into_trees(&resolved, warm),
            typed_out::into_trees(&resolved, fresh)
        );
        memory.1 = reuse.resident;
    }
}

#[test]
fn module_groups_recheck_consumers_after_an_enum_edit() {
    use proverb_types::{check_for_export, typed_out};
    let source = include_str!("../../testkit/tests/source-runs/macro-items.prvb");
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    let mut memory = Memory(Default::default(), Some(Default::default()));
    let mut session = proverb_resolve::ResolutionSession::default();
    let reordered = source.replace("Good, Bad", "Bad, Good");
    let added = reordered.replace("Bad, Good", "Bad, Good, Pending");
    let fixed = added.replace(
        "MessageState::Bad =>",
        "MessageState::Pending => 44u32, MessageState::Bad =>",
    );
    for (program, ok) in [
        (source, true),
        (reordered.as_str(), true),
        (added.as_str(), false),
        (fixed.as_str(), true),
        (source, true),
    ] {
        let (resolved, _) = session.resolve(std, live_module(program), 2);
        assert_eq!(resolved.errors(), 0, "{program}\n{}", resolved.render());
        memory.1.as_mut().unwrap().advance(&resolved, 2, |_| false);
        let (warm, reuse) = check_for_export(types, &resolved, 2, target, Some((&memory, false)));
        let (fresh, _) = check_for_export(types, &resolved, 1, target, None);
        assert_eq!(warm.render(&resolved), fresh.render(&resolved), "{program}");
        assert_eq!(
            warm.errors() == 0,
            ok,
            "{program}\n{}",
            warm.render(&resolved)
        );
        if ok {
            assert_eq!(
                typed_out::into_trees(&resolved, warm),
                typed_out::into_trees(&resolved, fresh),
                "{program}"
            );
        }
        memory.1 = reuse.resident;
    }
}

#[test]
fn module_functions_forward_type_arguments_even_when_not_inferred() {
    let source = include_str!("../../testkit/tests/source-runs/macro-function-generic.prvb");
    let (start, rest) = source.split_once("fn tagged").unwrap();
    let (target, end) = rest.split_once("forward!(").unwrap();
    let packages = format!(
        "// file: dep/lib.prvb\npub fn tagged{target}\n// file: app/lib.prvb\n{start}use dep::tagged as input;\nfn tagged(x: bool) -> bool {{ x }}\nforward!({end}"
    ).replace(", tagged);", ", input);");
    for (program, valid) in [
        (source.to_owned(), true),
        (packages.clone(), true),
        (packages.replace("tag<bool, u32>", "tag<u32, bool>"), false),
    ] {
        let (r, c) = after_prefix(PackageSource::from_example(&program));
        assert_eq!(r.errors(), 0, "{program}\n{}", r.render());
        assert_eq!(c.errors() == 0, valid, "{program}\n{}", c.render(&r));
    }
}

#[test]
fn module_functions_require_the_original_bound_even_with_a_local_namesake() {
    let src = include_str!("../../testkit/tests/source-runs/macro-function-bound.prvb");
    let (start, rest) = src.split_once("pub trait Read").unwrap();
    let (api, app) = rest.split_once("struct Counter").unwrap();
    let files = format!(
        r#"// file: dep/lib.prvb
pub trait Read{api}
// file: app/lib.prvb
{start}
use dep::score;
use dep::Read as Original;
trait Read {{ fn read(&self) -> u32; }}
struct Counter{app}"#
    );
    let check = |source: &str, ok: bool| {
        let (r, c) = after_prefix(PackageSource::from_example(source));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let msg = c.render(&r);
        assert_eq!(c.errors() == 0, ok, "{source}\n{msg}");
        msg
    };
    check(src, true);
    check(&files.replace("impl Read", "impl Original"), true);
    let missing = check(&files, false);
    assert!(
        missing.contains("fresh(&counter") && missing.contains("Read"),
        "{missing}"
    );
}

#[test]
fn module_functions_rebind_the_same_spelling_after_a_bound_import_edit() {
    use proverb_resolve::{CrateEdges, PackageId};
    use proverb_types::{check_for_export, typed_out};
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    let mut session = proverb_resolve::ResolutionSession::default();
    let mut memory = Memory(Default::default(), Some(Default::default()));
    let api = r#"pub trait East { fn read(&self) -> u32; }
pub trait West { fn read(&self) -> u32; }"#;
    let provider = r#"use api::East as Read;
pub fn score<T: Read>(x: &T) -> u32 { x.read() }
"#;
    let app = r#"use std::macros::{Fn, Name};
use provider::score;
use api::East;
trait Read { fn read(&self) -> u32; }
struct Counter { n: u32 }
impl East for Counter { fn read(&self) -> u32 { self.n } }
macro fn forward(name: Name, f: Fn) -> Fn {
    `fn $name $(f.signature) { $f($(f.arguments)) }`
}
forward!("fresh", score);
fn report() -> u32 { let counter = Counter { n: 43u32 }; fresh(&counter) }
"#;
    let other = provider.replace("East", "West");
    let repaired = app.replace("East", "West");
    for (input, client, ok) in [
        (provider, app, true),
        (other.as_str(), app, false),
        (other.as_str(), repaired.as_str(), true),
        (provider, repaired.as_str(), false),
        (provider, app, true),
    ] {
        let mut inputs = live_module(api);
        inputs.crates[0].name = "api".into();
        for (i, (name, text)) in [("provider", input), ("app", client)]
            .into_iter()
            .enumerate()
        {
            inputs.push(name.into(), live_module(text).files);
            inputs.edges.push(CrateEdges {
                library: true,
                aliases: [
                    ("api".into(), (PackageId(0), true)),
                    ("provider".into(), (PackageId(1), true)),
                ]
                .into_iter()
                .take(i + 1)
                .collect(),
            });
        }
        let (r, _) = session.resolve(std, inputs, 2);
        assert_eq!(r.errors(), 0, "{}", r.render());
        memory.1.as_mut().unwrap().advance(&r, 2, |_| false);
        let (warm, reuse) = check_for_export(types, &r, 2, target, Some((&memory, false)));
        let (fresh, _) = check_for_export(types, &r, 1, target, None);
        assert_eq!(warm.render(&r), fresh.render(&r), "{input}\n{client}");
        assert_eq!(warm.errors() == 0, ok, "{}", warm.render(&r));
        if ok {
            assert_eq!(
                typed_out::into_trees(&r, warm),
                typed_out::into_trees(&r, fresh)
            );
        } else {
            assert!(
                warm.render(&r).contains("fresh(&counter"),
                "{}",
                warm.render(&r)
            );
        }
        memory.1 = reuse.resident;
    }
}

#[test]
fn module_functions_keep_unrelated_bodies_across_generator_edits() {
    use proverb_types::{check_for_export, typed_out};
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    let mut session = proverb_resolve::ResolutionSession::default();
    let mut memory = Memory(Default::default(), Some(Default::default()));
    let mut source = r#"use std::macros::{Name, Fn};
fn note(_text: &str) {}
macro fn traced(name: Name, f: Fn) -> Fn {
    `fn $name $(f.signature) { note($(f.name)); $f($(f.arguments)) }`
}
fn first(x: u32) -> u32 { x }
fn second(x: u32) -> u32 { x | 1u32 }
traced!("read", first);
fn caller() -> u32 { read(2u32) }
"#
    .to_owned();
    for n in 0..40 {
        source.push_str(&format!("fn spare{n}() -> u32 {{ {n}u32 }}\n"));
    }
    let renamed = source.replace("read", "observe");
    let formal = source.replace("first(x: u32) -> u32 { x }", "first(y: u32) -> u32 { y }");
    let signature = source
        .replace("first(x: u32)", "first(x: u32, more: bool)")
        .replace("read(2u32)", "read(2u32, true)");
    let switched = source.replace(", first);", ", second);");
    let broken = source.replace("_text: &str", "_text: u32");
    for (label, program, ok, bounded) in [
        ("initial", &source, true, false),
        ("formal", &formal, true, true),
        ("signature", &signature, true, true),
        ("restore", &source, true, true),
        ("name", &renamed, true, true),
        ("name restored", &source, true, true),
        ("target", &switched, true, true),
        ("bad helper", &broken, false, false),
        ("repaired", &source, true, false),
    ] {
        let (resolved, _) = session.resolve(std, live_module(program), 1);
        assert_eq!(resolved.errors(), 0, "{label}\n{}", resolved.render());
        memory.1.as_mut().unwrap().advance(&resolved, 2, |_| false);
        let (warm, reuse) = check_for_export(types, &resolved, 1, target, Some((&memory, false)));
        let (fresh, _) = check_for_export(types, &resolved, 2, target, None);
        assert_eq!(warm.render(&resolved), fresh.render(&resolved), "{label}");
        assert_eq!(
            warm.errors() == 0,
            ok,
            "{label}\n{}",
            warm.render(&resolved)
        );
        assert_eq!(
            typed_out::into_trees(&resolved, warm),
            typed_out::into_trees(&resolved, fresh),
            "{label}"
        );
        if bounded {
            let saved = reuse.resident.as_ref().unwrap();
            eprintln!(
                "generator {label}: sparse {} visits {}",
                saved.sparse, saved.visited
            );
            assert!(
                saved.sparse && saved.visited <= 4,
                "{label}: {} visits",
                saved.visited
            );
        }
        memory.1 = reuse.resident;
    }
}

#[test]
fn module_functions_forward_parameter_modes_and_check_callers() {
    let src = include_str!("../../testkit/tests/source-runs/macro-function-modes.prvb");
    for (program, valid) in [
        (src.to_owned(), true),
        (src.replace("&mut a", "&a"), false),
        (src.replace("view(&a)", "view(a)"), false),
        (src.replace("&b, 2u32", "b, 2u32"), false),
    ] {
        let (r, c) = after_prefix(PackageSource::from_example(&program));
        assert_eq!(r.errors(), 0, "{program}\n{}", r.render());
        assert_eq!(c.errors() == 0, valid, "{program}\n{}", c.render(&r));
    }
}

#[test]
fn module_functions_forward_opaque_results_and_validate_helpers() {
    let src = include_str!("../../testkit/tests/source-runs/macro-function-input.prvb");
    let (defs, _) = src.split_once("fn main()").unwrap();
    let check = |s: &str, ok: bool| {
        let (r, c) = after_prefix(PackageSource::from_example(s));
        assert_eq!(r.errors(), 0, "{}", r.render());
        assert_eq!(c.errors() == 0, ok, "{s}\n{}", c.render(&r));
    };
    check(src, true);
    check(defs, true);
    check(&defs.replace("$f($(f.arguments))", "false"), false);
    check(&defs.replace("_name: &str", "_name: u32"), false);
    check(
        &src.replace("fresh(value(), true)", "fresh(value(), 4u32)"),
        false,
    );
    let (lib, app) = src.split_once("fn main()").unwrap();
    let source = format!(
        "// file: dep/lib.prvb\n{}\n// file: app/lib.prvb\nuse dep::{{forward,again,traced}};\nfn note(_x:u32) {{}}\nfn main(){app}",
        lib.replace("macro fn", "pub macro fn")
    );
    check(&source, true);
}

#[test]
fn module_functions_check_count_types_even_without_callers() {
    let src = include_str!("../../testkit/tests/source-runs/macro-function-count.prvb");
    for source in [
        src.to_owned(),
        src.replace(" { $n }", " { $(f.params.len()) }"),
    ] {
        let (r, c) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(r.errors(), 0, "{}", r.render());
        assert_eq!(c.errors(), 0, "{}", c.render(&r));
        let definition = source.split_once("fn both(").unwrap().0;
        for wrong in ["u32", "bool"] {
            let invalid = definition.replace("-> usize", &format!("-> {wrong}"));
            let (r, c) = after_prefix(PackageSource::from_example(&invalid));
            let message = c.render(&r);
            assert_eq!(r.errors(), 0, "{}", r.render());
            assert_eq!(c.errors(), 1, "{message}");
            assert!(
                message.contains("P0200") && message.contains("usize") && message.contains(wrong),
                "{message}"
            );
        }
    }
}

#[test]
fn module_functions_check_parameter_arms_without_a_selected_parameter() {
    let source = include_str!("../../testkit/tests/source-runs/macro-function-ordered.prvb");
    let (definition, client) = source.split_once("fn write(").unwrap();
    let imported = format!(
        "// file: dep/lib.prvb\n{}\n// file: app/lib.prvb\nuse dep::by_mode;\nfn note(_flag: bool) {{}}\nfn write({client}",
        definition.replace("macro fn", "pub macro fn")
    );
    for program in [source, definition, &imported] {
        let (r, c) = after_prefix(PackageSource::from_example(program));
        assert_eq!(r.errors(), 0, "{}", r.render());
        assert_eq!(c.errors(), 0, "{}", c.render(&r));
    }
    let bad = definition.replace("note(\"mut\")", "note(false)");
    for program in [
        bad.clone(),
        format!("{bad}fn seed() -> u32 {{ 41u32 }}\nby_mode!(\"unused\", seed);"),
        bad.replace("Mode::Value", "_"),
    ] {
        let (r, c) = after_prefix(PackageSource::from_example(&program));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let message = c.render(&r);
        // A boolean literal is both the wrong type and the wrong
        // argument mode for a parameter taking a shared string.
        assert_eq!(c.errors(), 2, "{message}");
        for code in ["P0200", "P0202"] {
            assert_eq!(message.matches(code).count(), 1, "{message}");
        }
        assert!(
            message.contains("false") && message.contains("str"),
            "{message}"
        );
    }
}

#[test]
fn module_functions_check_the_success_template_in_a_fallible_generator() {
    let source = include_str!("../../testkit/tests/source-runs/macro-function-result.prvb");
    let (resolved, checked) = after_prefix(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    // Checking the success branch cannot depend on a successful invocation.
    let unused = source.split("fn one").next().unwrap().replace(
        "$(f.signature) { $f($(f.arguments)) }",
        "() -> u32 { false }",
    );
    let (resolved, checked) = after_prefix(PackageSource::from_example(&unused));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let message = checked.render(&resolved);
    assert_eq!(checked.errors(), 1, "{message}");
    assert!(
        message.contains("P0200") && message.contains("bool") && message.contains("u32"),
        "{message}"
    );
}

#[test]
fn module_functions_report_a_bad_quote_once_across_uses_and_imports() {
    let source = r#"// file: dep/lib.prvb
use std::macros::{Name, Fn};
pub macro fn make(n: Name, f: Fn) -> Fn {
    `fn $n() -> u32 { false }`
}
// file: app/lib.prvb
use dep::make as imported;
fn original() -> bool { false }
imported!("first", original);
imported!("second", original);
fn independent() -> u32 { false }
fn call() -> bool { second() }
"#;
    for (program, count) in [
        (source.to_owned(), 3),
        (source.replace("u32 { false }`", "u32 { 42u32 }`"), 2),
    ] {
        let (r, c) = after_prefix(PackageSource::from_example(&program));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let message = c.render(&r);
        assert_eq!(c.errors(), count, "{message}");
        assert_eq!(message.matches("error[P0200]").count(), count, "{message}");
        assert_eq!(message.contains("fn $n()"), count == 3, "{message}");
        assert!(message.contains("fn independent()"), "{message}");
        assert!(message.contains("fn call()"), "{message}");
        assert!(!message.contains("imported!("), "{message}");
    }
}

#[test]
fn module_functions_report_both_bad_originals_with_identical_bodies() {
    let source = r#"use std::macros::{Name, Fn, Error};
macro fn first(n: Name, f: Fn) -> Fn { `fn $n() -> u32 { false }` }
macro fn second(n: Name, f: Fn, skip: bool) -> Result<Fn, Error> {
    let output: Fn = `fn $n() -> u32 { false }`;
    if skip { return Err(Error::at(f, "refused")); }
    Ok(output)
}
fn base() -> u32 { 42u32 }
first!("a", base);
second!("b", base, false);
"#;
    let (r, c) = after_prefix(PackageSource::from_example(source));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let message = c.render(&r);
    assert_eq!(c.errors(), 2, "{message}");
    assert!(message.contains("macro fn first("), "{message}");
    assert!(message.contains("let output: Fn"), "{message}");
}

#[test]
fn module_functions_are_checked_even_when_unused() {
    for result in ["Fn", "Items"] {
        let text = format!(
            "use std::macros::{{{result}, Name}}; macro fn value(n: Name) -> {result} {{ `fn $n() -> u32 {{ true }}` }}"
        );
        let (resolved, checked) = after_prefix(PackageSource::from_example(&text));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        assert_ne!(checked.errors(), 0, "{text}");
        let diagnostics = checked.render(&resolved);
        assert!(
            diagnostics.contains("bool") && diagnostics.contains("u32"),
            "{diagnostics}"
        );
    }
}

#[test]
fn module_functions_replay_body_edits_across_packages() {
    use proverb_types::{check_for_export, typed_out};
    let src = r#"use std::macros::{Fn, Name};
pub macro fn value(n: Name) -> Fn { `pub fn $n() -> u32 { 43u32 }` }
value!("answer");
"#;
    let client = live_module("use dep::answer; fn read() -> u32 { answer() }");
    let target = proverb_target::Target::host();
    let (std, types) = prefix();
    let mut session = proverb_resolve::ResolutionSession::default();
    let mut memory = Memory(Default::default(), Some(Default::default()));
    let changed = src.replace("43u32", "44u32");
    let invalid = src.replace("43u32", "false");
    let mut previous = None;
    for (text, ok) in [
        (src, true),
        (changed.as_str(), true),
        (invalid.as_str(), false),
        (src, true),
    ] {
        let mut inputs = live_module(text);
        inputs.crates[0].name = "dep".into();
        inputs.push("app".into(), client.files.clone());
        inputs.edges.push(proverb_resolve::CrateEdges {
            library: true,
            aliases: [("dep".into(), (proverb_resolve::PackageId(0), true))].into(),
        });
        let (r, _) = session.resolve(std, inputs, 1);
        assert_eq!(r.errors(), 0, "{}", r.render());
        memory.1.as_mut().unwrap().advance(&r, 2, |_| false);
        let (warm, reuse) = check_for_export(types, &r, 2, target, Some((&memory, false)));
        let (fresh, _) = check_for_export(types, &r, 1, target, None);
        assert_eq!(warm.render(&r), fresh.render(&r));
        assert_eq!(warm.errors(), usize::from(!ok), "{}", warm.render(&r));
        if ok {
            let got = typed_out::into_trees(&r, warm);
            assert_eq!(got, typed_out::into_trees(&r, fresh));
            assert_eq!(got.len(), 2);
            if let Some(before) = previous.replace(got.clone()) {
                assert_ne!(
                    got, before,
                    "a generated function retained its previous body"
                );
            }
        }
        memory.1 = reuse.resident;
    }
}

#[test]
fn module_functions_do_not_reuse_the_written_proof_policy() {
    use proverb_types::{check_for_export, typed_out};
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    let mut session = proverb_resolve::ResolutionSession::default();
    let mut memory = Memory(Default::default(), Some(Default::default()));
    let library = r#"use std::macros::{Fn, Name};
macro fn value(n: Name) -> Fn { `fn $n() -> u32 { 43u32 }` }
"#;
    let mut spelling = String::new();
    let mut keys = vec![];
    for generated in [true, false, true] {
        let suffix = if generated {
            r#"value!("answer");"#
        } else {
            &spelling
        };
        let (r, _) = session.resolve(std, live_module(&format!("{library}{suffix}")), 1);
        assert_eq!(r.errors(), 0, "{}", r.render());
        let file_id = proverb_resolve::FileId(r.world.files.len() as u32 - 1);
        let file = r.world.file(file_id);
        let decl = file
            .parsed
            .tree
            .root()
            .child(proverb_syntax::Kind::FnItem)
            .unwrap();
        let body = decl.text(&file.text);
        if spelling.is_empty() {
            spelling = body.to_owned();
        }
        assert_eq!(body, spelling);
        memory.1.as_mut().unwrap().advance(&r, 2, |_| false);
        let (warm, reuse) = check_for_export(types, &r, 2, target, Some((&memory, false)));
        assert_eq!(warm.errors(), 0, "{}", warm.render(&r));
        keys.push(warm.current(&r).unwrap().content(file_id, decl));
        let (fresh, _) = check_for_export(types, &r, 1, target, None);
        let got = typed_out::into_trees(&r, warm);
        assert_eq!(got, typed_out::into_trees(&r, fresh));
        assert_eq!(got.len(), 1);
        let proverb_typed::DeclKind::Fn(f) = &got[0].1.as_ref().unwrap().kind else {
            panic!("expected a function")
        };
        assert_eq!(f.attrs.module_output, generated);
        memory.1 = reuse.resident;
    }
    assert_ne!(keys[0], keys[1], "same spelling, different proof policy");
    assert_eq!(keys[0], keys[2], "the original policy is reusable");
}

#[test]
fn module_functions_reuse_only_the_closed_template() {
    use proverb_types::{check_for_export, check_with_prefix, typed_out};
    let mut src = r#"use std::macros::{Name, Fn};
macro fn choose(n: Name) -> Fn {
    `fn $n(c: bool, a: u32, b: u32) -> u32 { if c { a } else { b } }`
}
fn written(c: bool, a: u32, b: u32) -> u32 { if c { a } else { b } }
fn read() -> u32 { choose_15(true, 1u32, 2u32) }
"#
    .to_owned();
    for i in 0..32 {
        src.push_str(&format!("choose!(\"choose_{i}\");\n"));
    }
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    let mut session = proverb_resolve::ResolutionSession::default();
    for text in [
        &src,
        &src.replace("if c { a } else { b }", "if c { b } else { a }"),
    ] {
        let (r, _) = session.resolve(std, live_module(text), 2);
        assert_eq!(r.errors(), 0, "{}", r.render());
        let (actual, reuse) = check_for_export(types, &r, 4, target, None);
        assert_eq!(actual.errors(), 0, "{}", actual.render(&r));
        assert_eq!(reuse.macros.placed_functions, 32);
        let reference = check_with_prefix(types, &r, 1, true, target);
        assert_eq!(reference.errors(), 0, "{}", reference.render(&r));
        assert_eq!(
            typed_out::into_trees(&r, actual),
            typed_out::emit_all(&r, &reference)
        );
    }
}

#[test]
fn module_fields_reject_stale_payloads_and_field_types() {
    use proverb_types::{check_for_export, typed_out};
    let source = include_str!("../../testkit/tests/source-runs/macro-fields.prvb");
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    let mut session = proverb_resolve::ResolutionSession::default();
    let mut memory = Memory(Default::default(), Some(Default::default()));
    let field = source.replace("key: u32", "key: u64");
    let payload = source.replace("Data(u32, bool)", "Data(bool, bool)");
    let pair = source.replace("Pair\"))(u32, bool)", "Pair\"))(u32, u32)");
    for (text, ok) in [
        (source, true),
        (field.as_str(), false),
        (source, true),
        (payload.as_str(), false),
        (pair.as_str(), false),
        (source, true),
    ] {
        assert_eq!(source == text, ok, "invalid control");
        let (r, _) = session.resolve(std, live_module(text), 2);
        assert_eq!(r.errors(), 0, "{}", r.render());
        memory.1.as_mut().unwrap().advance(&r, 2, |_| false);
        let (actual, reuse) = check_for_export(types, &r, 2, target, Some((&memory, false)));
        let (fresh, _) = check_for_export(types, &r, 1, target, None);
        assert_eq!(actual.render(&r), fresh.render(&r));
        assert_eq!(actual.errors() == 0, ok, "{text}\n{}", actual.render(&r));
        if ok {
            assert_eq!(
                typed_out::into_trees(&r, actual),
                typed_out::into_trees(&r, fresh)
            );
        }
        memory.1 = reuse.resident;
    }
}

#[test]
fn module_fragments_recheck_field_and_payload_edits_across_packages() {
    use proverb_types::{check_for_export, typed_out};
    let source = include_str!("../../testkit/tests/source-runs/macro-fragments.prvb");
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    let mut session = proverb_resolve::ResolutionSession::default();
    let mut memory = Memory(Default::default(), Some(Default::default()));
    let field = source.replace("key: u32", "key: u64");
    let payload = source.replace("Data(u32, bool)", "Data(bool, bool)");
    let body = source.replace("-> u32 { n }", "-> u32 { 41u32 }");
    let client = live_module(
        "use dep::{Packet, PacketState, PacketId}; fn read(t: Packet) -> PacketState { PacketState::Data(PacketId(t.key), true) }",
    );
    for (text, ok) in [
        (source, true),
        (field.as_str(), false),
        (source, true),
        (payload.as_str(), false),
        (body.as_str(), true),
        (source, true),
    ] {
        let mut inputs = live_module(text.split("fn main()").next().unwrap());
        inputs.crates[0].name = "dep".into();
        inputs.push("app".into(), client.files.clone());
        inputs.edges.push(proverb_resolve::CrateEdges {
            library: true,
            aliases: [("dep".into(), (proverb_resolve::PackageId(0), true))].into(),
        });
        let (r, _) = session.resolve(std, inputs, 2);
        assert_eq!(r.errors(), 0, "{}", r.render());
        memory.1.as_mut().unwrap().advance(&r, 2, |_| false);
        let (actual, reuse) = check_for_export(types, &r, 2, target, Some((&memory, false)));
        let (fresh, _) = check_for_export(types, &r, 1, target, None);
        assert_eq!(actual.render(&r), fresh.render(&r));
        assert_eq!(actual.errors() == 0, ok, "{text}\n{}", actual.render(&r));
        if ok {
            assert_eq!(
                typed_out::into_trees(&r, actual),
                typed_out::into_trees(&r, fresh)
            );
        }
        memory.1 = reuse.resident;
    }
}

#[test]
fn module_unused_function_fragments_are_checked() {
    let text = "use std::macros::{Fn, Items}; macro fn test() -> Items { let unused: Fn = `fn bad() -> u32 { true }`; `` }";
    let (resolved, checked) = after_prefix(PackageSource::from_example(text));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let diagnostics = checked.render(&resolved);
    assert!(
        checked.errors() > 0 && diagnostics.contains("bool") && diagnostics.contains("u32"),
        "{diagnostics}"
    );
}

#[test]
fn module_members_recheck_generated_signatures_across_packages() {
    use proverb_types::{check_for_export, typed_out};
    let source = include_str!("../../testkit/tests/source-runs/macro-members.prvb");
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    let mut session = proverb_resolve::ResolutionSession::default();
    let mut memory = Memory(Default::default(), Some(Default::default()));
    let field = source.replace("n: u32", "n: bool");
    let payload = source.replace("Data(u32, bool)", "Changed(u32, bool)");
    let body = source.replace("n: u32, ok: bool", "ok: bool, n: u32");
    let client = live_module(
        "use dep::{RowCopy, PacketTag}; fn read(t: RowCopy) -> PacketTag { PacketTag::DataCode(t.copy_n) }",
    );
    for (text, ok) in [
        (source, true),
        (field.as_str(), false),
        (source, true),
        (payload.as_str(), false),
        (body.as_str(), true),
        (source, true),
    ] {
        let mut inputs = live_module(text.split("fn main()").next().unwrap());
        inputs.crates[0].name = "dep".into();
        inputs.push("app".into(), client.files.clone());
        inputs.edges.push(proverb_resolve::CrateEdges {
            library: true,
            aliases: [("dep".into(), (proverb_resolve::PackageId(0), true))].into(),
        });
        let (r, _) = session.resolve(std, inputs, 2);
        assert_eq!(r.errors(), 0, "{}", r.render());
        memory.1.as_mut().unwrap().advance(&r, 2, |_| false);
        let (actual, reuse) = check_for_export(types, &r, 2, target, Some((&memory, false)));
        let (fresh, _) = check_for_export(types, &r, 1, target, None);
        assert_eq!(actual.render(&r), fresh.render(&r));
        assert_eq!(actual.errors() == 0, ok, "{text}\n{}", actual.render(&r));
        if ok {
            assert_eq!(
                typed_out::into_trees(&r, actual),
                typed_out::into_trees(&r, fresh)
            );
        }
        memory.1 = reuse.resident;
    }
}

#[test]
fn module_closed_primitive_bindings_move_with_the_suffix() {
    let def = r#"use std::macros::{Name, Items, concat};
pub macro fn record(n: Name) -> Items {
    `pub struct $n { pub x: u32 }
     pub fn $(concat(n, "Id"))(v: u32) -> u32 { v }`
}"#;
    let client = r#"use dep::record;
struct u32 {}
record!("Made");
fn caller(t: Made) -> bool { MadeId(t.x) == 43u32 }
fn leaf() -> bool { true }"#;
    check_suffix_moves(def, client);
}

#[test]
fn module_companion_methods_follow_their_owner_across_packages() {
    let src = include_str!("../../testkit/tests/source-runs/macro-companion.prvb");
    let def = src.split("fn run").next().unwrap();
    let client = r#"use dep::companion;
pub struct u32 {}
pub struct Option {}
#[derive(companion)] struct Pair { x: u32, y: Option }
#[derive(companion)] struct Empty {}
fn via(t: PairBuilder) -> bool { PairBuilder::check_x(EmptyBuilder::value()) == 43u32 }
fn leaf() -> bool { true }"#;
    check_suffix_moves(def, client);
    // Public generated slots may not leak a caller-private type.
    let private = client.replace("pub struct Option", "struct Option");
    let text = format!("// file: dep/lib.prvb\n{def}\n// file: app/lib.prvb\n{private}");
    let (r, checked) = after_prefix(PackageSource::from_example(&text));
    let diagnostic = r.render() + &checked.render(&r);
    assert!(
        diagnostic.contains("P0105") && diagnostic.contains("PairBuilder"),
        "{diagnostic}"
    );
}

fn check_suffix_moves(def: &str, client: &str) {
    use proverb_types::{check_for_export, typed_out};
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    let mut session = proverb_resolve::ResolutionSession::default();
    let mut memory = Memory(Default::default(), Some(Default::default()));
    let wider = client.replace("true", "if false { false } else { true }");
    let earlier = client.replace("struct u32", "struct NotAnInteger");
    for source in [client, &wider, client, &earlier, client] {
        let package = || {
            let mut inputs = live_module(def);
            inputs.crates[0].name = "dep".into();
            inputs.push("app".into(), live_module(source).files);
            inputs.edges.push(proverb_resolve::CrateEdges {
                library: true,
                aliases: [("dep".into(), (proverb_resolve::PackageId(0), true))].into(),
            });
            inputs
        };
        let (r, _) = session.resolve(std, package(), 2);
        let mut inputs = package();
        session.address(&mut inputs);
        let clean = inputs.resolve(Some(std), 1);
        assert_eq!(r.errors(), 0, "{}", r.render());
        assert_eq!(clean.errors(), 0, "{}", clean.render());
        memory.1.as_mut().unwrap().advance(&r, 2, |_| false);
        let (warm, reuse) = check_for_export(types, &r, 2, target, Some((&memory, false)));
        let (fresh, _) = check_for_export(types, &clean, 1, target, None);
        assert_eq!(warm.errors(), 0, "{}", warm.render(&r));
        assert_eq!(fresh.errors(), 0, "{}", fresh.render(&clean));
        // A session preserves the slots of surviving items across a
        // rename. An independent resolution numbers them in source order.
        let mut got = typed_out::into_trees(&r, warm);
        let mut expected = typed_out::into_trees(&clean, fresh);
        for trees in [&mut got, &mut expected] {
            trees.sort_by_key(|(file, tree)| (*file, tree.as_ref().unwrap().node.0));
        }
        assert_eq!(got, expected);
        memory.1 = reuse.resident;
    }
}

#[test]
fn module_opaque_fields_use_final_names_and_preserve_layout_checks() {
    let src = include_str!("../../testkit/tests/source-runs/macro-opaque.prvb");
    let (before, after) = src.split_once("#[derive(mirror)] struct Left").unwrap();
    let (left, end) = after.split_once("\n").unwrap();
    let (right, tail) = end.split_once("\n").unwrap();
    let backwards = format!("{before}{right}\n#[derive(mirror)] struct Left{left}\n{tail}");
    assert_ne!(backwards, src);
    for order in [src, &backwards] {
        let (r, checked) = after_prefix(PackageSource::from_example(order));
        assert_eq!(r.errors(), 0, "{}", r.render());
        assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
        let infinite = order
            .replace("Ptr<RightBuilder>", "RightBuilder")
            .replace("Ptr<LeftBuilder>", "LeftBuilder");
        let (r, checked) = after_prefix(PackageSource::from_example(&infinite));
        assert_eq!(r.errors(), 0, "{}", r.render());
        assert!(
            checked.render(&r).contains("P0248"),
            "{}",
            checked.render(&r)
        );
    }
}

#[test]
fn module_constructor_fields_check_bounds_before_placement() {
    let src = include_str!("../../testkit/tests/source-runs/macro-builder-fields.prvb");
    let (r, checked) = after_prefix(PackageSource::from_example(src));
    assert_eq!(r.errors(), 0, "{}", r.render());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
    let infinite = src
        .replace("Ptr<RightBuilder>", "RightBuilder")
        .replace("Ptr<LeftBuilder>", "LeftBuilder");
    let (r, checked) = after_prefix(PackageSource::from_example(&infinite));
    assert_eq!(r.errors(), 0, "{}", r.render());
    assert!(
        checked.render(&r).contains("P0248"),
        "{}",
        checked.render(&r)
    );
    let def = src
        .split("fn read")
        .next()
        .unwrap()
        .replace("Option<", "Slot<Option<")
        .replace("$(f.ty)>", "$(f.ty)>>");
    for (param, ok) in [
        ("T: ?Discard", true),
        ("T", false),
        ("T: Copy", false),
        ("T: ?Discard, U", false),
    ] {
        let unused = format!("{def}pub enum Slot<{param}> {{ Occupied(T), Empty }}");
        let (r, checked) = after_prefix(PackageSource::from_example(&unused));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let diagnostic = checked.render(&r);
        assert_eq!(checked.errors() == 0, ok, "{param}: {diagnostic}");
        assert_eq!(
            diagnostic.contains("arbitrary field type"),
            !ok,
            "{param}: {diagnostic}"
        );
    }
}

#[test]
fn module_field_polymorphic_functions_check_before_placement() {
    let src = include_str!("../../testkit/tests/source-runs/macro-pair-methods.prvb");
    let (r, checked) = after_prefix(PackageSource::from_example(src));
    assert_eq!(r.errors(), 0, "{}", r.render());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
    let wrong = src.replace("BOps::swap_n(false, true)", "AOps::swap_n(false, true)");
    let (r, checked) = after_prefix(PackageSource::from_example(&wrong));
    let message = checked.render(&r);
    assert_eq!(r.errors(), 0, "{}", r.render());
    assert!(
        checked.errors() > 0 && message.contains("u32") && message.contains("bool"),
        "{message}"
    );
    let bad = src
        .split("#[derive(pair)]")
        .next()
        .unwrap()
        .replace("(b, a)", "(true, a)");
    for program in [
        bad.clone(),
        format!("{bad}#[derive(pair)] struct Empty {{}}"),
    ] {
        let (r, checked) = after_prefix(PackageSource::from_example(&program));
        let diagnostics = checked.render(&r);
        assert_eq!(r.errors(), 0, "{}", r.render());
        assert!(
            checked.errors() > 0 && diagnostics.contains("bool"),
            "{diagnostics}"
        );
    }
}

#[test]
fn module_receiver_and_field_are_independent_abstract_types() {
    let src = include_str!("../../testkit/tests/source-runs/macro-method-inputs.prvb");
    let (r, checked) = after_prefix(PackageSource::from_example(src));
    assert_eq!(r.errors(), 0, "{}", r.render());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
    let def = src.split("#[derive(carrier)]").next().unwrap();
    let wrong = def.replace("(self, v)", "(v, self)");
    for program in [
        wrong.clone(),
        format!("{wrong}#[derive(carrier)] struct Empty {{}}"),
    ] {
        let (r, checked) = after_prefix(PackageSource::from_example(&program));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let msg = checked.render(&r);
        assert!(checked.errors() > 0 && msg.contains("Self"), "{msg}");
    }
    let constrained = format!(
        "{}pub struct Wrapper<T: Copy>(T);",
        def.replace("Option<", "Wrapper<")
    );
    let (r, checked) = after_prefix(PackageSource::from_example(&constrained));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let msg = checked.render(&r);
    assert!(msg.contains("arbitrary field type"), "{msg}");
}

#[test]
fn module_builder_checks_setters_and_resolves_helpers_in_the_library() {
    let src = include_str!("../../testkit/tests/source-runs/macro-builder.prvb");
    let (r, checked) = after_prefix(PackageSource::from_example(src));
    assert_eq!(r.errors(), 0, "{}", r.render());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
    let (lib, client) = src.split_once("#[derive(builder)]").unwrap();
    let mk = |library: &str| {
        format!(
            "// file: dep/lib.prvb\n{library}\n// file: app/lib.prvb\nuse dep::builder;\nfn exchange() -> bool {{ false }}\n#[derive(builder)]{client}"
        )
    };
    let standard = format!(
        "{}use std::mem::replace;\npub macro fn {}",
        lib.split("pub fn exchange").next().unwrap(),
        lib.split("pub macro fn ")
            .nth(1)
            .unwrap()
            .replace("exchange(", "replace(")
    );
    let private = lib.replace("pub fn exchange", "fn exchange");
    for library in [lib, &standard, &private] {
        let (r, checked) = after_prefix(PackageSource::from_example(&mk(library)));
        assert_eq!(r.errors(), 0, "{}", r.render());
        assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
    }
    for bad in [
        lib.replace("Some(v)", "Some(true)"),
        lib.replace("next.$slot", "v.$slot"),
    ] {
        let (r, checked) = after_prefix(PackageSource::from_example(&bad));
        assert_eq!(r.errors(), 0, "{}", r.render());
        assert!(checked.errors() > 0, "accepted {bad}");
    }
}

#[test]
fn module_method_body_edit_preserves_unrelated_checks() {
    use proverb_types::{check_for_export, typed_out};
    let mut src = include_str!("../../testkit/tests/source-runs/macro-builder.prvb").to_owned();
    for i in 0..40 {
        src.push_str(&format!("fn spare_{i}() -> u32 {{ {i}u32 }}\n"));
    }
    let grown = src.replace(
        "(next, old)",
        "let saved = exchange(&mut next.$slot, old); (next, saved)",
    );
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    let mut session = proverb_resolve::ResolutionSession::default();
    let mut memory = Memory(Default::default(), Some(Default::default()));
    let empty = src
        .split("#[derive(builder)] struct Row")
        .next()
        .unwrap()
        .to_string()
        + "#[derive(builder)] struct Empty {}";
    let invalid = empty.replace("Some(v)", "Some(true)");
    let mut visits = vec![];
    for (text, valid, sparse) in [
        (&src, true, false),
        (&grown, true, true),
        (&src, true, true),
        (&empty, true, false),
        (&invalid, false, false),
        (&empty, true, false),
    ] {
        let (r, _) = session.resolve(std, live_module(text), 2);
        assert_eq!(r.errors(), 0, "{}", r.render());
        let mut inputs = live_module(text);
        session.address(&mut inputs);
        let clean = inputs.resolve(Some(std), 1);
        memory.1.as_mut().unwrap().advance(&r, 2, |_| false);
        let (warm, reuse) = check_for_export(types, &r, 2, target, Some((&memory, false)));
        let (fresh, _) = check_for_export(types, &clean, 1, target, None);
        assert_eq!(warm.render(&r), fresh.render(&clean));
        assert_eq!(warm.errors() == 0, valid, "{}", warm.render(&r));
        if valid {
            assert_eq!(
                typed_out::into_trees(&r, warm),
                typed_out::into_trees(&clean, fresh)
            );
        }
        if sparse {
            let saved = reuse.resident.as_ref().unwrap();
            visits.push((saved.sparse, saved.visited));
        }
        memory.1 = reuse.resident;
    }
    eprintln!("generated setter body and restoration: {visits:?}");
    assert!(
        visits.iter().all(|(sparse, n)| *sparse && *n <= 4),
        "{visits:?}"
    );
}

#[test]
fn module_output_headers_follow_field_changes() {
    use proverb_types::{check_for_export, typed_out};
    let mut src = r#"use std::mem::replace;
use std::macros::{Field, Fields, Items, Struct, concat};
"#
    .to_owned();
    let builder = include_str!("../../testkit/tests/source-runs/macro-builder.prvb");
    let template = builder
        .split_once("pub macro fn")
        .unwrap()
        .1
        .split("#[derive(builder)]")
        .next()
        .unwrap();
    src.push_str("pub macro fn");
    src.push_str(&template.replace("exchange(", "replace("));
    src.push_str("#[derive(builder)] struct Row { id: u32, active: bool }\n");
    src.push_str("fn caller(b: RowBuilder) -> (RowBuilder, Option<u32>) { b.with_id(43u32) }\n");
    for i in 0..40 {
        src.push_str(&format!("fn spare_{i}() -> u32 {{ {i}u32 }}\n"));
    }
    let reordered = src.replace("id: u32, active: bool", "active: bool, id: u32");
    let other = src.replace("active: bool", "active: u32");
    let invalid = src.replace("id: u32", "id: bool");
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    let mut session = proverb_resolve::ResolutionSession::default();
    let mut memory = Memory(Default::default(), Some(Default::default()));
    let mut visits = vec![];
    for (text, ok, measure) in [
        (&src, true, false),
        (&reordered, true, true),
        (&src, true, true),
        (&other, true, true),
        (&src, true, true),
        (&invalid, false, false),
        (&src, true, false),
    ] {
        let (r, _) = session.resolve(std, live_module(text), 2);
        assert_eq!(r.errors(), 0, "{}", r.render());
        let mut inputs = live_module(text);
        session.address(&mut inputs);
        let clean = inputs.resolve(Some(std), 1);
        memory.1.as_mut().unwrap().advance(&r, 2, |_| false);
        let (warm, reuse) = check_for_export(types, &r, 2, target, Some((&memory, false)));
        let (fresh, _) = check_for_export(types, &clean, 1, target, None);
        assert_eq!(warm.render(&r), fresh.render(&clean));
        assert_eq!(warm.errors() == 0, ok, "{}", warm.render(&r));
        if ok {
            let mut got = typed_out::into_trees(&r, warm);
            let mut expected = typed_out::into_trees(&clean, fresh);
            for trees in [&mut got, &mut expected] {
                trees.sort_by_cached_key(|(file, decl)| {
                    let d = decl.as_ref().unwrap();
                    (*file, d.node.0, d.path_of(d.path).to_string())
                });
            }
            assert_eq!(got.len(), expected.len());
            for (a, b) in got.iter().zip(&expected) {
                assert_eq!(a, b);
            }
        }
        if measure {
            let saved = reuse.resident.as_ref().unwrap();
            visits.push((saved.sparse, saved.visited));
        }
        memory.1 = reuse.resident;
    }
    eprintln!("generated setter signatures and restoration: {visits:?}");
    assert!(
        visits.iter().all(|(sparse, n)| *sparse && *n <= 10),
        "{visits:?}"
    );
}

#[test]
fn module_trait_registration_belongs_to_the_trait_package() {
    let src = include_str!("../../testkit/tests/source-runs/macro-trait.prvb");
    let (lib, rest) = src.split_once("#[derive(Label)]").unwrap();
    let client = format!("#[derive(Label)]{rest}");
    let packages = |dep: &str, app: &str| {
        format!("// file: dep/lib.prvb\n{dep}\n// file: app/lib.prvb\nuse dep::Label;\n{app}")
    };
    for text in [
        src.to_owned(),
        packages(lib, &client),
        src.replace("#[derive(Label)]", "#[derive(attach)]"),
    ] {
        let (std, types) = prefix();
        let sources = PackageSource::from_example(&text);
        let parsed = parse_all(&sources, 1);
        let r = proverb_resolve::resolve_beside(std, sources, parsed, 1);
        assert_eq!(r.errors(), 0, "{}", r.render());
        let (checked, _) =
            proverb_types::check_for_export(types, &r, 2, proverb_target::Target::host(), None);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
        let trees = proverb_types::typed_out::into_trees(&r, checked);
        let mut paths = Vec::new();
        for (_, decl) in trees {
            let d = decl.unwrap();
            let path = d.path_of(d.path);
            if path.contains("::impl#") && path.ends_with("::label") {
                paths.push(path.to_owned());
            }
        }
        paths.sort();
        paths.dedup();
        assert_eq!(paths.len(), 2, "{paths:?}");
    }
    let registration = "derive Label using attach;";
    let exported = lib
        .replace("macro fn", "pub macro fn")
        .replace(registration, "");
    for bad in [
        packages(&exported, "use dep::attach; derive Label using attach;"),
        lib.replace(
            registration,
            "derive Label using attach; derive Label using attach;",
        ),
        lib.replace(registration, "trait Other {} derive Other using attach;"),
        lib.replace("43u32", "true"),
        lib.replace("fn label(&self) -> u32;", "fn label(&self) -> bool;"),
        lib.replace(
            "fn label(&self) -> u32;",
            "fn label(&self) -> u32; fn missing(&self) -> u32;",
        ),
        src.replace("Decl<S>", "Struct<S>")
            .replace("{Decl, Impl}", "{Impl, Struct}"),
        src.replace("#[derive(Label)]", "#[derive(Label, attach)]"),
        src.replace("#[derive(Label)]", ""),
    ] {
        let (r, checked) = after_prefix(PackageSource::from_example(&bad));
        assert_eq!(r.errors(), 0, "{}", r.render());
        assert!(checked.errors() > 0, "accepted {bad}");
    }
}

#[test]
fn module_trait_edits_recheck_each_subject_and_forget_the_old_implementation() {
    use proverb_types::{check_for_export, typed_out};
    let src = include_str!("../../testkit/tests/source-runs/macro-trait.prvb");
    let (_, tail) = src.split_once("macro fn attach").unwrap();
    let mut code = src.to_owned();
    code.push_str("macro fn other");
    code.push_str(
        &tail
            .split_once("#[derive(Label)]")
            .unwrap()
            .0
            .replace("43u32", "44u32"),
    );
    let switched = code.replace("using attach", "using other");
    let invalid = switched.replace("44u32", "false");
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    for resident in [false, true] {
        let mut session = proverb_resolve::ResolutionSession::default();
        let mut memory = Memory(Default::default(), resident.then(Default::default));
        for (source, ok) in [
            (code.clone(), true),
            (switched.clone(), true),
            (switched.replace("44u32", "45u32"), true),
            (switched.replace("44u32", "1245u32"), true),
            (invalid.clone(), false),
            (switched.clone(), true),
            (switched.replacen("43u32", "true", 1), false),
            (switched.clone(), true),
            (
                switched.replace("fn label(&self) -> u32 {", "fn label(&self) -> bool {"),
                false,
            ),
            (switched.clone(), true),
            (switched.replace("derive Label using other;", ""), false),
            (code.clone(), true),
            (code.replace("#[derive(Label)]\nenum", "enum"), false),
            (code.clone(), true),
        ] {
            let (r, _) = session.resolve(std, live_module(&source), 2);
            assert_eq!(r.errors(), 0, "{}", r.render());
            let mut inputs = live_module(&source);
            session.address(&mut inputs);
            let clean = inputs.resolve(Some(std), 1);
            if let Some(saved) = &mut memory.1 {
                saved.advance(&r, 2, |_| false);
            }
            let (warm, reuse) = check_for_export(types, &r, 2, target, Some((&memory, false)));
            let (fresh, _) = check_for_export(types, &clean, 1, target, None);
            assert_eq!(warm.render(&r), fresh.render(&clean), "{source}");
            assert_eq!(
                fresh.errors() == 0,
                ok,
                "{source}\n{}",
                fresh.render(&clean)
            );
            if ok {
                let trees = typed_out::into_trees(&r, warm);
                let expected = typed_out::into_trees(&clean, fresh);
                assert_eq!(trees.len(), expected.len());
                for (a, b) in trees.iter().zip(&expected) {
                    assert!(a.1.is_ok(), "{a:?}");
                    assert_eq!(a, b, "{source}");
                }
            }
            if resident {
                if source.contains("45u32") {
                    let saved = reuse.resident.as_ref().unwrap();
                    eprintln!(
                        "trait body edit: sparse {} visits {}",
                        saved.sparse, saved.visited
                    );
                    assert!(saved.sparse && saved.visited == 2);
                }
                memory.1 = reuse.resident;
            }
        }
    }
}

#[test]
fn module_trait_callers_cannot_supply_their_own_declaring_evidence() {
    let src = include_str!("../../testkit/tests/source-runs/macro-trait.prvb");
    let indirect = src.replacen("43u32", "helper()", 1);
    for call in ["a.label()", "read(&a)"] {
        let text = format!("{indirect}\nfn helper() -> u32 {{ let a = Alpha {{}}; {call} }}");
        let (r, checked) = after_prefix(PackageSource::from_example(&text));
        assert_eq!(r.errors(), 0, "{}", r.render());
        assert!(
            checked
                .render(&r)
                .contains("a declaring macro depends on a generated method"),
            "missed {call}: {}",
            checked.render(&r)
        );
    }
    // A written dictionary is available to the declaring closure.
    let text = format!(
        "{indirect}
        struct Earlier {{}}
        impl Label for Earlier {{ fn label(&self) -> u32 {{ 43u32 }} }}
        fn helper() -> u32 {{ let a = Earlier {{}}; read(&a) }}"
    );
    let (r, checked) = after_prefix(PackageSource::from_example(&text));
    assert_eq!(r.errors(), 0, "{}", r.render());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
}

#[test]
fn module_initializer_holes_cannot_disappear_when_the_record_has_no_fields() {
    let prefix = "use std::macros::Expr; struct Empty {} struct Row { id: u32 }";
    for (target, entries, rejected) in [
        ("Empty", "", false),
        ("Row", "id: $v", false),
        ("Empty", "$v", true),
        ("Empty", "$v: 1u32", true),
        ("Row", "id: $v, $v", true),
        ("Empty", "$for x in v { $x: true, }", true),
    ] {
        let source = format!(
            "{prefix} macro fn make(v: Expr<u32>) -> Expr<{target}> {{ `{target} {{ {entries} }}` }}"
        );
        let (resolved, checked) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{source}\n{}", resolved.render());
        let errors: Vec<_> = checked
            .files
            .iter()
            .flat_map(|f| &f.diags)
            .filter(|d| !d.is_warning())
            .map(|d| d.code)
            .collect();
        assert_eq!(
            errors,
            if rejected {
                vec![codes::MACRO_STAGE]
            } else {
                vec![]
            },
            "{source}\n{}",
            checked.render(&resolved)
        );
        if rejected {
            let rendered = checked.render(&resolved);
            assert!(
                rendered.contains(
                    "error[P0271]: a field initializer needs a checked field or sequence"
                ),
                "{source}\n{rendered}"
            );
            assert!(rendered.contains(entries), "{source}\n{rendered}");
        }
    }
}

#[test]
fn module_initializer_moves_preserve_linear_fields_across_packages() {
    let src = include_str!("../../testkit/tests/source-runs/macro-initializers.prvb");
    let (provider, client) = src.split_once("#[derive(rebuild)]").unwrap();
    let package = format!(
        "// file: dep/lib.prvb\n{}\n// file: app/lib.prvb\nuse dep::rebuild;\n#[derive(rebuild)]{client}",
        provider.replace("macro fn", "pub macro fn")
    );
    for source in [src, &package] {
        let (r, checked) = after_prefix(PackageSource::from_example(source));
        assert_eq!(r.errors(), 0, "{}", r.render());
        assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
    }
}

#[test]
fn module_initializer_moves_reject_invalid_recipes_even_without_clients() {
    let src = include_str!("../../testkit/tests/source-runs/macro-initializers.prvb");
    let (provider, _) = src.split_once("#[derive(rebuild)]").unwrap();
    for (from, to) in [
        ("$f:", "$s:"),
        ("self.$f", "self.$s"),
        ("s.fields", "s.other"),
        ("rebuilt(self)", "rebuilt(&self)"),
        ("-> Self", "-> u32"),
    ] {
        let source = provider.replace(from, to);
        let (r, checked) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(r.errors(), 0, "{source}\n{}", r.render());
        assert!(checked.errors() > 0, "{source}");
    }
}

#[test]
fn module_initializer_checks_operand_types_and_staging_before_placement() {
    let src = include_str!("../../testkit/tests/source-runs/macro-initializer-handles.prvb");
    let (provider, _) = src.split_once("#[derive(rebuild)]").unwrap();
    let (r, checked) = after_prefix(PackageSource::from_example(src));
    assert_eq!(r.errors(), 0, "{}", r.render());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
    for (from, to, code, reason) in [
        (
            "Var<S>",
            "Var<u32>",
            codes::MISMATCH,
            "expected `Var<S>`, found `Var<u32>`",
        ),
        (
            "$me.$f",
            "$s.$f",
            codes::MACRO_STAGE,
            "expected a variable handle",
        ),
        (
            "$me.$f",
            "$me.$s",
            codes::MACRO_STAGE,
            "expected a field handle",
        ),
        ("$f:", "$s:", codes::MACRO_STAGE, "expected a field handle"),
        (
            "mut inits: Inits",
            "inits: Inits",
            codes::NOT_MUTABLE,
            "`inits` is not declared `mut`",
        ),
        (
            "rebuilt($me)",
            "rebuilt(&$me)",
            codes::MACRO_STAGE,
            "this declaring template needs a fixed implementation",
        ),
        (
            "rebuilt($me)",
            "rebuilt($inits)",
            codes::MISMATCH,
            "expected `Var<S>`, found `Fragments<Init>`",
        ),
        (
            "rebuilt($me) -> Self { S { $inits }",
            "rebuilt($inits) -> Self { S { $(inits + inits) }",
            codes::MISMATCH,
            "expected `Var<S>`, found `Fragments<Init>`",
        ),
        (
            "{ $inits }",
            "{ $me }",
            codes::MISMATCH,
            "expected `Fragments<Init>`, found `Var<S>`",
        ),
        // The two explicit splices above name outer values. Only
        // the receiver declared by the quote is a generated local.
        (
            "rebuilt($me) -> Self { S { $inits }",
            "rebuilt(self) -> Self { S { $(self) }",
            codes::MACRO_STAGE,
            "a template local exists only in the generated code",
        ),
        (
            "{ $inits }",
            "{ $inits $inits }",
            codes::MACRO_STAGE,
            "a field initializer needs a checked field or sequence",
        ),
        (
            "``;",
            "`unknown: true,`;",
            codes::MACRO_STAGE,
            "expected a field initializer or initializer sequence",
        ),
    ] {
        let input = provider.replace(from, to);
        assert_ne!(input, provider);
        let (r, checked) = after_prefix(PackageSource::from_example(&input));
        assert_eq!(r.errors(), 0, "{input}\n{}", r.render());
        let message = checked.render(&r);
        if to == "{ $inits $inits }" {
            assert_eq!(checked.errors(), 1, "{message}");
            let error = checked
                .files
                .iter()
                .flat_map(|f| &f.diags)
                .find(|d| !d.is_warning())
                .unwrap();
            assert_eq!(
                error.primary.span.start as usize,
                input.find("$inits $inits").unwrap()
            );
            assert_eq!(error.primary.span.end - error.primary.span.start, 6);
        }
        if to == "rebuilt(&$me)" {
            assert_eq!(checked.errors(), 1, "{message}");
            let error = checked
                .files
                .iter()
                .flat_map(|f| &f.diags)
                .find(|d| !d.is_warning())
                .unwrap();
            assert_eq!(
                error.primary.span.start as usize,
                input.find("&$me").unwrap()
            );
            assert!(message.contains("receiver passed by value"), "{message}");
        }
        assert!(
            checked
                .files
                .iter()
                .flat_map(|f| &f.diags)
                .any(|d| d.code == code)
                && message.contains(reason),
            "{input}\n{message}"
        );
    }
}

#[test]
fn module_initializer_unbound_parameter_handles_cannot_disappear() {
    for params in ["$s", "&$s", "$s: u32"] {
        let source = format!(
            "use std::macros::{{Struct, Impl}}; macro fn bad<S>(s: Struct<S>) -> Impl<S> {{ `impl S {{ pub fn result({params}) -> u32 {{ 43u32 }} }}` }}"
        );
        let (r, checked) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(r.errors(), 0, "{}", r.render());
        assert!(checked.errors() > 0, "{source}");
    }
}

#[test]
fn module_stage_diagnostics_follow_the_resolved_callee_and_binding() {
    let running = r#"use std::macros::{Expr, ConstArray};
macro fn count(..args: ConstArray<Expr<u32>>) -> Expr<u32> {
    let n = if args.is_empty() { 0u32 } else { 1u32 };
    `$n`
}
macro fn twice(e: Expr<u32>) -> Expr<u32> { let n = count!(1u32); `$e | $n` }
"#;
    let local = r#"use std::macros::Expr;
macro fn choose(e: Expr<u32>) -> Expr<u32> { `{ let v = $e; $v }` }
"#;
    for (source, good, bad, reason) in [
        (running, "1u32", "count!(1u32)", "`count` runs code"),
        (local, "v", "$v", "write `v` to use the template local"),
    ] {
        for broken in [false, true] {
            let text = if broken {
                source.to_owned()
            } else {
                source.replace(bad, good)
            };
            let (resolved, checked) = after_prefix(PackageSource::from_example(&text));
            assert_eq!(resolved.errors(), 0, "{}", resolved.render());
            let rendered = checked.render(&resolved);
            assert_eq!(checked.errors(), usize::from(broken), "{text}\n{rendered}");
            if broken {
                assert!(
                    rendered.contains("P0271") && rendered.contains(reason),
                    "{rendered}"
                );
            }
        }
    }
    // A generated call in an expression quote belongs to the next stage.
    let generated = running.replace("let n = count!(1u32); `$e | $n`", "`$e | count!(1u32)`");
    let (r, c) = after_prefix(PackageSource::from_example(&generated));
    assert_eq!(r.errors(), 0, "{}", r.render());
    assert_eq!(c.errors(), 0, "{}", c.render(&r));
}

#[test]
fn module_implementation_handles_are_private_and_preserve_the_subject() {
    let good = "use std::macros::Impl;\nfn keep<S: ?Discard>(v: Impl<S>) -> Impl<S> { v }\n";
    let (r, checked) = after_prefix(PackageSource::from_example(good));
    assert_eq!(r.errors(), 0, "{}", r.render());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
    for (input, code, reason) in [
        (
            good.replace("{ v }", "{ Impl {} }"),
            codes::MACRO_STAGE,
            "an implementation value must come from a template",
        ),
        (
            good.replace("-> Impl<S>", "-> Impl<u32>"),
            codes::MISMATCH,
            "expected `Impl<u32>`, found `Impl<S>`",
        ),
        (
            format!("{good}fn bad() {{ let _ = keep; }}"),
            codes::MACRO_STAGE,
            "a macro helper can only run while computing code",
        ),
    ] {
        let (r, checked) = after_prefix(PackageSource::from_example(&input));
        assert_eq!(r.errors(), 0, "{input}\n{}", r.render());
        let message = checked.render(&r);
        let matching: Vec<_> = checked
            .files
            .iter()
            .flat_map(|f| &f.diags)
            .filter(|d| d.code == code)
            .collect();
        assert!(
            matching.len() == 1 && message.contains(reason),
            "{input}\n{message}"
        );
    }
}

#[test]
fn module_implementation_operands_belong_to_the_helper() {
    let base = r#"use std::macros::{Struct, Var, Impl, Inits};
fn forward(xs: Inits) -> Inits { xs }
fn output<T: ?Discard>(v: Var<T>, xs: Inits) -> Impl<T> {
    `impl T { pub fn rebuilt($v) -> Self { T { $(forward(xs)) } } }`
}
"#;
    let entry = r#"macro fn rebuild<S: ?Discard>(s: Struct<S>) -> Impl<S> {
    let me: Var<S> = Var::receiver();
    let empty: Inits = ``;
    output(me, empty)
}
#[derive(rebuild)]
struct Empty {}
"#;
    for suffix in ["", entry] {
        for (call, error) in [("forward(xs)", None), ("forward(v)", Some(codes::MISMATCH))] {
            let input = base.replace("forward(xs)", call) + suffix;
            let (r, checked) = after_prefix(PackageSource::from_example(&input));
            assert_eq!(r.errors(), 0, "{}", r.render());
            let diags: Vec<_> = checked
                .files
                .iter()
                .flat_map(|f| &f.diags)
                .filter(|d| !d.code.is_warning())
                .map(|d| d.code)
                .collect();
            assert_eq!(
                diags,
                error.into_iter().collect::<Vec<_>>(),
                "{input}\n{}",
                checked.render(&r)
            );
        }
    }
}

#[test]
fn module_method_quotes_check_each_expression_in_the_producers_scope() {
    let good = r#"use std::macros::{Struct, Impl};
fn choose<T: ?Discard>(s: Struct<T>) -> Impl<T> {
    let count = s.fields.len();
    if count == 1usize {
        `impl T { fn metric() -> usize { 17usize } }`
    } else {
        `impl T { fn metric() -> usize {
            let a = $count;
            if $(count == 2usize) { a.wrapping_add($(41usize)) } else { 0usize }
        } }`
    }
}
"#;
    let entry = r#"macro fn make<S: ?Discard>(s: Struct<S>) -> Impl<S> { choose(s) }
#[derive(make)] struct A { x: bool }
fn read() -> usize { A::metric() }
"#;
    // The second branch is never selected, even with a concrete use.
    for suffix in ["", entry] {
        for (from, to, want) in [
            ("$count", "$count", None),
            ("$(41usize)", "$(false)", Some(codes::MISMATCH)),
            ("0usize", "true", Some(codes::MISMATCH)),
            ("17usize", "true", Some(codes::MISMATCH)),
            ("$count", "$(s.nonexistent)", Some(codes::NO_MEMBER)),
        ] {
            let input = good.replace(from, to) + suffix;
            let (r, checked) = after_prefix(PackageSource::from_example(&input));
            assert_eq!(r.errors(), 0, "{input}\n{}", r.render());
            let got: Vec<_> = checked
                .files
                .iter()
                .flat_map(|f| &f.diags)
                .filter(|d| !d.code.is_warning())
                .map(|d| d.code)
                .collect();
            assert_eq!(
                got,
                want.into_iter().collect::<Vec<_>>(),
                "{input}\n{}",
                checked.render(&r)
            );
        }
    }
}

#[test]
fn module_method_results_use_the_resolved_signature() {
    let source = r#"use std::macros::{Struct, Impl};
fn choose<T: ?Discard>(s: Struct<T>) -> Impl<T> {
    let n = s.fields.len();
    if n == 1usize {
        `impl T { fn metric() -> (usize, bool) { ($n, true) } }`
    } else {
        `impl T { fn metric() -> (usize, bool) { (0usize, $(n == 0usize)) } }`
    }
}
macro fn make<S: ?Discard>(s: Struct<S>) -> Impl<S> { choose(s) }
#[derive(make)] struct A { x: bool }
fn read() -> (usize, bool) { A::metric() }
"#;
    let errors = |input: &str| {
        let (r, checked) = after_prefix(PackageSource::from_example(input));
        assert_eq!(r.errors(), 0, "{}", r.render());
        checked
            .files
            .iter()
            .flat_map(|f| &f.diags)
            .filter(|d| !d.code.is_warning())
            .map(|d| {
                let span = d.primary.span;
                (
                    d.code,
                    input[span.start as usize..span.end as usize].to_owned(),
                )
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(errors(source), vec![]);
    // The ordinary tuple checker reports the tuple and its bad component.
    // Compare the handwritten body and the unreachable quote independently.
    for (bad, component, actual, written) in [
        ("(0usize, $n)", "n", "(0usize, 1usize)", "1usize"),
        ("(false, $(n == 0usize))", "false", "(false, true)", "false"),
    ] {
        let program = source.replace("(0usize, $(n == 0usize))", bad);
        for (input, tuple, field) in [
            (program, bad, component),
            (
                format!("fn metric() -> (usize, bool) {{ {actual} }}"),
                actual,
                written,
            ),
        ] {
            assert_eq!(
                errors(&input),
                vec![
                    (codes::MISMATCH, tuple.into()),
                    (codes::MISMATCH, field.into()),
                ],
                "{input}"
            );
        }
    }
}

#[test]
fn module_method_result_order_agrees_across_helpers() {
    let provider = r#"use std::macros::{Struct, Impl};
fn first<T: ?Discard>(s: Struct<T>) -> Impl<T> {
    `impl T { fn metric() -> (usize, bool) { (0usize, true) } }`
}
fn second<T: ?Discard>(s: Struct<T>) -> Impl<T> {
    `impl T { fn metric() -> (bool, usize) { (true, 1usize) } }`
}
macro fn make<S: ?Discard>(s: Struct<S>) -> Impl<S> {
    if s.fields.len() == 1usize { first(s) } else { second(s) }
}
"#;
    // A choice can yield distinct inherent signatures. Check each
    // helper against its own result, including an unused constructor.
    // The export test checks which signature a caller actually sees.
    let bad = provider.replace("(true, 1usize)", "(true, false)");
    for (input, broken) in [(provider, false), (bad.as_str(), true)] {
        let (r, checked) = after_prefix(PackageSource::from_example(input));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let actual: Vec<_> = checked
            .files
            .iter()
            .flat_map(|f| &f.diags)
            .filter(|d| !d.code.is_warning())
            .map(|d| {
                (
                    d.code,
                    &input[d.primary.span.start as usize..d.primary.span.end as usize],
                )
            })
            .collect();
        let expected = if broken {
            vec![
                (codes::MISMATCH, "(true, false)"),
                (codes::MISMATCH, "false"),
            ]
        } else {
            vec![]
        };
        assert_eq!(actual, expected, "{}", checked.render(&r));
    }
}

#[test]
fn module_method_places_use_the_quoted_result_modes() {
    let source = r#"use std::macros::{Struct, Impl};
macro fn attach<S: ?Discard>(s: Struct<S>) -> Impl<S> {
    `impl S { fn value() -> OUTPUT { BODY } }`
}
"#;
    for (ret, body, error) in [
        ("&str", "$(s.name)", None),
        ("(&str, &str)", "($(s.name), $(s.name))", None),
        (
            "&mut str",
            "$(s.name)",
            Some((codes::NOT_MUTABLE, "$(s.name)")),
        ),
        (
            "(&str, &mut str)",
            "($(s.name), $(s.name))",
            Some((codes::NOT_MUTABLE, "$(s.name)")),
        ),
        (
            "(&mut str, &str)",
            "($(s.name), \"ok\")",
            Some((codes::NOT_MUTABLE, "$(s.name)")),
        ),
        (
            "&usize",
            "$(s.fields.len())",
            Some((codes::NOT_A_PLACE, "$(s.fields.len())")),
        ),
        (
            "(&str, &usize)",
            "($(s.name), $(s.fields.len()))",
            Some((codes::NOT_A_PLACE, "$(s.fields.len())")),
        ),
        ("&str", "if true { $(s.name) } else { \"ok\" }", None),
    ] {
        let code = source.replace("OUTPUT", ret).replace("BODY", body);
        for client in ["", "#[derive(attach)] struct Pair { x: u32 }\n"] {
            let input = code.clone() + client;
            let (r, checked) = after_prefix(PackageSource::from_example(&input));
            assert_eq!(r.errors(), 0, "{}", r.render());
            let errors: Vec<_> = checked
                .files
                .iter()
                .flat_map(|f| &f.diags)
                .filter(|d| !d.code.is_warning())
                .collect();
            let msg = checked.render(&r);
            assert_eq!(errors.len(), usize::from(error.is_some()), "{input}\n{msg}");
            if let Some((code, token)) = error {
                let span = errors[0].primary.span;
                assert_eq!(errors[0].code, code, "{input}\n{msg}");
                assert_eq!(&input[span.start as usize..span.end as usize], token);
                assert_eq!(
                    span.start as usize,
                    input.rfind(token).unwrap(),
                    "{input}\n{msg}"
                );
            }
        }
    }
}

#[test]
fn module_scalar_methods_in_computed_operands() {
    let source = r#"use std::macros::Expr;
macro fn number() -> Expr<u8> {
    let n = 255u8.wrapping_add(18u8);
    `$n`
}
"#;
    for (body, bad) in [
        ("255u8.wrapping_add(18u8)", false),
        ("1u8.wrapping_add(3u8).wrapping_mul(4u8)", false),
        ("255u8.wrapping_add(false)", true),
    ] {
        let program = source.replace("255u8.wrapping_add(18u8)", body);
        let (r, checked) = after_prefix(PackageSource::from_example(&program));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let errors: Vec<_> = checked
            .files
            .iter()
            .flat_map(|f| &f.diags)
            .filter(|d| !d.code.is_warning())
            .collect();
        assert_eq!(
            errors.len(),
            usize::from(bad),
            "{program}\n{}",
            checked.render(&r)
        );
        if bad {
            let span = errors[0].primary.span;
            assert_eq!(errors[0].code, codes::MISMATCH);
            assert_eq!(&program[span.start as usize..span.end as usize], "false");
        }
    }
}

#[test]
fn module_declaring_templates_forbid_user_macro_calls_through_helpers() {
    let shared = r#"use std::macros::{Expr, Struct, Impl};
macro fn one() -> Expr<u32> { `1u32` }
macro fn allowed() -> Expr<u32> { `one!()` }
"#;
    let direct = r#"macro fn build<S>(s: Struct<S>) -> Impl<S> {
    `impl S { fn output() -> u32 { one!() } }`
}
"#;
    let moved = r#"fn issue<T>(s: Struct<T>) -> Impl<T> {
    `impl T { fn output() -> u32 { if true { 1u32 } else { one!() } } }`
}
macro fn build<S>(s: Struct<S>) -> Impl<S> { issue(s) }
"#;
    let operand = r#"fn generate() -> Expr<u32> { `one!()` }
macro fn build<S>(s: Struct<S>) -> Impl<S> {
    let val = generate();
    `impl S { fn output() -> u32 { $val } }`
}
"#;
    for producer in [direct, moved, operand] {
        for (call, bad) in [("one!()", true), ("1u32", false)] {
            let source = shared.to_owned() + &producer.replace("one!()", call);
            let (r, checked) = after_prefix(PackageSource::from_example(&source));
            assert_eq!(r.errors(), 0, "{source}\n{}", r.render());
            let errors: Vec<_> = checked
                .files
                .iter()
                .flat_map(|f| &f.diags)
                .filter(|d| !d.code.is_warning())
                .collect();
            let msg = checked.render(&r);
            assert_eq!(errors.len(), usize::from(bad), "{source}\n{msg}");
            if bad {
                let error = errors[0];
                assert_eq!(error.code, codes::MACRO_STAGE);
                let span = error.primary.span;
                assert_eq!(&source[span.start as usize..span.end as usize], "one");
                assert_eq!(span.start as usize, source.rfind("one!()").unwrap());
                assert!(msg.contains("a template of a declaring macro contains no use of a macro"));
            }
        }
    }
}

#[test]
fn module_field_name_is_a_checked_projection_on_the_field_handle() {
    let source = r#"use std::macros::{Struct, Impl, Field, Name};
fn label(field: Field) -> Name { field.name }
macro fn last<S: ?Discard>(s: Struct<S>) -> Impl<S> {
    let mut n = 0u32;
    for f in s.fields { n = if label(f) == "id" { 17u32 } else { 43u32 }; }
    `impl S { fn number() -> u32 { $n } }`
}
#[derive(last)] struct P { id: u32 }
"#;
    for (property, bad) in [("name", false), ("missing", true)] {
        let text = source.replace("field.name", &format!("field.{property}"));
        let (r, c) = after_prefix(PackageSource::from_example(&text));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let errors: Vec<_> = c
            .files
            .iter()
            .flat_map(|f| &f.diags)
            .filter(|d| !d.code.is_warning())
            .collect();
        assert_eq!(errors.len(), usize::from(bad), "{}", c.render(&r));
        if bad {
            assert_eq!(errors[0].code, codes::NO_MEMBER);
            let span = errors[0].primary.span;
            assert_eq!(&text[span.start as usize..span.end as usize], property);
        }
    }
}

#[test]
fn module_member_fragments_check_unused_code_and_splices() {
    let src = r#"use std::macros::{Items, Field, Name, concat};
fn make(f: Field, other: Field) -> Items {
    if false { return `fn $(concat("read_", f.name))(&self) -> &$(f.ty) { &self.$f }`; }
    ``
}
fn second(n: Name) -> Items { `fn $n(x: bool) -> bool { !x }` }
"#;
    for (old, new, ok) in [
        ("!x", "!x", true),
        ("!x", "5u32", false),
        ("self.$f", "self.$other", false),
        ("$(concat(\"read_\", f.name))", "$f", false),
        ("f.ty", "f.missing", false),
    ] {
        let text = src.replace(old, new);
        let (r, c) = after_prefix(PackageSource::from_example(&text));
        assert_eq!(r.errors(), 0, "{}", r.render());
        assert_eq!(
            c.errors(),
            usize::from(!ok),
            "{old} -> {new}\n{}",
            c.render(&r)
        );
    }
}

#[test]
fn fixed_expression_macros_carry_instantiated_parent_evidence() {
    let (std, types) = prefix();
    let program = r#"// file: dep/lib.prvb
use std::macros::Expr;
pub trait A { fn a(&self) -> u32; }
pub trait B: A { fn b(&self) -> u32; }
pub trait D: B { fn d(&self) -> u32; }
pub macro fn calc<T: D>(x: Expr<T>) -> Expr<u32> {
    `{ let v = $x; v.a().wrapping_add(v.d()) }`
}
pub macro fn same<T: Eq + Copy>(x: Expr<T>) -> Expr<bool> {
    `{ let v = $x; v == v }`
}
// file: app/main.prvb
use dep::{A, B, D, calc, same};
struct C { n: u32 }
impl A for C { fn a(&self) -> u32 { self.n } }
impl B for C { fn b(&self) -> u32 { 3u32 } }
impl D for C { fn d(&self) -> u32 { 5u32 } }
fn thru<T: D>(x: T) -> u32 { calc!(x) }
fn run() -> u32 { if same!(1u32) { calc!(C { n: 40u32 }) } else { 0u32 } }
"#;
    for bound in ["D", "D + A", "D + B + A"] {
        let source = program.replace("calc<T: D>", &format!("calc<T: {bound}>"));
        let sources = PackageSource::from_example(&source);
        let parsed = parse_all(&sources, 1);
        let r = proverb_resolve::resolve_beside(std, sources, parsed, 1);
        assert_eq!(r.errors(), 0, "{}", r.render());
        let (checked, _) =
            proverb_types::check_for_export(types, &r, 2, proverb_target::Target::host(), None);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
        let trees = proverb_types::typed_out::into_trees(&r, checked);
        assert!(!trees.is_empty());
        for (_, tree) in trees {
            tree.unwrap();
        }
    }
}

#[test]
fn module_derived_methods_with_library_sources_belong_to_their_clients() {
    let mut library = proverb_resolve::standard();
    let (_, text) = library
        .files
        .iter_mut()
        .find(|(p, _)| p.ends_with("cmp.prvb"))
        .unwrap();
    let producer = r#"
pub trait Label { fn label(&self) -> u32; }
derive Label using attach;
macro fn attach<S>(s: Struct<S>) -> Impl<S: Label> {
    `impl Label for S { fn label(&self) -> u32 { 43u32 } }`
}
"#;
    *text = format!("{}{producer}", text.as_str()).into();
    let mut app = PackageSource::from_example(
        "use std::cmp::Label; #[derive(Label)] struct Example {} fn main() -> u32 { let x = Example {}; x.label() }",
    );
    app.insert(0, library);
    let r = resolve(app);
    assert_eq!(r.errors(), 0, "{}", r.render());
    let c = proverb_types::check_beside_checked_std(&r, 1, true, proverb_target::Target::host());
    assert_eq!(c.errors(), 0, "{}", c.render(&r));
    let mut implementations = 0;
    let mut methods = 0;
    for (_, d) in proverb_types::typed_out::into_trees(&r, c) {
        let d = d.unwrap();
        match &d.kind {
            proverb_typed::DeclKind::Impl(_) => implementations += 1,
            proverb_typed::DeclKind::Fn(f) if d.path_of(d.path).ends_with("::label") => {
                assert!(f.body.is_some());
                assert!(r.world.beside_std(proverb_resolve::FileId(d.file)));
                methods += 1;
            }
            _ => {}
        }
    }
    assert_eq!((implementations, methods), (1, 1));
}

#[test]
fn module_abstract_contracts_agree_with_and_without_the_library_prefix() {
    let empty = include_str!("../../testkit/tests/source-runs/macro-trait-empty.prvb");
    let decision = include_str!("../../testkit/tests/source-runs/macro-trait-default.prvb");
    for (source, expected) in [
        (empty.to_owned(), None),
        (
            empty.replace("Model(derive(PartialEquiv)), ", ""),
            Some("PartialEquiv`, which no bound"),
        ),
        (decision.to_owned(), None),
        // The warning about an unused parameter must not remove the registration.
        (decision.replace("_other", "other"), None),
        (
            decision.replace("impl Gate for Row {}", ""),
            Some("Row: Gate"),
        ),
    ] {
        let batch = resolve(PackageSource::from_example(&source));
        assert_eq!(batch.errors(), 0, "{}", batch.render());
        let full = beside_std(&batch, 1, true);
        let (std, types) = prefix();
        let files = PackageSource::from_example(&source);
        let parsed = parse_all(&files, 1);
        let r = proverb_resolve::resolve_beside(std, files, parsed, 1);
        assert_eq!(r.errors(), 0, "{}", r.render());
        let (c, _) =
            proverb_types::check_for_export(types, &r, 1, proverb_target::Target::host(), None);
        for (r, c) in [(&batch, full), (&r, c)] {
            let report = c.render(r);
            if let Some(reason) = expected {
                assert_eq!(c.errors(), 1, "{report}");
                assert!(
                    report.contains("error[P0225]") && report.contains(reason),
                    "{report}"
                );
            } else {
                assert_eq!(c.errors(), 0, "{report}");
                let mut placed = 0;
                for (_, tree) in proverb_types::typed_out::into_trees(r, c) {
                    let d = tree.unwrap();
                    if let proverb_typed::DeclKind::Fn(f) = &d.kind
                        && d.path_of(d.path).contains("::impl#")
                        && matches!(d.path_of(d.path).rsplit("::").next(), Some("same" | "eq"))
                    {
                        assert!(f.body.is_some() && !f.gives.is_empty());
                        placed += 1;
                    }
                }
                assert_eq!(placed, 1);
            }
        }
    }
}

#[test]
fn module_contracts_and_method_sets_are_checked_even_without_derive_uses() {
    let (lib, _) = include_str!("../../testkit/tests/source-runs/macro-trait-default.prvb")
        .split_once("#[derive(Decide)]")
        .unwrap();
    let head = "fn same(&self, _other: &Self, x: u32, y: u32)";
    let extra = lib.replace(head, &head.replace("same", "unknown"));
    let r = resolve(PackageSource::from_example(&extra));
    assert_eq!(r.errors(), 1, "{}", r.render());
    assert!(
        r.render()
            .contains("the trait declares no member `unknown`")
    );
    for source in [
        lib.replace("r <==> x == y", "r <==> x != y"),
        lib.replace(" gives(@(r <==> x == y))", ""),
        lib.replace(head, &format!("fn same(&self) -> bool {{ true }} {head}")),
        lib.replace("x: u32, y: u32", "x: bool, y: bool"),
    ] {
        let (r, c) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(r.errors(), 0, "{}", r.render());
        assert!(
            c.render(&r)
                .contains("the template does not implement the stated trait"),
            "{}",
            c.render(&r)
        );
    }
}

#[test]
fn module_guarantees_require_written_evidence_on_every_return_before_use() {
    let (lib, _) = include_str!("../../testkit/tests/source-runs/macro-trait-default.prvb")
        .split_once("#[derive(Decide)]")
        .unwrap();
    let original = "return result # (h);";
    for (ending, missing) in [
        (original, false),
        ("result # (h)", false),
        ("if result { return result # (h); } result # (h)", false),
        ("result", true),
        ("return result;", true),
        ("return result # (_);", true),
        ("if result { return result; } result # (h)", true),
        ("if result { result # (h) } else { result }", true),
        (
            "match result { true => result, false => result # (h) }",
            true,
        ),
    ] {
        let source = lib.replace(original, ending);
        let (r, c) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(r.errors(), 0, "{ending}: {}", r.render());
        let report = c.render(&r);
        assert_eq!(c.errors(), usize::from(missing), "{ending}: {report}");
        if missing {
            assert!(
                report.contains("the template leaves this proof to be found"),
                "{ending}: {report}"
            );
        }
    }
}

#[test]
fn module_contract_implicit_exits_and_nested_try() {
    for (ty, ending, missing) in [
        ("()", "", true),
        ("()", "return;", true),
        ("()", "return () # (h);", false),
        ("()", "if x { return () # (h); }", true),
        ("()", "if x { return () # (h); } else { () # (h) }", false),
        ("Option<u32>", "let _n = o?; return o # (h);", true),
        (
            "Option<u32>",
            "let v: Option<u32> = try { o? }; return v # (h);",
            false,
        ),
        (
            "Option<u32>",
            "let p: @(true <==> true) = _; return o # (p);",
            true,
        ),
    ] {
        let source = format!(
            r#"
use std::macros::{{Impl, Struct}};
logic fn truth() -> @(true <==> true) {{ _ }}
trait Mark {{
    fn mark(&self, x: bool, o: Option<u32>) -> {ty} gives(@(true <==> true));
}}
macro fn mark<S>(s: Struct<S>) -> Impl<S: Mark> {{
    `impl Mark for S {{
        fn mark(&self, x: bool, o: Option<u32>) -> {ty} gives(@(true <==> true)) {{
            let h = truth();
            {ending}
        }}
    }}`
}}"#
        );
        let (r, c) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(r.errors(), 0, "{ending}: {}", r.render());
        let report = c.render(&r);
        assert_eq!(c.errors(), usize::from(missing), "{ending}: {report}");
        if missing {
            assert!(
                report.contains("error[P0271]")
                    && report.contains("the template leaves this proof to be found"),
                "{ending}: {report}"
            );
        }
    }
}

#[test]
fn module_contract_evidence_removal_and_repair_match_a_clean_check() {
    let src = include_str!("../../testkit/tests/source-runs/macro-trait-default.prvb");
    // Keep the derive, but isolate declaration diagnostics from calls
    // whose methods disappear while the registration is invalid.
    let src = src.split_once("fn main()").unwrap().0;
    let missing = src.replace("return result # (h);", "return result      ;");
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    let mut session = proverb_resolve::ResolutionSession::default();
    let mut memory = Memory(Default::default(), Some(Default::default()));
    for (source, errors) in [(src, 0), (missing.as_str(), 1), (src, 0)] {
        let (r, _) = session.resolve(std, live_module(source), 2);
        assert_eq!(r.errors(), 0, "{}", r.render());
        let mut inputs = live_module(source);
        session.address(&mut inputs);
        let clean = inputs.resolve(Some(std), 1);
        if let Some(saved) = &mut memory.1 {
            saved.advance(&r, 2, |_| false);
        }
        let (warm, reuse) =
            proverb_types::check_for_export(types, &r, 2, target, Some((&memory, false)));
        let (fresh, _) = proverb_types::check_for_export(types, &clean, 1, target, None);
        assert_eq!(warm.render(&r), fresh.render(&clean));
        assert_eq!(warm.errors(), errors, "{}", warm.render(&r));
        if errors != 0 {
            assert!(
                warm.render(&r)
                    .contains("the template leaves this proof to be found")
            );
        }
        memory.1 = reuse.resident;
    }
}

#[test]
fn module_statement_field_selectors_share_only_the_same_witness() {
    let source = r#"use std::macros::{Struct, Impl, Var, FieldOf, Stmts};
macro fn choose<S>(s: Struct<S>) -> Impl<S> {
    let me: Var<S> = Var::receiver();
    let other: Var<S> = Var::new("other");
    let mut steps: Stmts = Stmts::new();
    for field in s.fields {
        let x: Some<|T: PartialEq| -> FieldOf<S, T>> = field.require();
        let y: Some<|U: PartialEq| -> FieldOf<S, U>> = field.require();
        let step: Stmts = `
            let _first # k = $me.$x.eq(&$other.$x);
            let _prefix: Prop = $me.$x == $other.$x;
        `;
        steps = `$steps $step`;
    }
    `impl S { fn result(&$me, $other: &Self) -> u32 { $steps; 43u32 } }`
}"#;
    // No derive use. The declaration must stand on its own.
    // Also resolve the native existential and the constructor next to
    // the two descriptor witnesses in one module.
    for (input, expected) in [
        (source.to_owned(), None),
        (
            format!(
                "{source}\nfn hide() -> Some<|T: Copy| -> T> {{ 1u32 }}
            fn wrap() -> Option<u32> {{ Some(1u32) }}"
            ),
            None,
        ),
        (
            source.replace("eq(&$other.$x)", "eq(&$other.$y)"),
            Some(codes::MISMATCH),
        ),
        (
            source
                .replace("T: PartialEq", "T: Clone")
                .replace("let _prefix: Prop = $me.$x == $other.$x;", ""),
            Some(codes::NO_MEMBER),
        ),
        (
            source
                .replace("let other: Var<S>", "let other: Var<u32>")
                .replace("$other: &Self", "$other: &u32")
                .replace("let _prefix: Prop = $me.$x == $other.$x;", ""),
            Some(codes::MACRO_STAGE),
        ),
    ] {
        let (r, checked) = after_prefix(PackageSource::from_example(&input));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let errors: Vec<_> = checked
            .files
            .iter()
            .flat_map(|file| &file.diags)
            .filter(|d| !d.code.is_warning())
            .map(|d| d.code)
            .collect();
        assert_eq!(
            errors,
            expected.into_iter().collect::<Vec<_>>(),
            "{input}\n{}",
            checked.render(&r)
        );
    }
}

#[test]
fn local_macro_callers_follow_free_function_edits() {
    use proverb_types::{check_for_export, typed_out};
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    let mut session = proverb_resolve::ResolutionSession::default();
    let mut memory = Memory(Default::default(), Some(Default::default()));
    let mut src = String::from("use std::macros::Expr;\n");
    for i in 0..64 {
        src.push_str(&format!("fn spare_{i}() -> u32 {{ {i}u32 }}\n"));
    }
    src.push_str(
        "macro fn answer() -> Expr<u32> { `42u32` }
fn first() -> u32 { answer!() }
",
    );
    let spare = "fn unused() -> u32 { 12u32 }\n";
    let caller = "fn second() -> u32 { answer!() }\n";
    let added = src.clone() + spare;
    let both = added.clone() + caller;
    let moved = src.clone() + caller;
    let one = moved.replace(caller, "");
    let changed = one.replace("`42u32`", "`40u32`");
    let mut work = Vec::new();
    for (label, text) in [
        ("initial", &src),
        ("unrelated", &added),
        ("caller", &both),
        ("move caller", &moved),
        ("remove caller", &one),
        ("template", &changed),
    ] {
        let (r, _) = session.resolve(std, live_module(text), 2);
        assert_eq!(r.errors(), 0, "{label}: {}", r.render());
        let mut inputs = live_module(text);
        session.address(&mut inputs);
        let clean = inputs.resolve(Some(std), 1);
        memory.1.as_mut().unwrap().advance(&r, 2, |_| false);
        let (warm, reuse) = check_for_export(types, &r, 2, target, Some((&memory, false)));
        let (fresh, _) = check_for_export(types, &clean, 1, target, None);
        assert_eq!(warm.render(&r), fresh.render(&clean), "{label}");
        assert_eq!(warm.errors(), 0, "{label}: {}", warm.render(&r));
        let mut got = typed_out::into_trees(&r, warm);
        let mut expected = typed_out::into_trees(&clean, fresh);
        for trees in [&mut got, &mut expected] {
            trees.sort_by_cached_key(|(file, tree)| {
                let t = tree.as_ref().unwrap();
                (*file, t.node.0, t.path_of(t.path).to_string())
            });
        }
        assert_eq!(got.len(), expected.len());
        for (left, right) in got.iter().zip(&expected) {
            assert_eq!(left, right, "{label}");
        }
        memory.1 = reuse.resident;
        if label != "initial" {
            let m = memory.1.as_ref().unwrap();
            work.push((label, m.sparse, m.visited));
        }
    }
    eprintln!("{work:?}");
    assert!(
        work.iter().all(|(_, sparse, n)| *sparse && *n <= 4),
        "{work:?}"
    );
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
fn static_text_inside_an_array_projects_to_lists_of_byte_models() {
    let src = "use std::logical::{ModelOf, List};
logic fn bytes(v: ModelOf<[Static<str>; 2]>) -> List<List<Nat>> { v }";
    for (output, count) in [("Nat", 0), ("Int", 1)] {
        let source = src.replace("Nat", output);
        let (resolved, checked) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let report = checked.render(&resolved);
        assert_eq!(checked.errors(), count, "{report}");
        if count != 0 {
            assert!(
                report.contains("error[P0200]") && report.contains("List<List<Nat>>"),
                "{report}"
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
fn a_static_comparison_needs_evidence_even_inside_an_array() {
    for (receiver, operator, errors) in [
        ("Static<u32>", "==", 0),
        ("Static<u32>", "<", 1),
        ("Static<Word>", "==", 1),
        ("[Static<Word>; 2]", "==", 1),
    ] {
        let source = format!(
            "#[derive(Literal)]\nstruct Word {{ value: u32 }}\nfn compare(a: &{receiver}, b: &{receiver}) -> bool {{ a {operator} b }}"
        );
        let (resolved, checked) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let report = checked.render(&resolved);
        assert_eq!(checked.errors(), errors, "{report}");
        if errors > 0 {
            assert!(
                report.contains(&format!(
                    "error[P0206]: `{operator}` is not defined for `{receiver}`"
                )),
                "{report}"
            );
        }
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

#[test]
fn qualified_model_reads_use_the_implicit_model_only_for_the_model_trait() {
    let src = "trait Read { logic fn model(s: Snap<Self>) -> Nat; }
logic fn read(x: Snap<u32>) -> Nat { <u32 as Model>::model(x) }";
    for (owner, count) in [("Model", 0), ("Read", 1)] {
        let source = src.replace("as Model", &format!("as {owner}"));
        let (resolved, checked) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let report = checked.render(&resolved);
        assert_eq!(checked.errors(), count, "{report}");
        if count != 0 {
            assert!(
                report.contains("error[P0225]: `u32` does not implement `Read`"),
                "{report}"
            );
        }
    }
}

//! One library build exercises private guest code and generated runtime methods.
use super::{Memory, PackageSource, check_for_export, parse_all, typed_out};
use proverb_resolve::StdPrefix;
use proverb_typed::{DeclKind, ExprKind};
use proverb_types::{LibrarySignatures, TypesPrefix};

fn replacement_library(limit: u32) -> (StdPrefix, String) {
    let src = include_str!("../../../testkit/tests/source-runs/macro-trait-fields.prvb");
    let (producer, client) = src.split_once("#[derive(VisitPair)]").unwrap();
    let client = format!("use std::cmp::VisitPair;\n#[derive(VisitPair)]{client}");
    let mut standard = proverb_resolve::standard();
    let (_, text) = standard
        .files
        .iter_mut()
        .find(|(path, _)| path.ends_with("cmp.prvb"))
        .unwrap();
    // This private helper is called by the guest, not the generated method.
    let producer = producer.replace("use std::macros::{Impl, Struct};", "");
    let producer = producer.replace("if x.name == \"first\"", "if keep(x.name == \"first\")");
    // No guest function is emitted for a closed quote. The declared
    // subject permission must still survive the library round trip.
    let closed = r#"
pub trait Flag { fn flag(&self) -> bool; }
derive Flag using flag_for;
macro fn flag_for<S: ?Discard>(_s: Struct<S>) -> Impl<S: Flag> {
    `impl Flag for S { fn flag(&self) -> bool { true } }`
}
"#;
    *text = format!(
        "{}\npub use foundation::cmp::compare_next;\nfn enabled() -> bool {{ 1u32 == {limit}u32 }}\nfn keep(ok: bool) -> bool {{ ok && enabled() }}\n{producer}\n{closed}",
        text.as_str()
    )
    .into();
    let mut foundation = proverb_resolve::foundation();
    let (_, text) = foundation
        .files
        .iter_mut()
        .find(|(path, _)| path.ends_with("cmp/mod.prvb"))
        .unwrap();
    // The registered producer lives beside the trait it implements.
    let producer = include_str!("pair-derive.prvb");
    // Replace the shipped producer and its helpers as one unit.
    let (base, _) = text.split_once("use foundation::macros::").unwrap();
    *text = format!("{base}\n{producer}").into();
    // Shift all the generated bindings through a change two calls
    // below the entry, leaving every client and quotation unchanged.
    let edited = text.replace(
        "    `impl PartialEq for S {",
        r#"    if seed_result() {
        let seed: Stmts = `let $v = true;`;
        steps = `$seed $steps`;
    }
    `impl PartialEq for S {"#,
    );
    assert_ne!(edited, text.as_str());
    *text = format!("{edited}\nfn seed_result() -> bool {{ seed_enabled() }}\nfn seed_enabled() -> bool {{ {limit}u32 == 2u32 }}\n").into();
    let std = StdPrefix::from_library_sources(foundation, standard);
    assert_eq!(std.resolved().errors(), 0, "{}", std.resolved().render());
    (std, client)
}

// Only successful preparations of the same prefix with the same
// evaluator may survive a revision. Every comparison uses fresh source.
fn check_preparation(loaded: &StdPrefix, stored: &TypesPrefix, client: &str, image: Vec<u8>) {
    use proverb_types::MacroBackend;
    use std::sync::atomic::{AtomicUsize, Ordering};
    static CALLS: AtomicUsize = AtomicUsize::new(0);
    static BACKEND: MacroBackend = MacroBackend(|r, target, program| {
        let call = CALLS.fetch_add(1, Ordering::Relaxed);
        // The explicit verification pass must exercise ordinary compilation.
        assert_eq!(program.toolchain_image().is_some(), call != 2);
        if call == 0 {
            return Err("injected preparation failure".to_string().into());
        }
        proverb_elab::macro_code::prepare(r, target, program)
    });
    static OTHER: MacroBackend = MacroBackend(|_, _, _| Err("other evaluator".to_string().into()));
    let check = |std: &StdPrefix,
                 types: &TypesPrefix,
                 source: &str,
                 backend: &'static MacroBackend,
                 verify: bool,
                 failure: Option<&str>| {
        let files = PackageSource::from_example(source);
        let parsed = parse_all(&files, 1);
        let r = proverb_resolve::resolve_beside(std, files, parsed, 1);
        assert_eq!(r.errors(), 0, "{}", r.render());
        let memory = Memory(Default::default(), Some(Default::default()));
        let (checked, _) = backend.check_and_stream(
            types,
            &r,
            1,
            std.target(),
            Some((&memory, verify)),
            &|_, _| {},
        );
        if let Some(why) = failure {
            assert!(
                checked.errors() > 0 && checked.render(&r).contains(why),
                "{}",
                checked.render(&r)
            );
            return None;
        }
        assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
        let trees = typed_out::into_trees(&r, checked);
        let (fresh, _) = check_for_export(types, &r, 1, std.target(), None);
        assert_eq!(fresh.errors(), 0, "{}", fresh.render(&r));
        assert_eq!(trees, typed_out::into_trees(&r, fresh));
        Some(trees)
    };
    check(
        loaded,
        stored,
        client,
        &BACKEND,
        false,
        Some("injected preparation failure"),
    );
    let first = check(loaded, stored, client, &BACKEND, false, None);
    check(
        loaded,
        stored,
        &client.replace("second:", "spare:"),
        &BACKEND,
        false,
        None,
    );
    check(
        loaded,
        stored,
        client,
        &OTHER,
        false,
        Some("other evaluator"),
    );
    assert_eq!(CALLS.load(Ordering::Relaxed), 2);
    assert_eq!(first, check(loaded, stored, client, &BACKEND, true, None));
    assert_eq!(CALLS.load(Ordering::Relaxed), 3);
    // The helper keeps its name and signature but changes which
    // implementation the same producer selects for the same subject.
    let (changed, _) = replacement_library(2);
    let bytes = TypesPrefix::new(&changed, 2).encode_library().unwrap();
    let changed = StdPrefix::read_image(changed.write_image().unwrap().into()).unwrap();
    let types = LibrarySignatures::decode(bytes.into())
        .unwrap()
        .bind(&changed)
        .unwrap()
        // Deliberately attach the old executable. A transitive helper
        // changed, so the new program must still be recompiled.
        .with_toolchain_guest(image.into());
    let other = check(&changed, &types, client, &BACKEND, false, None);
    check_visits(first.as_ref().unwrap(), 1);
    check_visits(other.as_ref().unwrap(), 0);

    // A clean build has no stream or resident bodies. Its library
    // executable must nevertheless match independent fresh compilation.
    static CLEAN: MacroBackend = MacroBackend(|r, target, program| {
        assert!(program.toolchain_image().is_some());
        proverb_elab::macro_code::prepare(r, target, program)
    });
    let files = PackageSource::from_example(client);
    let parsed = parse_all(&files, 1);
    let r = proverb_resolve::resolve_beside(loaded, files, parsed, 1);
    let (clean, _) = CLEAN.check_for_export(stored, &r, 1, loaded.target(), None);
    assert_eq!(clean.errors(), 0, "{}", clean.render(&r));
    assert_eq!(Some(typed_out::into_trees(&r, clean)), first);

    // A one-digit change two calls below the entry leaves client text,
    // declarations and all source offsets intact. Share the cache even
    // across library switches. A restart drops only the resident rows.
    let mut memory = Memory(Default::default(), Some(Default::default()));
    for (std, prefix, expected, restart) in [
        (loaded, stored, &first, false),
        (loaded, stored, &first, true),
        (&changed, &types, &other, false),
        (loaded, stored, &first, false),
        (&changed, &types, &other, true),
        (loaded, stored, &first, true),
    ] {
        if restart {
            memory.1 = Some(Default::default());
        }
        let files = PackageSource::from_example(client);
        let parsed = parse_all(&files, 1);
        let r = proverb_resolve::resolve_beside(std, files, parsed, 1);
        assert_eq!(r.errors(), 0, "{}", r.render());
        let (checked, reuse) = BACKEND.check_and_stream(
            prefix,
            &r,
            1,
            std.target(),
            Some((&memory, false)),
            &|_, _| {},
        );
        assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
        assert_eq!(&Some(typed_out::into_trees(&r, checked)), expected);
        assert!(!memory.0.lock().unwrap().is_empty());
        memory.1 = reuse.resident;
    }
    assert_eq!(first, check(loaded, stored, client, &BACKEND, false, None));
    assert_eq!(CALLS.load(Ordering::Relaxed), 4);
    check_proof_revisions((loaded, stored), (&changed, &types));
}

// Both programs type-check. Require the right program and verify that
// its return refers to the final field proof even when local IDs shift.
fn check_proof_revisions(
    original: (&StdPrefix, &TypesPrefix),
    changed: (&StdPrefix, &TypesPrefix),
) {
    let source = "use std::logical::PartialEquiv;
#[derive(Model(derive(PartialEquiv)), PartialEq)]
struct Row { n: u32, flag: bool }";
    let mut memory = Memory(Default::default(), Some(Default::default()));
    for ((std, prefix), restart, count) in [
        (original, false, 6),
        (changed, false, 7),
        (original, true, 6),
        (changed, true, 7),
        (original, false, 6),
    ] {
        if restart {
            memory.1 = Some(Default::default());
        }
        let files = PackageSource::from_example(source);
        let parsed = parse_all(&files, 1);
        let r = proverb_resolve::resolve_beside(std, files, parsed, 1);
        assert_eq!(r.errors(), 0, "{}", r.render());
        let (warm, work) = check_for_export(prefix, &r, 1, std.target(), Some((&memory, false)));
        memory.1 = work.resident;
        assert_eq!(warm.errors(), 0, "{}", warm.render(&r));
        let trees = typed_out::into_trees(&r, warm);
        let (fresh, _) = check_for_export(prefix, &r, 1, std.target(), Some((&memory, true)));
        assert_eq!(fresh.errors(), 0, "{}", fresh.render(&r));
        assert_eq!(trees, typed_out::into_trees(&r, fresh));
        let mut methods = trees
            .iter()
            .map(|(_, t)| t.as_ref().unwrap())
            .filter(|t| t.path_of(t.path).ends_with("::eq"));
        let DeclKind::Fn(f) = &methods.next().unwrap().kind else {
            panic!("missing method")
        };
        let body = f.body.as_ref().unwrap();
        assert_eq!(body.stmts.len(), count);
        let proverb_typed::Stmt::Let { pat, .. } = &body.stmts[count - 2] else {
            panic!("missing proof binding")
        };
        let proverb_typed::PatKind::Bind { local, .. } = &pat.kind else {
            panic!("missing proof local")
        };
        let ExprKind::Giving { entries, .. } = &body.tail.as_ref().unwrap().kind else {
            panic!("missing proof return")
        };
        let [proverb_typed::Entry::Given(proof)] = entries.as_slice() else {
            panic!("missing written proof")
        };
        assert_eq!(&proof.kind, &ExprKind::Local(*local));
        assert!(methods.next().is_none());
    }
}

fn check_visits(trees: &[typed_out::Export], projected: usize) {
    let mut visits = 0;
    let mut calls = 0;
    for (_, t) in trees {
        let t = t.as_ref().unwrap();
        let DeclKind::Fn(f) = &t.kind else { continue };
        if !t.path_of(t.path).ends_with("::visit") {
            continue;
        }
        visits += 1;
        let expr = f.body.as_ref().unwrap().tail.as_ref().unwrap();
        if let ExprKind::Call { args, .. } = &expr.kind {
            assert_eq!(args.len(), 4);
            calls += 1;
        }
    }
    assert_eq!((visits, calls), (2, projected));
}

fn check_field_edits(
    std: &StdPrefix,
    types: &TypesPrefix,
    loaded: &StdPrefix,
    stored: &TypesPrefix,
    client: String,
) {
    let mut memory = Memory(Default::default(), Some(Default::default()));
    for (source, projected) in [
        (client.clone(), 1),
        (client.replace("second:", "spare:"), 0),
        (client.clone(), 1),
    ] {
        let mut results = Vec::new();
        for (std, types, cache) in [(std, types, false), (loaded, stored, true)] {
            let files = PackageSource::from_example(&source);
            let parsed = parse_all(&files, 1);
            let r = proverb_resolve::resolve_beside(std, files, parsed, 1);
            assert_eq!(r.errors(), 0, "{}", r.render());
            let (c, reuse) = check_for_export(
                types,
                &r,
                2,
                std.target(),
                cache.then_some((&memory, false)),
            );
            if cache {
                memory.1 = reuse.resident;
            }
            assert_eq!(c.errors(), 0, "{}", c.render(&r));
            let trees = typed_out::into_trees(&r, c);
            check_visits(&trees, projected);
            results.push(trees);
        }
        assert_eq!(results[0], results[1]);
    }
}

#[test]
fn computed_producer_in_std_survives_library_reload() {
    let (std, client) = replacement_library(1);
    let types = TypesPrefix::new(&std, 2);
    let bytes = types.encode_library().unwrap();
    assert!(bytes == TypesPrefix::new(&std, 1).encode_library().unwrap());
    let loaded = StdPrefix::read_image(std.write_image().unwrap().into()).unwrap();
    let image = proverb_elab::macro_code::checked_guest_image(
        std.resolved(),
        std.target(),
        &types.library_macro_runs().unwrap().unwrap(),
    )
    .unwrap();
    let stored = LibrarySignatures::decode(bytes.into())
        .unwrap()
        .bind(&loaded)
        .unwrap()
        .with_toolchain_guest(image.clone().into());
    let files = PackageSource::from_example(
        "use std::cmp::Flag; #[derive(!Discard, Flag)] struct Linear {} fn client(x: &Linear) -> bool { x.flag() }",
    );
    let parsed = parse_all(&files, 1);
    let r = proverb_resolve::resolve_beside(&loaded, files, parsed, 1);
    assert_eq!(r.errors(), 0, "{}", r.render());
    let c = proverb_types::check_beside_prefix(&stored, &r, 1, true, loaded.target());
    assert_eq!(c.errors(), 0, "{}", c.render(&r));
    check_preparation(&loaded, &stored, &client, image);
    check_field_edits(&std, &types, &loaded, &stored, client);
    check_equality_edits(&std, &types, &loaded, &stored);
    check_free_function_edits(&loaded, &stored, "");
    check_free_function_edits(
        &loaded,
        &stored,
        "use std::macros::Expr;
fn bump(x: u32) -> u32 { x.wrapping_add(1u32) }
fn next(x: u32) -> u32 { bump(x) }
macro fn answer() -> Expr<u32> { `$(next(42u32))` }
fn local() -> u32 { answer!() }
",
    );
    check_shared_views(&loaded, &stored);
    check_custom_edits(&loaded, &stored);
    check_equality(&loaded, &stored);
}

// Adding a client function cannot change the definition, field list or
// available implementations seen by this library producer.
fn check_free_function_edits(std: &StdPrefix, types: &TypesPrefix, local: &str) {
    let mut session = proverb_resolve::ResolutionSession::default();
    let mut memory = Memory(Default::default(), Some(Default::default()));
    let mut source = String::from(
        "use std::logical::PartialEquiv;
#[derive(Model(derive(PartialEquiv)), PartialEq)]
pub struct Row { n: u32, flag: bool }
fn equal(a: &Row, b: &Row) -> bool { a == b }
",
    );
    source.insert_str(0, local);
    for i in 0..64 {
        source.push_str(&format!("fn spare_{i}() -> u32 {{ {i}u32 }}\n"));
    }
    let added = format!("{source}fn added(a: &Row) -> bool {{ a == a }}\n");
    let helper = source.replace("wrapping_add(1u32)", "wrapping_add(2u32)");
    let template = helper.replace("next(42u32)", "next(40u32)");
    let mut steps = vec![("initial", &source), ("add", &added), ("remove", &source)];
    if !local.is_empty() {
        assert_ne!(helper, source);
        assert_ne!(template, helper);
        steps.extend([
            ("helper", &helper),
            ("template", &template),
            ("restore", &source),
        ]);
    }
    for (label, text) in steps {
        let (r, _) = session.resolve(std, super::live_module(text), 1);
        assert_eq!(r.errors(), 0, "{}", r.render());
        memory.1.as_mut().unwrap().advance(&r, 2, |_| false);
        let (warm, reuse) = check_for_export(types, &r, 2, std.target(), Some((&memory, false)));
        assert_eq!(warm.errors(), 0, "{}", warm.render(&r));
        let mut inputs = super::live_module(text);
        session.address(&mut inputs);
        let clean = inputs.resolve(Some(std), 1);
        let (fresh, _) = check_for_export(types, &clean, 1, std.target(), None);
        assert_eq!(warm.render(&r), fresh.render(&clean));
        let mut got = typed_out::into_trees(&r, warm);
        let mut expected = typed_out::into_trees(&clean, fresh);
        for trees in [&mut got, &mut expected] {
            trees.sort_by_cached_key(|(file, tree)| {
                let t = tree.as_ref().unwrap();
                (*file, t.node.0, t.path_of(t.path).to_string())
            });
        }
        assert_eq!(got.len(), expected.len());
        for (a, b) in got.iter().zip(&expected) {
            assert_eq!(a, b);
        }
        if label != "initial" {
            let saved = reuse.resident.as_ref().unwrap();
            // Changing the expression producer or its transitive helper
            // must not run the independent library declaration producer.
            let body_edit = matches!(label, "helper" | "template" | "restore");
            // The local macro's checked body must survive its helper edit.
            // The evaluated result still changes and must be placed again.
            if label == "helper" {
                assert_eq!(reuse.bodies.recomputed, 1, "only bump changed");
            }
            let limit = if body_edit { 4 } else { 2 };
            assert!(
                saved.sparse && saved.visited <= limit,
                "{label} visited {}",
                saved.visited
            );
            let expected = if body_edit { 1 } else { 0 };
            assert_eq!(reuse.macros.evaluations, expected, "{label}");
            assert_eq!(reuse.macros.placements, expected, "{label}");
        }
        memory.1 = reuse.resident;
    }
}

// The producer reads the field count. Names, concrete types and evidence
// belong to placement and must be rebound even on a shared guest result.
fn check_shared_views(std: &StdPrefix, types: &TypesPrefix) {
    let cache = Memory::default();
    let source = "use std::logical::PartialEquiv;
#[derive(Model(derive(PartialEquiv)))]
struct Opaque { x: u32 }
#[derive(Model(derive(PartialEquiv)), PartialEq)]
struct First { key: u32, flag: bool }
#[derive(Model(derive(PartialEquiv)), PartialEq)]
struct Second { active: bool, value: u64 }
#[derive(Model(derive(PartialEquiv)), PartialEq)]
struct Pair { left: First, right: Second }
";
    let wider = source.replace("value: u64", "value: u64, extra: bool");
    let changed = source.replace("value: u64", "other: First");
    let missing = source.replace("value: u64", "value: Opaque");
    for (text, views) in [
        (source, 1),
        (source, 1),
        (&changed, 1),
        (&wider, 2),
        (&missing, 1),
        (source, 1),
    ] {
        let files = PackageSource::from_example(text);
        let parsed = parse_all(&files, 1);
        let r = proverb_resolve::resolve_beside(std, files, parsed, 1);
        assert_eq!(r.errors(), 0, "{}", r.render());
        let (warm, reuse) = proverb_elab::macro_code::BACKEND.check_for_export(
            types,
            &r,
            2,
            std.target(),
            Some((&cache, false)),
        );
        let (fresh, _) = check_for_export(types, &r, 1, std.target(), None);
        assert_eq!(reuse.macros.evaluations, views, "{text}");
        assert_eq!(warm.render(&r), fresh.render(&r));
        if text == missing {
            let errors: Vec<_> = warm
                .files
                .iter()
                .flat_map(|f| &f.diags)
                .filter(|d| !d.is_warning())
                .collect();
            assert_eq!(errors.len(), 1, "{}", warm.render(&r));
            assert_eq!(errors[0].code.0, 271);
            assert_eq!(
                errors[0].primary.span.start as usize,
                text.find("value: Opaque").unwrap()
            );
        } else {
            assert_eq!(warm.errors(), 0, "{}", warm.render(&r));
            let actual = typed_out::into_trees(&r, warm);
            assert_eq!(actual, typed_out::into_trees(&r, fresh));
            assert_eq!(
                actual
                    .iter()
                    .filter(|(_, result)| {
                        let decl = result.as_ref().unwrap();
                        decl.path_of(decl.path).ends_with("::eq")
                    })
                    .count(),
                3
            );
        }
    }
}

fn check_equality_edits(
    std: &StdPrefix,
    types: &TypesPrefix,
    loaded: &StdPrefix,
    stored: &TypesPrefix,
) {
    let mut memory = Memory(Default::default(), Some(Default::default()));
    for (fields, restart) in [
        ("n: u32", false),
        ("n: u32, flag: bool", false),
        ("n: u32, flag: bool", true),
        ("", false),
        ("n: u32", true),
    ] {
        if restart {
            memory.1 = None;
        }
        let source = format!(
            "use std::logical::PartialEquiv;
#[derive(Model(derive(PartialEquiv)), PartialEq)]
struct Row {{ {fields} }}
fn equal(left: &Row, right: &Row) -> bool {{ left == right }}"
        );
        let mut results = Vec::new();
        for (std, types, cache) in [(std, types, false), (loaded, stored, true)] {
            let files = PackageSource::from_example(&source);
            let parsed = parse_all(&files, 1);
            let r = proverb_resolve::resolve_beside(std, files, parsed, 1);
            assert_eq!(r.errors(), 0, "{}", r.render());
            let (c, reuse) = check_for_export(
                types,
                &r,
                2,
                std.target(),
                cache.then_some((&memory, false)),
            );
            if cache {
                memory.1 = reuse.resident;
            }
            assert_eq!(c.errors(), 0, "{}", c.render(&r));
            let trees = typed_out::into_trees(&r, c);
            assert_eq!(
                trees
                    .iter()
                    .filter(|(_, tree)| {
                        let t = tree.as_ref().unwrap();
                        t.path_of(t.path).ends_with("::eq")
                    })
                    .count(),
                1
            );
            results.push(trees);
        }
        assert_eq!(results[0], results[1]);
    }
}

const CUSTOM: &str = include_str!("custom-equality.prvb");

fn check_custom_edits(std: &StdPrefix, types: &TypesPrefix) {
    let mut session = proverb_resolve::ResolutionSession::default();
    let mut memory = Memory(Default::default(), Some(Default::default()));
    let changed = CUSTOM
        .replace(".id)", ".display)")
        .replace("self.id.", "self.display.");
    let mut missing = CUSTOM.to_string();
    missing.replace_range(
        missing.find("impl PartialEq for Key").unwrap()..missing.find("#[derive").unwrap(),
        "",
    );
    for text in [CUSTOM, &changed, &missing, CUSTOM] {
        let (r, _) = session.resolve(std, super::live_module(text), 1);
        assert_eq!(r.errors(), 0, "{}", r.render());
        memory
            .1
            .get_or_insert_with(Default::default)
            .advance(&r, 2, |_| false);
        static BACKEND: proverb_types::MacroBackend =
            proverb_types::MacroBackend(proverb_elab::macro_code::prepare);
        let (warm, reuse) = BACKEND.check_and_stream(
            types,
            &r,
            1,
            std.target(),
            Some((&memory, false)),
            &|_, _| {},
        );
        let mut inputs = super::live_module(text);
        session.address(&mut inputs);
        let clean = inputs.resolve(Some(std), 1);
        let (fresh, _) = check_for_export(types, &clean, 1, std.target(), None);
        assert_eq!(warm.render(&r), fresh.render(&clean));
        if text == missing {
            assert_eq!(warm.errors(), 1, "{}", warm.render(&r));
            let d = warm
                .files
                .iter()
                .flat_map(|f| &f.diags)
                .find(|d| !d.is_warning())
                .unwrap();
            assert_eq!(d.code.0, 271);
            assert_eq!(d.message, "field `key` requires `PartialEq`");
            let at = d.primary.span;
            assert_eq!(&text[at.start as usize..at.end as usize], "key");
            assert_eq!(at.start as usize, text.find("key: Key").unwrap());
            assert_eq!(d.primary.text, "required by macro `attach`");
            let at = d.secondary[0].span;
            assert_eq!(&text[at.start as usize..at.end as usize], "Same");
            assert_eq!(at.start as usize, text.find("Same)]").unwrap());
        } else {
            assert_eq!(warm.errors(), 0, "{}", warm.render(&r));
        }
        memory.1 = reuse.resident;
    }
}

fn check_equality(loaded: &StdPrefix, stored: &TypesPrefix) {
    // A library with producers may still be consumed without any evaluator.
    let files = PackageSource::from_example("fn main() -> u32 { 0u32 }");
    let parsed = parse_all(&files, 1);
    let r = proverb_resolve::resolve_beside(loaded, files, parsed, 1);
    let cold = proverb_types::check_with_prefix(stored, &r, 2, true, loaded.target());
    assert_eq!(cold.errors(), 0, "{}", cold.render(&r));
    let checked = proverb_types::check_beside_prefix(stored, &r, 1, true, loaded.target());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&r));

    use proverb_core::chapter13 as c;
    use proverb_elab::from_source::{chapter13_program_after, stored_std_library};
    // All search for the comparison lemmas belongs to the library.
    // A placed return or a call of the step must carry its own proof.
    struct Written;
    impl c::check::Search for Written {
        // A local alias of an explicit proof still needs its proposition.
        // Reject any missing term that would require proof synthesis.
        fn stated(
            &self,
            context: c::check::SearchContext<'_, '_>,
            st: &mut proverb_store::terms::Store,
            locals: &[(String, c::LogicalTy)],
            value: &c::Tm,
        ) -> Option<(c::Tm, Vec<(u32, c::Tm)>)> {
            let (prop, fills) =
                proverb_elab::from_typed::FactSearch.stated(context, st, locals, value)?;
            assert!(fills.is_empty(), "unexpected proof completion: {fills:?}");
            Some((prop, fills))
        }
        fn solve(
            &self,
            _: c::check::SearchContext<'_, '_>,
            _: &mut proverb_store::terms::Store,
            _: &[(String, c::LogicalTy)],
            _: &c::LogicalTy,
        ) -> Option<c::Tm> {
            panic!("unexpected proof search in the client")
        }
    }
    let st = &mut c::new_store();
    let (library, env) = stored_std_library(st, &r, &cold, 2).unwrap();
    assert!(!library.fns.iter().any(|(name, _)| name == "std::cmp::pair"));
    let kernel = c::kernel::LibraryKernel::admit(st, &library).unwrap();

    assert!(
        !library
            .fns
            .iter()
            .any(|(name, _)| name == "foundation::cmp::attach")
    );
    // The runtime method has no logical content. Its trait interface
    // still needs the receiver's model image. Check both routes against
    // the same library and keep self recursion as the passing control.
    let written = r#"trait Inspect { fn ok(&self) -> bool; }
#[derive(!Discard)]
struct A { b: Option<Box<B, Malloc>> }
#[derive(!Discard)]
struct B { a: Option<Box<A, Malloc>> }
impl Inspect for A { fn ok(&self) -> bool { true } }"#;
    let generated = r#"// file: dep/lib.prvb
use std::macros::{Struct, Impl, Var};
pub trait Inspect { fn ok(&self) -> bool; }
macro fn inspect<S: ?Discard>(s: Struct<S>) -> Impl<S: Inspect> {
    let me: Var<S> = Var::receiver();
    `impl Inspect for S { fn ok(&$me) -> bool { true } }`
}
derive Inspect using inspect;
// file: app/main.prvb
use dep::Inspect;
#[derive(Inspect)]
struct Before {}
#[derive(!Discard, Inspect)]
struct A { b: Option<Box<B, Malloc>> }
#[derive(!Discard)]
struct B { a: Option<Box<A, Malloc>> }
#[derive(Inspect)]
struct After {}"#;
    for (source, derived) in [(written, false), (generated, true)] {
        for mutual in [false, true] {
            let text = if mutual {
                source.to_owned()
            } else {
                source.replace("Box<B,", "Box<A,")
            };
            let files = PackageSource::from_example(&text);
            let parsed = parse_all(&files, 1);
            let r = proverb_resolve::resolve_beside(loaded, files, parsed, 1);
            assert_eq!(r.errors(), 0, "{}", r.render());
            let (checked, _) = check_for_export(stored, &r, 2, loaded.target(), None);
            assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
            match chapter13_program_after(st, &r, &checked, &env, &library) {
                Err(stop) => {
                    assert!(
                        mutual && !stop.internal && stop.at.is_some(),
                        "{}",
                        stop.why
                    );
                    assert!(
                        stop.why.contains("without a model or snapshot"),
                        "{}",
                        stop.why
                    );
                    let (file, diagnostic) = proverb_elab::diagnostics::elaboration_with_derives(
                        &stop,
                        &r,
                        &checked.sigs.derive_sites(),
                    )
                    .unwrap_or_else(|e| panic!("{}", e.message));
                    if derived {
                        // The same quote is also used by Before and After.
                        assert_eq!(r.world.files[file as usize].source().name, "dep/lib.prvb");
                        let [request] = diagnostic.related.as_slice() else {
                            panic!("missing or ambiguous derive request for {stop:?}");
                        };
                        assert_eq!(request.file, "app/main.prvb");
                        assert_eq!((request.line, request.column), (4, 20));
                        assert_eq!(request.label, "implementation requested here");
                    } else {
                        assert!(diagnostic.related.is_empty());
                    }
                }
                Ok((mut program, _)) => {
                    Checked13::filling_after(st, &mut program, &Written, Some(&kernel)).unwrap();
                }
            }
        }
    }
    let client = r#"use std::logical::PartialEquiv;
use std::cmp::{PartialEq as Same, compare_next};
#[derive(Model(derive(PartialEquiv)), Same)]
struct Empty {}
#[derive(Model(derive(PartialEquiv)), Same)]
struct Pair { count: u32, enabled: bool }

#[derive(Model(derive(PartialEquiv)), Same)]
struct One { flag: bool }
#[derive(Model(derive(PartialEquiv)), Same)]
struct Wide { x: u32, flag: bool, n: u64, y: u32 }
fn compare(a: &Wide, b: &Wide) -> (r: bool) gives(@(r <==> a == b)) {
    let r0 # h0 = a.x.eq(&b.x);
    let p0: Prop = a.x == b.x;
    let r1 # h1 = compare_next(p0, r0, h0, &a.flag, &b.flag);
    let p1: Prop = p0 && a.flag == b.flag;
    let r2 # h2 = compare_next(p1, r1, h1, &a.n, &b.n);
    let p2: Prop = p1 && a.n == b.n;
    let r3 # h3 = compare_next(p2, r2, h2, &a.y, &b.y);
    return r3 # (h3);
}
fn main() -> u32 {
    let row = Wide { x: 1u32, flag: true, n: 2u64, y: 3u32 };
    let last = Wide { x: 1u32, flag: true, n: 2u64, y: 4u32 };
    let one = One { flag: true };
    let zero = One { flag: false };
    if one != one || one == zero || row != row || row == last { return 0u32; }
    if !compare(&row, &row) || compare(&row, &last) { return 0u32; }
    let first = Empty {};
    let second = Empty {};
    let p = Pair { count: 2u32, enabled: true };
    let q = Pair { count: 2u32, enabled: true };
    let a = Pair { count: 1u32, enabled: true };
    let b = Pair { count: 2u32, enabled: false };
    if first == second && !first.ne(&second) && p == q && p != a && p != b && !p.ne(&q) {
        43u32
    } else { 0u32 }
}"#;
    let files = PackageSource::from_example(client);
    let parsed = parse_all(&files, 1);
    let r = proverb_resolve::resolve_beside(loaded, files, parsed, 1);
    assert_eq!(r.errors(), 0, "{}", r.render());
    let (c, _) = check_for_export(stored, &r, 2, loaded.target(), None);
    assert_eq!(c.errors(), 0, "{}", c.render(&r));
    let trees = typed_out::into_trees(&r, c);
    let mut eq = trees
        .iter()
        .map(|(_, t)| t.as_ref().unwrap())
        .filter(|d| d.path_of(d.path).ends_with("::eq"));
    for _ in 0..4 {
        let method = eq.next().unwrap();
        assert!(
            r.world
                .file(proverb_resolve::FileId(method.file))
                .text
                .contains("derive PartialEq using attach")
        );
    }
    assert!(eq.next().is_none());
    use proverb_erase::chapter13::{Checked13, Specialization, erase_with};
    let mut run = |r: &proverb_resolve::Resolved| {
        let checked = proverb_types::check_beside_prefix_using(
            stored,
            r,
            2,
            true,
            loaded.target(),
            Some(proverb_elab::macro_code::prepare),
        );
        assert_eq!(checked.errors(), 0, "{}", checked.render(r));
        let (mut program, _) = chapter13_program_after(st, r, &checked, &env, &library)
            .map_err(|s| s.why)
            .unwrap();
        let checked = Checked13::filling_after(st, &mut program, &Written, Some(&kernel)).unwrap();
        let erased = erase_with(
            &checked,
            loaded.target(),
            Specialization::AlwaysSpecialize,
            2,
        )
        .unwrap();
        let entry = erased
            .functions
            .iter()
            .position(|f| f.name == "example::main")
            .unwrap();
        proverb_eval::run(
            &erased,
            entry,
            proverb_eval::Budget {
                steps: 100_000,
                ..Default::default()
            },
        )
        .0
    };
    let expect_success = |value| {
        assert!(matches!(value, Ok(proverb_eval::Val::Int(43))), "{value:?}");
    };
    expect_success(run(&r));
    let mut run_source = |text: &str| {
        let files = PackageSource::from_example(text);
        let parsed = parse_all(&files, 1);
        let resolved = proverb_resolve::resolve_beside(loaded, files, parsed, 1);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        run(&resolved)
    };
    // Expression templates see published implementations even when the
    // macro computes its result by binding the quote to a local first.
    let expressions = r#"use std::logical::PartialEquiv;
use std::macros::Expr;
#[derive(Model(derive(PartialEquiv)), PartialEq)]
struct Row { n: u32, flag: bool }
fn identity(x: Expr<bool>) -> Expr<bool> { x }
fn relay(x: Expr<bool>) -> Expr<bool> { identity(x) }
macro fn direct(a: Expr<Row>, b: Expr<Row>) -> Expr<bool> { `$a == $b` }
macro fn computed(a: Expr<Row>, b: Expr<Row>) -> Expr<bool> {
    let result: Expr<bool> = `$a == $b`;
    relay(result)
}
fn main() -> u32 {
    let x = Row { n: 1u32, flag: true };
    let y = Row { n: 1u32, flag: false };
    if direct!(x, x) && !direct!(x, y) && computed!(x, x) && !computed!(x, y) {
        43u32
    } else { 0u32 }
}"#;
    expect_success(run_source(expressions));
    // Adding an unrelated local derive must not pull the comparison
    // into the declaring closure. Both stages need relay and identity.
    let local = r#"use std::macros::{Struct, Impl, Var};
pub trait Inspect { fn ok(&self) -> bool; }
macro fn inspect<S: ?Discard>(s: Struct<S>) -> Impl<S: Inspect> {
    let me: Var<S> = Var::receiver();
    let yes: Expr<bool> = `true`;
    let ok: Expr<bool> = relay(yes);
    `impl Inspect for S { fn ok(&$me) -> bool { $ok } }`
}
derive Inspect using inspect;
#[derive(Inspect)]
struct Before {}
"#;
    let mixed = format!("{local}{expressions}");
    expect_success(run_source(&mixed));
    for text in [expressions, &mixed] {
        let missing = text.replace(", PartialEq)]", ")]");
        let files = PackageSource::from_example(&missing);
        let parsed = parse_all(&files, 1);
        let r = proverb_resolve::resolve_beside(loaded, files, parsed, 1);
        assert_eq!(r.errors(), 0, "{}", r.render());
        let (c, _) = check_for_export(stored, &r, 2, loaded.target(), None);
        let report = c.render(&r);
        assert!(
            report.contains("error[P0206]: `==` is not defined for `Row`"),
            "{report}"
        );
    }
    // The field's model ignores display. The derived comparison must
    // call its handwritten eq and use its proof, even in a later step.
    expect_success(run_source(CUSTOM));
    // Compare through both generated methods, then consume both inputs.
    // Neither the subject nor its fields supply Discard evidence.
    let linear = r#"use std::logical::PartialEquiv;
use std::cmp::PartialEq;
#[derive(!Discard, Model(derive(PartialEquiv)), PartialEq)]
struct Linear { x: u32, flag: bool }
#[derive(!Discard, Model(derive(PartialEquiv)), PartialEq)]
struct Holder { left: Linear, right: Linear }
fn make(n: u32) -> Holder {
    Holder { left: Linear { x: 1u32, flag: false }, right: Linear { x: n, flag: true } }
}
fn consume(h: Holder) -> u32 {
    let Holder { left, right } = h;
    let Linear { x: a, flag: _ } = left;
    let Linear { x: b, flag: _ } = right;
    a.wrapping_add(b)
}
fn main() -> u32 {
    let a = make(41u32);
    let b = make(42u32);
    let ok = a == a && a != b;
    let x = consume(a);
    let y = consume(b);
    if ok && x == 42u32 { y } else { 0u32 }
}
"#;
    expect_success(run_source(linear));

    // A comparison that never returns makes evaluation order observable.
    // Only the first field changes between these two bounded runs.
    let probe = r#"use std::logical::PartialEquiv;
pub struct Guard {}
impl Model for Guard {
    type M = Nat;
    logic fn model(s: Snap<Guard>) -> Nat { 0 }
}
impl PartialEq for Guard {
    fn eq(&self, other: &Self) -> (r: bool) gives(@(r <==> self == other)) {
        loop {}
    }
}
#[derive(Model(derive(PartialEquiv)), PartialEq)]
struct Pair { first: bool, last: Guard }
fn main() -> u32 {
    let a = Pair { first: true, last: Guard {} };
    let b = Pair { first: false, last: Guard {} };
    if a == b { 0u32 } else { 43u32 }
}"#;
    expect_success(run_source(probe));
    let reached = run_source(&probe.replace("first: false", "first: true"));
    assert!(
        matches!(
            reached,
            Err(proverb_eval::Stop::Over(proverb_eval::Bound::Steps))
        ),
        "{reached:?}"
    );
    // A model that forgets enabled cannot justify structural equality.
    // The error must be on the placed proof in the library.
    let wrong_model = client.replace(
        "#[derive(Model(derive(PartialEquiv)), Same)]\nstruct Pair { count: u32, enabled: bool }",
        r#"#[derive(Same)]
struct Pair { count: u32, enabled: bool }
impl Model for Pair {
    type M = Nat;
    logic fn model(s: Snap<Pair>) -> Nat { u32::model(s.count) }
}"#,
    );
    assert_ne!(wrong_model, client);
    let wrong_last = client.replace("&a.y, &b.y", "&a.x, &b.x");
    for (wrong, site) in [(wrong_model, "$v # ($p)"), (wrong_last, "return r3 # (h3)")] {
        let files = PackageSource::from_example(&wrong);
        let parsed = parse_all(&files, 1);
        let r = proverb_resolve::resolve_beside(loaded, files, parsed, 1);
        let checked = proverb_types::check_beside_prefix_using(
            stored,
            &r,
            2,
            true,
            loaded.target(),
            Some(proverb_elab::macro_code::prepare),
        );
        assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
        match chapter13_program_after(st, &r, &checked, &env, &library) {
            Err(stop) => panic!("{}", stop.why),
            Ok((mut program, origins)) => {
                let err = Checked13::filling_after(st, &mut program, &Written, Some(&kernel))
                    .err()
                    .unwrap();
                let (file, diagnostic) = proverb_elab::diagnostics::rejection_with_derives(
                    &err,
                    &origins,
                    &r.world.files,
                    &checked.sigs.derive_sites(),
                )
                .ok()
                .unwrap();
                assert_eq!(diagnostic.code.0, 312, "{diagnostic:?}");
                if site == "$v # ($p)" {
                    let [request] = diagnostic.related.as_slice() else {
                        panic!("{diagnostic:?}")
                    };
                    assert_eq!(request.text, "#[derive(Same)]");
                    assert_eq!(&request.text[request.from..request.to], "Same");
                } else {
                    assert!(diagnostic.related.is_empty());
                }
                let source = &r.world.file(proverb_resolve::FileId(file)).text;
                let span = diagnostic.primary.span;
                assert_eq!(&source[span.start as usize..span.end as usize], site);
            }
        }
    }
}

#[test]
fn payload_evidence_survives_library_reload_and_tracks_shape_edits() {
    let mut foundation = proverb_resolve::foundation();
    let (_, text) = foundation
        .files
        .iter_mut()
        .find(|(path, _)| path.ends_with("cmp/mod.prvb"))
        .unwrap();
    let (lemmas, _) = include_str!("pair-derive.prvb")
        .split_once("macro fn attach<")
        .unwrap();
    let producer = include_str!("enum-derive.prvb");
    let (base, _) = text.split_once("use foundation::macros::").unwrap();
    *text = format!("{base}\n{lemmas}\n{producer}").into();
    let mut library = proverb_resolve::standard();
    let (_, clone) = library
        .files
        .iter_mut()
        .find(|(path, _)| path.ends_with("clone.prvb"))
        .unwrap();
    let builder = include_str!("clone-derive.prvb");
    let (base, _) = clone.split_once("use std::macros::").unwrap();
    let (_, builder) = builder.split_once("use std::macros::").unwrap();
    let (builder, _) = builder.split_once("impl Clone for u32").unwrap();
    *clone = format!("{base}\nuse std::macros::{builder}").into();
    let std = StdPrefix::from_library_sources(foundation, library);
    assert_eq!(std.resolved().errors(), 0, "{}", std.resolved().render());
    let types = TypesPrefix::new(&std, 2);
    let bytes = types.encode_library().unwrap();
    let loaded = StdPrefix::read_image(std.write_image().unwrap().into()).unwrap();
    let image = proverb_elab::macro_code::checked_guest_image(
        std.resolved(),
        std.target(),
        &types.library_macro_runs().unwrap().unwrap(),
    )
    .unwrap();
    let stored = LibrarySignatures::decode(bytes.into())
        .unwrap()
        .bind(&loaded)
        .unwrap()
        .with_toolchain_guest(image.into());
    let mut memory = Memory(Default::default(), Some(Default::default()));
    let initial = "enum Event<T> { Idle, Next(T, u32) }";
    for (subject, restart) in [
        (initial, false),
        ("enum Event<T> { Idle, Next(T, bool) }", false),
        ("enum Event<T> { Idle, Next(T, bool) }", true),
        ("enum Event<T> { Next(T, bool), Idle }", false),
        ("enum Event<T> { Next(T), Idle }", true),
        ("struct Event<T> { item: T, valid: bool }", false),
        ("struct Event<T> { item: T, valid: bool }", true),
        (initial, true),
    ] {
        if restart {
            memory.1 = None;
        }
        let source = format!(
            "use std::logical::PartialEquiv;
#[derive(Model(derive(PartialEquiv)), PartialEq, Clone)]
{subject}
fn equal(a: &Event<u32>, b: &Event<u32>) -> bool {{ a.clone() == b }}"
        );
        let mut results = Vec::new();
        for (prefix, signatures, reuse) in [(&std, &types, false), (&loaded, &stored, true)] {
            let files = PackageSource::from_example(&source);
            let parsed = parse_all(&files, 1);
            let r = proverb_resolve::resolve_beside(prefix, files, parsed, 1);
            assert_eq!(r.errors(), 0, "{}", r.render());
            let (checked, state) = check_for_export(
                signatures,
                &r,
                2,
                prefix.target(),
                reuse.then_some((&memory, false)),
            );
            assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
            if reuse {
                memory.1 = state.resident;
            }
            let trees = typed_out::into_trees(&r, checked);
            for method in ["::eq", "::clone"] {
                assert_eq!(
                    trees
                        .iter()
                        .filter(|(_, tree)| {
                            let t = tree.as_ref().unwrap();
                            t.path_of(t.path).ends_with(method)
                        })
                        .count(),
                    1,
                    "{method}"
                );
            }
            results.push(trees);
        }
        assert_eq!(results[0], results[1], "{subject}, restart={restart}");
    }
}

#[test]
fn guest_array_index_requires_the_actual_std_projection() {
    let source = r#"use std::macros::{Struct, Impl};
use std::logical::PartialEquiv; use std::logical::Equiv; #[derive(Copy, Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Literal, Structural)]
struct Options { values: [u32; 2] }
macro fn read<S>(_s: Struct<S>, o: Options) -> Impl<S> {
    let value = o.values[1usize];
    `impl S { fn answer() -> u32 { $value } }`
}
#[derive(read(values = [1u32, 43u32]))]
struct P { x: u32 }
fn main() -> u32 { P::answer() }"#;
    let (r, checked) = super::after_prefix(PackageSource::from_example(source));
    assert_eq!(r.errors(), 0, "{}", r.render());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
    let mut standard = proverb_resolve::standard();
    let lend = "let slot = &self.project_element(i);";
    let (_, text) = standard
        .files
        .iter_mut()
        .find(|(_, text)| text.contains(lend))
        .unwrap();
    let mut changed = text.to_string();
    changed.insert_str(changed.rfind(lend).unwrap(), "let _work = self.len(); ");
    *text = changed.into();
    let std = StdPrefix::from_library_sources(proverb_resolve::foundation(), standard);
    let types = TypesPrefix::new(&std, 1);
    let extracted = source.replace("o.values[1usize]", "slot(&o)").replace(
        "macro fn read",
        "fn slot(o: &Options) -> u32 { o.values[1usize] }\nmacro fn read",
    );
    for program in [source, &extracted] {
        let files = PackageSource::from_example(program);
        let parsed = parse_all(&files, 1);
        let r = proverb_resolve::resolve_beside(&std, files, parsed, 1);
        assert_eq!(r.errors(), 0, "{}", r.render());
        let (checked, _) = check_for_export(&types, &r, 1, std.target(), None);
        let message = checked.render(&r);
        assert!(
            checked.errors() > 0 && message.contains("without an exact element projection"),
            "{message}"
        );
    }
}

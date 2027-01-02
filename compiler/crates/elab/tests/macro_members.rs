//! Member computation must use the same guest evaluator as the driver.
//! Test both the live and serialized cache against fresh checked trees.
use proverb_resolve::{PackageSource, parse_all};
use proverb_types::{check_for_export_using, codes, typed_out};
fn prefix() -> &'static (proverb_resolve::StdPrefix, proverb_types::TypesPrefix) {
    static PREFIX: std::sync::OnceLock<(proverb_resolve::StdPrefix, proverb_types::TypesPrefix)> =
        std::sync::OnceLock::new();
    PREFIX.get_or_init(|| {
        let std = proverb_resolve::StdPrefix::new(proverb_target::Target::host(), 0);
        let types = proverb_types::TypesPrefix::new(&std, 0);
        (std, types)
    })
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

fn check_for_export(
    prefix: &proverb_types::TypesPrefix,
    resolved: &proverb_resolve::Resolved,
    threads: usize,
    target: proverb_target::Target,
    cache: Option<(&dyn SourceCache, bool)>,
) -> (proverb_types::Checked, proverb_types::SourceReuse) {
    check_for_export_using(
        prefix,
        resolved,
        threads,
        target,
        cache,
        Some(proverb_elab::macro_code::prepare),
    )
}
fn after_prefix(
    sources: Vec<PackageSource>,
) -> (proverb_resolve::Resolved, proverb_types::Checked) {
    let (std, types) = prefix();
    let parsed = parse_all(&sources, 1);
    let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
    let (checked, _) = check_for_export(types, &resolved, 1, proverb_target::Target::host(), None);
    (resolved, checked)
}
const GETTERS: &str = r#"// file: dep/lib.prvb
use std::macros::{Impl, Struct, concat};
pub macro fn getters<S>(s: Struct<S>) -> Impl<S> {
    `impl S { $for f in s.fields { fn $(concat("get_", f.name))(&self) -> &$(f.ty) { &self.$f } } }`
}
// file: app/main.prvb
use dep::getters;
#[derive(getters)] struct P { x: u32, y: bool }
#[derive(getters)] struct Q { x: bool }
#[derive(getters)] struct Empty {}
fn f(p: &P) -> (&u32, &bool) { (p.get_x(), p.get_y()) }
fn g(q: &Q) -> bool { q.get_x() }
"#;

#[test]
fn declaring_repeated_members_have_stable_names_and_current_field_types() {
    use proverb_typed::DeclKind;
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    for resident in [false, true] {
        let mut keys = std::collections::BTreeMap::new();
        let mut memory = Memory(Default::default(), resident.then(Default::default));
        for (source, ok) in [
            (GETTERS.to_owned(), true),
            (GETTERS.replace("x: u32, y: bool", "y: bool, x: u32"), true),
            (GETTERS.replace("x: u32", "x: bool"), false),
            (
                GETTERS
                    .replace("x: u32", "x: bool")
                    .replace("&u32", "&bool"),
                true,
            ),
            (GETTERS.replace("y: bool", "z: bool"), false),
            (GETTERS.replace("get_", "read_"), true),
            (
                GETTERS.replace("#[derive(getters)] struct Q", "struct Q"),
                false,
            ),
            (GETTERS.to_owned(), true),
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
                fresh.errors() == 0,
                ok,
                "{source}\n{}",
                fresh.render(&resolved)
            );
            let names = warm.sigs.export_identities();
            let trees = typed_out::into_trees(&resolved, warm);
            assert_eq!(trees, typed_out::into_trees(&resolved, fresh), "{source}");
            assert_eq!(!trees.is_empty(), ok, "{source}");
            if ok {
                let mut distinct = std::collections::BTreeSet::new();
                for (_, tree) in &trees {
                    let d = tree.as_ref().unwrap();
                    let path = d.path_of(d.path);
                    if matches!(d.kind, DeclKind::Fn(_))
                        && (path.contains("::get_") || path.contains("::read_"))
                    {
                        let slot = names.of(d).unwrap();
                        assert!(distinct.insert(slot), "{path}");
                        assert_eq!(
                            *keys.entry(path.to_string()).or_insert(slot),
                            slot,
                            "{path}"
                        );
                    }
                }
                assert_eq!(distinct.len(), 3);
            }
            if resident {
                memory.1 = reuse.resident;
            }
        }
    }
}

#[test]
fn declaring_projection_rejects_wrong_bindings_and_colliding_members() {
    let (resolved, checked) = after_prefix(PackageSource::from_example(GETTERS));
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    // The subject type and a field type are both valid type splices.
    // Substituting the former for the latter cannot change the type of
    // the body. By contrast, the value projection still needs a Field.
    let subject = include_str!("../../testkit/tests/source-runs/macro-record-input.prvb");
    let (std, types) = prefix();
    let r = proverb_elab::macro_code::resolve_records(std, types, &live_module(subject), 1)
        .expect("typed declaration stage");
    assert_eq!(r.errors(), 0, "{}", r.render());
    let (c, _) = check_for_export(types, &r, 1, proverb_target::Target::host(), None);
    assert_eq!(c.errors(), 0, "{}", c.render(&r));
    // Using s.name is legal in isolation, but duplicates get_P here.
    for (source, code, location, message) in [
        (
            GETTERS.replace("f.ty", "s.ty"),
            codes::MISMATCH,
            "dep/lib.prvb:3:87",
            "expected `field type 1`, found `field type 2`",
        ),
        (
            GETTERS.replace("self.$f", "self.$s"),
            codes::MISMATCH,
            "dep/lib.prvb:3:93",
            "expected `Field`, found `Struct<S>`",
        ),
        (
            GETTERS.replace("f.name", "s.name"),
            codes::METHOD_CLASH,
            "app/main.prvb:2:10",
            "the derive would declare `get_P` twice",
        ),
        (
            GETTERS.replace("s.fields", "s.variants"),
            codes::NO_MEMBER,
            "dep/lib.prvb:3:27",
            "`Struct<S>` has no field `variants`",
        ),
        (
            GETTERS.replace("get_\"", "bad-name-\""),
            codes::MACRO_STAGE,
            "app/main.prvb:2:10",
            "could not generate the member list",
        ),
        (
            format!("{GETTERS}impl P {{ fn get_x(&self) -> &u32 {{ &self.x }} }}"),
            codes::METHOD_CLASH,
            "app/main.prvb:2:10",
            "the derive would declare `get_x` twice",
        ),
    ] {
        let (resolved, checked) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{source}\n{}", resolved.render());
        let report = checked.render(&resolved);
        assert!(
            checked
                .files
                .iter()
                .flat_map(|f| &f.diags)
                .any(|d| d.code == code && d.message == message)
                && report.contains(location),
            "{source}\n{report}"
        );
    }
}

#[test]
fn module_projected_getters_follow_a_permutation_without_visiting_spares() {
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    let mut source = r#"use std::macros::{Impl, Struct, concat};
macro fn getters<S>(s: Struct<S>) -> Impl<S> {
    `impl S { $for f in s.fields { fn $(concat("get_", f.name))(&self) -> &$(f.ty) { &self.$f } } }`
}
#[derive(getters)] struct P { x: u32, y: bool }
#[derive(getters)] struct Q { x: bool }
fn f(p: &P) -> (&u32, &bool) { (p.get_x(), p.get_y()) }
fn g(q: &Q) -> bool { q.get_x() }
"#
    .to_owned();
    for i in 0..40 {
        source.push_str(&format!("fn spare_{i}() -> u32 {{ {i}u32 }}\n"));
    }
    for other in ["bool", "u32"] {
        let mut session = proverb_resolve::ResolutionSession::default();
        let mut memory = Memory(Default::default(), Some(Default::default()));
        let source = source
            .replace("y: bool", &format!("y: {other}"))
            .replace("&u32, &bool", &format!("&u32, &{other}"));
        let swapped = source.replace(
            &format!("x: u32, y: {other}"),
            &format!("y: {other}, x: u32"),
        );
        let changed = swapped.replace("x: u32", "x: bool");
        let lost = swapped.replace("#[derive(getters)] struct P", "struct P");
        let missing = swapped.replace("y: ", "z: ");
        let consumer = format!("{source}fn another(q: &Q) -> bool {{ q.get_x() }}\n");
        // Sparse edits give the expected evaluations, placements and
        // visit limit. Adding/removing a consumer leaves both getters
        // alone. Returning to the original field order hits the cache.
        for (text, sparse, valid) in [
            (&source, None, true),
            (&consumer, Some((0, 0, 1)), true),
            (&source, Some((0, 0, 0)), true),
            (&swapped, Some((1, 1, 10)), true),
            (&source, Some((0, 1, 10)), true),
            (&changed, None, false),
            (&source, None, true),
            (&lost, None, false),
            (&source, None, true),
            (&missing, None, false),
            (&source, None, true),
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
            if let Some((evaluations, placements, limit)) = sparse {
                let saved = reuse.resident.as_ref().unwrap();
                assert_eq!(reuse.macros.private_bodies, 0);
                assert_eq!(reuse.macros.evaluations, evaluations);
                assert_eq!(reuse.macros.placements, placements);
                assert!(
                    saved.sparse && saved.visited <= limit,
                    "{other}: visited {} bodies, limit {limit}",
                    saved.visited
                );
            }
            memory.1 = reuse.resident;
        }
    }
}

#[test]
fn evaluated_name_errors_point_to_the_request_and_explain_the_spelling() {
    const BOTH: &str = r#"use std::macros::{Struct, Impl, Items, concat};
macro fn accessors<S>(s: Struct<S>) -> Impl<S> {
    let mut gs: Items = ``;
    for f in s.fields { gs += `fn $(concat("with_", f.name))(&self) {}`; }
    for f in s.fields { gs += `fn $(concat("also_", f.name))(&self) {}`; }
    `impl S { $gs }`
}

#[derive(accessors)]
struct P { a_b: u32, b: u32 }
"#;
    let (r, c) = after_prefix(PackageSource::from_example(BOTH));
    assert_eq!(c.errors(), 0, "{}", c.render(&r));
    for (prefix, code, label) in [
        (
            "with_a_",
            codes::METHOD_CLASH,
            "with_a_b is generated twice",
        ),
        ("get-", codes::MACRO_STAGE, "get-a_b is not an identifier"),
    ] {
        let text = BOTH.replace("also_", prefix);
        let (r, c) = after_prefix(PackageSource::from_example(&text));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let errors: Vec<_> = c
            .files
            .iter()
            .flat_map(|f| &f.diags)
            .filter(|d| !d.is_warning())
            .collect();
        assert_eq!(errors.len(), 1, "{}", c.render(&r));
        let d = errors[0];
        assert_eq!(d.code, code);
        assert_eq!(d.primary.text, label);
        let span = d.primary.span;
        let start = text.rfind("accessors").unwrap();
        assert_eq!(
            (span.start as usize, span.end as usize),
            (start, start + "accessors".len())
        );
    }
}
#[test]
fn serial_source_check_publishes_the_same_members_before_lookup() {
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    let (worker_source, worker) = after_prefix(PackageSource::from_example(GETTERS));
    assert_eq!(worker.errors(), 0, "{}", worker.render(&worker_source));
    let expected = typed_out::into_trees(&worker_source, worker);
    assert!(expected.iter().all(|(_, tree)| tree.is_ok()));
    assert!(expected.iter().any(|(_, tree)| {
        let d = tree.as_ref().unwrap();
        d.path_of(d.path).ends_with("::get_y")
    }));

    // Independent parse and resolution, exactly as in --verify-incremental.
    let sources = PackageSource::from_example(GETTERS);
    let parsed = parse_all(&sources, 1);
    let r = proverb_resolve::resolve_beside(std, sources, parsed, 1);
    let missing = proverb_types::check_beside_prefix(types, &r, 1, true, target);
    assert_eq!(missing.errors(), 1, "{}", missing.render(&r));
    assert!(
        missing
            .render(&r)
            .contains("this check has no macro evaluator")
    );
    let prepare = proverb_elab::macro_code::prepare;
    let serial = proverb_types::check_with_prefix_using(types, &r, 1, true, target, Some(prepare));
    assert_eq!(serial.errors(), 0, "{}", serial.render(&r));
    assert!(serial.bodies.iter().any(Option::is_some));
    let actual = typed_out::emit_all_using(&r, &serial, Some(prepare));
    assert_eq!(actual.len(), expected.len());
    for (a, b) in actual.iter().zip(&expected) {
        assert_eq!(a, b);
    }
}

#[test]
fn computed_implementations_run_the_producer_and_check_unselected_methods() {
    let src = include_str!("../../testkit/tests/source-runs/macro-trait-computed.prvb");
    let (r, c) = after_prefix(PackageSource::from_example(src));
    assert_eq!(r.errors(), 0, "{}", r.render());
    assert_eq!(c.errors(), 0, "{}", c.render(&r));
    for (_, tree) in typed_out::into_trees(&r, c) {
        tree.unwrap();
    }
    let (unused, _) = src.split_once("#[derive(Choice)]").unwrap();
    for bad in [
        unused.replace("3u32", "false"),
        unused.replacen("impl Choice for S", "impl Choice for u32", 1),
    ] {
        let (r, c) = after_prefix(PackageSource::from_example(&bad));
        assert_eq!(r.errors(), 0, "{}", r.render());
        assert!(c.errors() > 0, "{bad}");
    }
}

#[test]
fn computed_trait_selection_replays_the_current_subject_and_helper() {
    let src = include_str!("../../testkit/tests/source-runs/macro-trait-computed.prvb");
    check_trait_edits(src);
}

#[test]
fn indexed_helpers_keep_the_selected_implementation_across_package_edits() {
    let src = include_str!("../../testkit/tests/source-runs/macro-trait-computed.prvb");
    let delegated = src.replace(
        "macro fn choose<S>",
        r#"macro fn choose<S>(s: Struct<S>) -> Impl<S: Choice> { via(s) }
fn via<S>(s: Struct<S>) -> Impl<S: Choice> { select(s) }
fn select<S>"#,
    );
    check_trait_edits(&delegated);
}

fn check_trait_edits(src: &str) {
    let (lib, client) = src.split_once("#[derive(Choice)]").unwrap();
    let original = format!(
        "// file: dep/lib.prvb\n{lib}\n// file: app/main.prvb\nuse dep::Choice;\n#[derive(Choice)]{client}"
    );
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    for resident in [false, true] {
        let mut memory = Memory(Default::default(), resident.then(Default::default));
        for source in [
            original.clone(),
            original.replace("skip:", "keep:"),
            original.replace("== 1usize", "== 0usize"),
            original.replace("40u32", "42u32"),
            original.clone(),
        ] {
            let sources = PackageSource::from_example(&source);
            let parsed = parse_all(&sources, 1);
            let r = proverb_resolve::resolve_beside(std, sources, parsed, 1);
            assert_eq!(r.errors(), 0, "{}", r.render());
            let (warm, reuse) = check_for_export(types, &r, 2, target, Some((&memory, false)));
            let (fresh, _) = check_for_export(types, &r, 1, target, None);
            assert_eq!(warm.render(&r), fresh.render(&r));
            assert_eq!(fresh.errors(), 0, "{}", fresh.render(&r));
            let trees = typed_out::into_trees(&r, warm);
            assert!(!trees.is_empty() && trees.iter().all(|(_, t)| t.is_ok()));
            assert_eq!(trees, typed_out::into_trees(&r, fresh), "{source}");
            if resident {
                memory.1 = reuse.resident;
            }
        }
    }
}

#[test]
fn computed_trait_methods_cannot_mix_unrelated_field_types_even_without_a_caller() {
    let source = include_str!("../../testkit/tests/source-runs/macro-trait-fields.prvb");
    let (definition, _) = source.split_once("#[derive(VisitPair)]").unwrap();
    let mixed = definition.replace("&other.$x", "&other.$y");
    let (r, c) = after_prefix(PackageSource::from_example(&mixed));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let report = c.render(&r);
    assert_eq!(c.errors(), 1, "{report}");
    assert!(
        report.contains("error[P0200]")
            && report.contains("expected `field type 1`, found `field type 2`"),
        "{report}"
    );
}

#[test]
fn computed_projections_follow_guest_operands_and_receiver_identities() {
    use proverb_typed::{DeclKind, ExprKind};
    let src = include_str!("../../testkit/tests/source-runs/macro-trait-fields.prvb");
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    let mut memory = Memory(Default::default(), Some(Default::default()));
    for (source, names) in [
        (src.to_owned(), ["first", "second"]),
        (
            src.replace("second: bool, first: u32", "first: u32, second: bool"),
            ["first", "second"],
        ),
        (
            src.replace("\"first\"", "\"placeholder\"")
                .replace("\"second\"", "\"first\"")
                .replace("\"placeholder\"", "\"second\""),
            ["second", "first"],
        ),
        (src.to_owned(), ["first", "second"]),
    ] {
        let files = PackageSource::from_example(&source);
        let parsed = parse_all(&files, 1);
        let r = proverb_resolve::resolve_beside(std, files, parsed, 1);
        let (c, reuse) = check_for_export(types, &r, 2, target, Some((&memory, false)));
        let (fresh, _) = check_for_export(types, &r, 1, target, None);
        memory.1 = reuse.resident;
        assert_eq!(c.render(&r), fresh.render(&r));
        assert_eq!(r.errors(), 0, "{}", r.render());
        assert_eq!(c.errors(), 0, "{}", c.render(&r));
        let mut visits = 0;
        let trees = typed_out::into_trees(&r, c);
        assert_eq!(trees, typed_out::into_trees(&r, fresh), "{source}");
        for (_, t) in trees {
            let t = t.unwrap();
            let DeclKind::Fn(f) = &t.kind else { continue };
            if !t.path_of(t.path).ends_with("::visit") {
                continue;
            }
            let Some(expr) = f.body.as_ref().and_then(|b| b.tail.as_ref()) else {
                continue;
            };
            let ExprKind::Call { args, .. } = &expr.kind else {
                continue;
            };
            assert_eq!(args.len(), 4);
            for (i, arg) in args.iter().enumerate() {
                let ExprKind::Borrow { place, .. } = &arg.kind else {
                    panic!("{arg:?}")
                };
                let ExprKind::Field { base, field } = &place.kind else {
                    panic!("{place:?}")
                };
                assert_eq!(field, names[i / 2]);
                assert_eq!(base.kind, ExprKind::Local(f.params[i % 2].local));
            }
            visits += 1;
        }
        assert_eq!(visits, 1);
    }
}

#[path = "macro_members/stored.rs"]
mod stored;

#[path = "macro_members/requirements.rs"]
mod requirements;

#[test]
fn computed_statement_selectors_capture_types_and_share_evidence() {
    use proverb_typed::{DeclKind, ExprKind, ImplRef, Stmt, Ty};
    use std::sync::atomic::{AtomicBool, Ordering};
    use typed_out::macro_code::{Expand, Program, Rejection};
    static SEEN: AtomicBool = AtomicBool::new(false);
    fn observe(
        r: &proverb_resolve::Resolved,
        target: proverb_target::Target,
        program: &mut Program,
    ) -> Result<Expand, Rejection> {
        let mut counts = Vec::new();
        for c in program.templates.iter().filter(|c| c.fragment) {
            let d = &c.template;
            let DeclKind::Fn(f) = &d.kind else { panic!() };
            let ExprKind::Block(block) = &f.body.as_ref().unwrap().tail.as_ref().unwrap().kind
            else {
                panic!()
            };
            // The subject and one type per distinct witness are captures.
            // Each read of the base variable is an ordinary value hole.
            assert_eq!(c.captures, f.type_params.len());
            counts.push(c.captures);
            assert_eq!(f.params.len(), 4);
            for (i, stmt) in block.stmts.iter().enumerate() {
                let Stmt::Let {
                    init: Some(value), ..
                } = stmt
                else {
                    panic!()
                };
                let ExprKind::Call { callee, args, .. } = &value.kind else {
                    panic!()
                };
                let field = &f.type_params[if c.captures == 2 { 1 } else { 1 + i }];
                let [bound] = field.bounds.as_slice() else {
                    panic!()
                };
                assert!(d.path_of(bound.r#trait).ends_with("::PartialEq"));
                assert_eq!(args.len(), 2);
                for arg in args {
                    let place = match &arg.kind {
                        ExprKind::Borrow { place, .. } => {
                            assert_eq!(callee.impls, [ImplRef::Bound(bound.clone(), place.ty)]);
                            place
                        }
                        ExprKind::Model(place) => place,
                        _ => panic!("{arg:?}"),
                    };
                    assert!(matches!(place.kind, ExprKind::Field { .. }));
                    assert_eq!(d.ty(place.ty), &Ty::Param(field.name.clone()));
                }
            }
        }
        counts.sort();
        assert_eq!(counts, [2, 3]);
        SEEN.store(true, Ordering::Relaxed);
        proverb_elab::macro_code::prepare(r, target, program)
    }
    let source = r#"use std::macros::{Struct, Impl, Var, FieldOf, Stmts};
macro fn build<S>(s: Struct<S>) -> Impl<S> {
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
        let pair: Stmts = `
            let _one # h = $me.$y.eq(&$other.$y);
            let _two # k = $me.$x.eq(&$other.$x);
        `;
        steps = `$steps $step`;
        steps = `$steps $pair`;
    }
    `impl S { fn result(&$me, $other: &Self) -> u32 { $steps; 43u32 } }`
}"#;
    let (std, types) = prefix();
    let files = PackageSource::from_example(source);
    let parsed = parse_all(&files, 1);
    let resolved = proverb_resolve::resolve_beside(std, files, parsed, 1);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let (checked, _) =
        check_for_export_using(types, &resolved, 1, std.target(), None, Some(observe));
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    assert!(SEEN.load(Ordering::Relaxed));
}

#[test]
fn local_macro_callers_follow_free_function_edits() {
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    let mut session = proverb_resolve::ResolutionSession::default();
    let mut memory = Memory(Default::default(), Some(Default::default()));
    let mut src = String::from("use std::macros::Expr;\n");
    for i in 0..64 {
        src.push_str(&format!("fn spare_{i}() -> u32 {{ {i}u32 }}\n"));
    }
    src.push_str(
        "fn next(x: u32) -> u32 { x.wrapping_add(1u32) }
macro fn alternate() -> Expr<u32> { `90u32` }
macro fn answer() -> Expr<u32> { `$(next(42u32))` }
fn first() -> u32 { answer!() }
",
    );
    let spare = "fn unused() -> u32 { 12u32 }\n";
    let caller = "fn second() -> u32 { answer!() }\n";
    let added = src.clone() + spare;
    let both = added.clone() + caller;
    let moved = src.clone() + caller;
    let helper = moved.replace("add(1u32)", "add(2u32)");
    // After a swap removal the moved caller switches producers. A change
    // to the old producer reaches only first, and a change to the new
    // producer must still reach second at its current job position.
    let redirected = helper.replace(caller, "fn second() -> u32 { alternate!() }\n");
    let old = redirected.replace("add(2u32)", "add(4u32)");
    let new = old.replace("`90u32`", "`91u32`");
    let restored = new.replace("alternate!()", "answer!()");
    let one = restored.replace(caller, "");
    let changed = one.replace("next(42u32)", "next(40u32)");
    let missing = changed.replace("fn next(x: u32) -> u32 { x.wrapping_add(4u32) }\n", "");
    assert_ne!(missing, changed);
    let repaired = changed.replace("add(4u32)", "add(3u32)");
    let mut work = Vec::new();
    for (label, text) in [
        ("initial", &src),
        ("unrelated", &added),
        ("caller", &both),
        ("move caller", &moved),
        ("helper", &helper),
        ("redirect", &redirected),
        ("old producer", &old),
        ("new producer", &new),
        ("restore edge", &restored),
        ("remove caller", &one),
        ("template", &changed),
        ("missing", &missing),
        ("repair", &repaired),
    ] {
        let (r, _) = session.resolve(std, live_module(text), 2);

        let mut inputs = live_module(text);
        session.address(&mut inputs);
        let clean = inputs.resolve(Some(std), 1);
        if label == "missing" {
            assert_eq!(r.render(), clean.render());
            assert!(
                r.errors() > 0 && r.render().contains("next"),
                "{}",
                r.render()
            );
            continue;
        }
        assert_eq!(r.errors(), 0, "{label}: {}", r.render());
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
        if !matches!(label, "initial" | "repair") {
            let m = memory.1.as_ref().unwrap();
            work.push((label, m.sparse, m.visited));
        }
    }
    for &(edit, sparse, visited) in &work {
        // Upper bounds permit further reuse. In particular, following a
        // stale edge after redirect would add a fourth job for the helper.
        let limit = match edit {
            "move caller" | "remove caller" => 0,
            "unrelated" | "caller" | "redirect" | "restore edge" => 1,
            "new producer" => 2,
            "old producer" | "template" => 3,
            "helper" => 4,
            _ => unreachable!("{edit}"),
        };
        assert!(sparse && visited <= limit, "{edit}: {work:?}");
    }
}

#[test]
fn local_executable_reuse_keeps_current_templates_and_verification() {
    use proverb_types::{LibrarySignatures, MacroBackend};
    let (std, types) = prefix();
    let bytes = types.encode_library().unwrap();
    let bind = || {
        LibrarySignatures::decode(bytes.clone().into())
            .unwrap()
            .bind(std)
            .unwrap()
    };
    let local = bind();
    static FIRST: MacroBackend = MacroBackend(proverb_elab::macro_code::prepare);
    static OTHER: MacroBackend = MacroBackend(proverb_elab::macro_code::prepare);
    let source = "use std::macros::Expr;
fn inner(x: u32) -> u32 { x.wrapping_add(1u32) }
fn outer(x: u32) -> u32 { inner(x) }
macro fn answer() -> Expr<u32> { `$(outer(25u32)) ^ 2u32` }
fn caller() -> u32 { answer!() }
";
    let quote = source.replace("^ 2u32", "^ 3u32");
    let helper = quote.replace("add(1u32)", "add(4u32)");
    let run = |text: &str,
               backend: &'static MacroBackend,
               prefix: &proverb_types::TypesPrefix,
               verify: bool,
               hits: usize| {
        let r = live_module(text).resolve(Some(std), 1);
        assert_eq!(r.errors(), 0, "{}", r.render());
        let memory = Memory::default();
        let (c, reuse) = backend.check_and_stream(
            prefix,
            &r,
            2,
            std.target(),
            Some((&memory, verify)),
            &|_, _| {},
        );
        assert_eq!(c.errors(), 0, "{}", c.render(&r));
        assert_eq!(reuse.macros.local_executable_hits, hits, "{text}");
        assert_eq!(reuse.macros.evaluations, 1);
        assert_eq!(reuse.macros.placements, 1);
        let trees = typed_out::into_trees(&r, c);
        let (fresh, check) = check_for_export(prefix, &r, 1, std.target(), None);
        assert_eq!(fresh.errors(), 0, "{}", fresh.render(&r));
        assert_eq!(check.macros.local_executable_hits, 0);
        assert_eq!(trees, typed_out::into_trees(&r, fresh));
        trees
    };
    let one_shot = |text: &str| {
        let r = live_module(text).resolve(Some(std), 1);
        assert_eq!(r.errors(), 0, "{}", r.render());
        let (c, reuse) = FIRST.check_for_export(&local, &r, 1, std.target(), None);
        assert_eq!(c.errors(), 0, "{}", c.render(&r));
        assert_eq!(reuse.macros.local_executable_hits, 0);
        typed_out::into_trees(&r, c)
    };
    let clean = one_shot(source);
    let initial = run(source, &FIRST, &local, false, 0);
    assert_eq!(initial, clean);
    assert_eq!(initial, one_shot(source));
    // Even a different clean program must leave the live executable intact.
    one_shot(&helper);
    // The returned quote has a new operand but its constructor signature
    // and private program are identical. Never reuse the placed output.
    let placed = run(&quote, &FIRST, &local, false, 1);
    assert_ne!(initial, placed);
    let edited = run(&helper, &FIRST, &local, false, 0);
    assert_ne!(placed, edited);
    run(&helper, &FIRST, &local, false, 1);
    run(&helper, &FIRST, &local, true, 0);
    run(source, &FIRST, &local, true, 0);
    // Verification neither read nor displaced the previous executable.
    run(&helper, &FIRST, &local, false, 1);
    run(&helper, &OTHER, &local, false, 0);
    run(&helper, &OTHER, &local, false, 1);
    run(&helper, &OTHER, &bind(), false, 0);
}

#[test]
fn local_derive_rechecks_only_edits_in_its_declaring_closure() {
    let (std, types) = prefix();
    let mut session = proverb_resolve::ResolutionSession::default();
    let mut memory = Memory(Default::default(), Some(Default::default()));
    let mut src = String::from(
        r#"use std::macros::{Expr, Struct, Impl, Var};
fn alpha() -> bool { true }
fn bravo() -> bool { false }
fn choose() -> bool { alpha() }
fn enabled() -> bool { true }
fn selected() -> bool { enabled() }
fn shared(x: Expr<bool>) -> Expr<bool> {
    let no: Expr<bool> = `!$x`;
    if selected() { x } else { no }
}
fn relay(x: Expr<bool>) -> Expr<bool> { shared(x) }
pub trait Inspect { fn ok(&self) -> bool; }
macro fn inspect<S: ?Discard>(s: Struct<S>) -> Impl<S: Inspect> {
    let me: Var<S> = Var::receiver();
    let yes: Expr<bool> = `true`;
    let ok: Expr<bool> = relay(yes);
    `impl Inspect for S { fn ok(&$me) -> bool { $ok } }`
}
derive Inspect using inspect;
#[derive(Inspect)]
struct A {}
fn late(x: Expr<bool>) -> Expr<bool> {
    let no: Expr<bool> = `!$x`;
    if choose() { x } else { no }
}
macro fn test_value(x: Expr<bool>) -> Expr<bool> { late(relay(x)) }
fn both(a: &A) -> (bool, bool) { (a.ok(), test_value!(true)) }
"#,
    );
    for i in 0..32 {
        src.push_str(&format!("fn spare_{i}() -> bool {{ true }}\n"));
    }
    let leaf = src.replace("alpha() -> bool { true", "alpha() -> bool { false");
    let redirect = leaf.replace("{ alpha() }", "{ bravo() }");
    let old = redirect.replace("alpha() -> bool { false", "alpha() -> bool { true");
    let new = old.replace("bravo() -> bool { false", "bravo() -> bool { true");
    let private = new.replace("if choose()", "if !choose()");
    // The earlier expression-only edit must not hide the second change.
    let both = private
        .replace("bravo() -> bool { true", "bravo() -> bool { false")
        .replace("enabled() -> bool { true", "enabled() -> bool { false");
    let detach = both.replace("= relay(yes);", "= yes;");
    let late_only = detach.replace("enabled() -> bool { false", "enabled() -> bool { true");
    for (label, text, sparse, evaluations) in [
        ("initial", &src, false, 2),
        ("leaf", &leaf, true, 1),
        ("redirect", &redirect, true, 1),
        ("old leaf", &old, true, 0),
        ("new leaf", &new, true, 1),
        ("private", &private, true, 1),
        ("both", &both, false, 2),
        ("detach", &detach, false, 2),
        ("late only", &late_only, true, 1),
        ("restore", &src, false, 2),
    ] {
        let (r, _) = session.resolve(std, live_module(text), 1);
        assert_eq!(r.errors(), 0, "{label}: {}", r.render());
        memory.1.as_mut().unwrap().advance(&r, 2, |_| false);
        let (warm, work) = check_for_export(types, &r, 2, std.target(), Some((&memory, false)));
        let (fresh, _) = check_for_export(types, &r, 1, std.target(), None);
        assert_eq!(warm.errors(), 0, "{label}: {}", warm.render(&r));
        assert_eq!(warm.render(&r), fresh.render(&r), "{label}");
        assert_eq!(
            typed_out::into_trees(&r, warm),
            typed_out::into_trees(&r, fresh),
            "{label}"
        );
        assert_eq!(work.macros.evaluations, evaluations, "{label}");
        memory.1 = work.resident;
        if sparse {
            let m = memory.1.as_ref().unwrap();
            assert!(m.sparse && m.visited < 10, "{label}: visited {}", m.visited);
        }
    }
}

#[test]
fn independent_producers_replay_only_the_changed_scalar_program() {
    let (std, types) = prefix();
    let mut session = proverb_resolve::ResolutionSession::default();
    let mut memory = Memory(Default::default(), Some(Default::default()));
    let mut text = String::from(
        r#"use std::macros::{Expr, Struct, Impl, Var};
fn left_bit() -> bool { 1u32 == 1u32 }
fn right_bit() -> bool { 2u32 == 2u32 }
fn first() -> bool { left_bit() }
fn second() -> bool { right_bit() }
pub trait Left { fn left(&self) -> bool; }
pub trait Right { fn right(&self) -> bool; }
macro fn make_left<S: ?Discard>(s: Struct<S>) -> Impl<S: Left> {
    let me: Var<S> = Var::receiver();
    let value: Expr<bool> = if first() { `true` } else { `false` };
    `impl Left for S { fn left(&$me) -> bool { $value } }`
}
macro fn make_right<S: ?Discard>(s: Struct<S>) -> Impl<S: Right> {
    let me: Var<S> = Var::receiver();
    let value: Expr<bool> = if second() { `true` } else { `false` };
    `impl Right for S { fn right(&$me) -> bool { $value } }`
}
derive Left using make_left;
derive Right using make_right;
#[derive(Left, Right)] struct A {}
#[derive(Left)] struct B { n: u32 }
fn use_both(a: &A, b: &B) -> bool { a.left() && a.right() && b.left() }
"#,
    );
    for i in 0..64 {
        text.push_str(&format!("fn spare_{i}() -> u32 {{ {i}u32 }}\n"));
    }
    let left = text.replace("1u32 == 1u32", "1u32 == 3u32");
    let both = left.replace("2u32 == 2u32", "2u32 == 3u32");
    let right = text.replace("2u32 == 2u32", "2u32 == 3u32");
    for (label, source, expected) in [
        ("initial", &text, 3),
        ("left", &left, 2),
        ("right", &both, 1),
        ("undo left", &right, 2),
        ("undo right", &text, 1),
    ] {
        let (r, _) = session.resolve(std, live_module(source), 1);
        assert_eq!(r.errors(), 0, "{label}: {}", r.render());
        memory.1.as_mut().unwrap().advance(&r, 2, |_| false);
        let (warm, work) = check_for_export(types, &r, 2, std.target(), Some((&memory, false)));
        let (fresh, _) = check_for_export(types, &r, 1, std.target(), None);
        assert_eq!(warm.errors(), 0, "{label}: {}", warm.render(&r));
        assert_eq!(warm.render(&r), fresh.render(&r), "{label}");
        assert_eq!(
            typed_out::into_trees(&r, warm),
            typed_out::into_trees(&r, fresh),
            "{label}"
        );
        memory.1 = work.resident;
        let saved = memory.1.as_ref().unwrap();
        assert_eq!(work.macros.evaluations, expected, "{label}");
        if label != "initial" {
            assert!(saved.sparse && saved.visited < 10, "{label}");
        }
    }
}

#[test]
fn independent_producers_discard_changed_lookup_results() {
    // The constructor is constant in the second client. A discarded
    // witness still affects the obligation for that invocation.
    let common = r#"use std::macros::{Struct, Impl, FieldOf};
fn initial() -> bool { 1u32 == 0u32 }
fn another() -> bool { 2u32 == 2u32 }
fn enabled() -> bool { initial() }
trait Value { fn value(&self) -> u32; }
impl Value for u32 { fn value(&self) -> u32 { self } }
trait Read { fn read(&self) -> u32; }
derive Read using read;
macro fn read<S>(s: Struct<S>) -> Impl<S: Read> {
    BODY
    `impl Read for S { fn read(&self) -> u32 { 0u32 } }`
}
#[derive(Read)] struct Entry { skip: bool, data: u32 }
"#;
    for (body, rejects) in [
        (
            "if enabled() { return `impl Read for S { fn read(&self) -> u32 { 1u32 } }`; }",
            false,
        ),
        (
            r#"for f in s.fields {
        if enabled() && f.name == "skip" {
            let _g: Some<|T: Value| -> FieldOf<S,T>> = f.require();
        }
    }"#,
            true,
        ),
    ] {
        let original = common.replace("BODY", body);
        let changed = original.replace("1u32 == 0u32", "1u32 == 1u32");
        let other = original.replace("1u32 == 0u32", "1u32 == 2u32");
        let redirected = original.replace("{ initial() }", "{ another() }");
        let broken = original.replace("1u32 == 0u32", "1u32 +  0u32");
        let (std, types) = prefix();
        let mut session = proverb_resolve::ResolutionSession::default();
        let mut memory = Memory(Default::default(), Some(Default::default()));
        for text in [
            &original,
            &changed,
            &original,
            &other,
            &redirected,
            &original,
            &broken,
            &original,
        ] {
            let (r, _) = session.resolve(std, live_module(text), 1);
            assert_eq!(r.errors(), 0, "{}", r.render());
            memory.1.as_mut().unwrap().advance(&r, 2, |_| false);
            let (warm, work) = check_for_export(types, &r, 2, std.target(), Some((&memory, false)));
            let (fresh, _) = check_for_export(types, &r, 1, std.target(), None);
            let report = warm.render(&r);
            assert_eq!(report, fresh.render(&r));
            if text == &broken {
                assert!(warm.errors() > 0, "{report}");
                memory.1 = work.resident;
                continue;
            }
            let invalid = rejects && (text == &changed || text == &redirected);
            assert_eq!(warm.errors(), usize::from(invalid), "{text}\n{report}");
            if invalid {
                assert!(report.contains("field `skip` requires `Value`"), "{report}");
            } else {
                assert_eq!(
                    typed_out::into_trees(&r, warm),
                    typed_out::into_trees(&r, fresh)
                );
            }
            memory.1 = work.resident;
            let saved = memory.1.as_ref().unwrap();
            if text == &changed || text == &redirected {
                assert!(!saved.sparse);
            }
            if text == &other {
                assert!(saved.sparse);
            }
        }
    }
}

#[test]
fn independent_fixed_methods_next_to_an_evaluated_producer() {
    let (std, types) = prefix();
    let mut session = proverb_resolve::ResolutionSession::default();
    let mut memory = Memory(Default::default(), Some(Default::default()));
    let mut src = String::from(
        r#"use std::macros::{Struct, Impl};
trait Direct { fn fixed(&self) -> u32; }
trait Computed { fn selected(&self) -> u32; }
derive Direct using direct;
derive Computed using computed;
macro fn direct<S>(s: Struct<S>) -> Impl<S: Direct> {
    `impl Direct for S { fn fixed(&self) -> u32 { 42u32 } }`
}
macro fn computed<S>(s: Struct<S>) -> Impl<S: Computed> {
    let _keep = true;
    `impl Computed for S { fn selected(&self) -> u32 { 11u32 } }`
}
#[derive(Direct, Computed)] struct A {}
#[derive(Direct)] struct B { n: u32 }
fn read(a: &A, b: &B) -> bool { a.fixed() == b.fixed() && a.selected() == 11u32 }
"#,
    );
    for i in 0..64 {
        src.push_str(&format!("fn spare_{i}() -> u32 {{ {i}u32 }}\n"));
    }
    let fixed = src.replace("42u32 } }", "43u32 } }");
    let guest = fixed.replace("11u32 } }", "12u32 } }");
    let bad = guest.replace("43u32 } }", "false } }");
    let header = guest.replace("fixed(&self) -> u32 {", "fixed(&self) -> i32 {");
    let wider = fixed.replace("43u32 } }", "123u32 } }");
    let together = fixed
        .replace("11u32 } }", "12u32 } }")
        .replace("43u32 } }", "44u32 } }");
    assert_ne!(src, fixed);
    assert_ne!(fixed, guest);
    for (label, text, valid) in [
        ("initial", &src, true),
        ("fixed", &fixed, true),
        ("wider", &wider, true),
        ("together", &together, true),
        ("undo", &fixed, true),
        ("computed", &guest, true),
        ("broken", &bad, false),
        ("repair", &guest, true),
        ("header", &header, false),
        ("restore", &src, true),
    ] {
        let (r, _) = session.resolve(std, live_module(text), 1);
        assert_eq!(r.errors(), 0, "{label}: {}", r.render());
        memory.1.as_mut().unwrap().advance(&r, 2, |_| false);
        let (warm, work) = check_for_export(types, &r, 2, std.target(), Some((&memory, false)));
        let (fresh, _) = check_for_export(types, &r, 1, std.target(), None);
        assert_eq!(warm.render(&r), fresh.render(&r), "{label}");
        assert_eq!(warm.errors() == 0, valid, "{label}: {}", warm.render(&r));
        if valid {
            assert_eq!(
                typed_out::into_trees(&r, warm),
                typed_out::into_trees(&r, fresh),
                "{label}"
            );
        }
        memory.1 = work.resident;
        let saved = memory.1.as_ref().unwrap();
        if label == "fixed" {
            assert!(saved.sparse && saved.visited == 2);
            assert_eq!(work.macros.evaluations, 0);
        }
    }
}

#[test]
fn quoted_helpers_recheck_the_changed_method_and_release_the_last_root() {
    let (std, types) = prefix();
    let mut session = proverb_resolve::ResolutionSession::default();
    let mut memory = Memory(Default::default(), Some(Default::default()));
    let mut src = String::from(
        r#"use std::macros::{Struct, Impl};
trait Direct { fn fixed(&self) -> u32; }
trait Other { fn other(&self) -> u32; }
derive Direct using direct;
derive Other using other;
macro fn direct<S>(s: Struct<S>) -> Impl<S: Direct> {
    `impl Direct for S { fn fixed(&self) -> u32 { helper(42u32) } }`
}
macro fn other<S>(s: Struct<S>) -> Impl<S: Other> {
    `impl Other for S { fn other(&self) -> u32 { helper(11u32) } }`
}
#[derive(Direct, Other)] struct A {}
#[derive(Direct)] struct B { n: u32 }
fn helper(x: u32) -> u32 { x }
fn later(x: u32) -> u32 { read(A {}) }
fn read(a: A) -> u32 { a.fixed() }
"#,
    );
    for i in 0..32 {
        src.push_str(&format!("fn spare_{i}() -> u32 {{ {i}u32 }}\n"));
    }
    let edit = src.replace("helper(42u32)", "helper(43u32)");
    let duplicate = edit.replace("helper(43u32)", "helper(helper(43u32))");
    let once = edit.replace("helper(43u32)", "43u32");
    let detached = once.replace("helper(11u32)", "11u32");
    let indirect = |s: &str| s.replace("{ x }", "{ later(x) }");
    let reconnect = indirect(&edit);
    let unused = reconnect
        .replace("#[derive(Direct, Other)]", "#[derive(Direct)]")
        .replace("helper(43u32)", "43u32");
    // Even the untaken branch must not read a generated declaration.
    let unselected = indirect(&once).replace(
        "`impl Other for S { fn other(&self) -> u32 { helper(11u32) } }`",
        "if false { `impl Other for S { fn other(&self) -> u32 { helper(11u32) } }` }
         else { `impl Other for S { fn other(&self) -> u32 { 11u32 } }` }",
    );
    let repaired = unselected.replace("helper(11u32)", "11u32");
    // Only the selected dictionary changes. Both calls name the same
    // declared member, but just one override reaches a generated read.
    let safe = format!(
        "{}
        struct Safe {{}}
        struct Forward {{}}
        impl Direct for Safe {{ fn fixed(&self) -> u32 {{ 42u32 }} }}
        impl Direct for Forward {{ fn fixed(&self) -> u32 {{ later(0u32) }} }}",
        src.replace("{ x }", "{ let a = Safe {}; a.fixed() }")
    );
    let forward = safe.replace("let a = Safe", "let a = Forward");
    let fixed = forward.replace("later(0u32)", "41u32");
    // Also switch the selected implementation in an unplaced quote,
    // after disconnecting the helper from both method bodies.
    let quoted_safe = safe
        .replace("#[derive(Direct, Other)]", "#[derive(Direct)]")
        .replace("helper(42u32)", "42u32")
        .replace("helper(11u32)", "let a = Safe {}; a.fixed()");
    let quoted_forward = quoted_safe.replacen("let a = Safe", "let a = Forward", 1);
    let generic = |s: &str| {
        s.replace("a.fixed()", "relay(&a)").replace(
            "fn read(a: A) -> u32 { relay(&a) }",
            "fn read(a: A) -> u32 { a.fixed() }",
        ) + "\nfn relay<T: Direct>(x: &T) -> u32 { invoke(&x) }"
            + "\nfn invoke<T: Direct>(x: &T) -> u32 { x.fixed() }"
    };
    let nested = |s: &str| {
        s.replace("{}; a.fixed()", "{}; let w = Wrap { value: a }; w.fixed()")
            + "\nstruct Wrap<T> { value: T }"
            + "\nimpl<T: Direct> Direct for Wrap<T> { fn fixed(&self) -> u32 { invoke(&self.value) } }"
            + "\nfn invoke<T: Direct>(x: &T) -> u32 { x.fixed() }"
    };
    let nested_forward = nested(&forward);
    let nested_ignore = nested_forward.replace("invoke(&self.value)", "42u32");
    let generic_safe = generic(&safe);
    let generic_forward = generic(&forward);
    let inherited = |s: &str| {
        s.replace("relay<T: Direct>", "relay<T: Child>")
            + "\ntrait Parent: Direct {} trait Child: Parent {}"
            + "\nimpl Parent for Safe {} impl Child for Safe {}"
            + "\nimpl Parent for Forward {} impl Child for Forward {}"
    };
    let child = inherited(&generic_safe) + "\nimpl Parent for A {} impl Child for A {}";
    // An inherited dictionary can need another implementation which
    // itself needs the child implementation's bound.
    let deep = child.replace(
        "relay(&a)",
        "let w = Outer { item: Wrap { value: a } }; relay(&w)",
    ) + "\nstruct Wrap<T> { value: T } struct Outer<T> { item: T }"
        + "\nimpl<T: Direct> Direct for Wrap<T> { fn fixed(&self) -> u32 { self.value.fixed() } }"
        + "\nimpl<T: Direct> Direct for Outer<T> { fn fixed(&self) -> u32 { self.item.fixed() } }"
        + "\nimpl<T: Parent> Parent for Outer<Wrap<T>> {}"
        + "\nimpl<T: Child> Child for Outer<Wrap<T>> {}";
    // The receiver and the method argument travel through different
    // bound positions. Only the method argument reads a generated item.
    let method = safe.replace(
        "Safe {}; a.fixed()",
        "Safe {}; let b = Forward {}; a.apply(&b)",
    ) + "\ntrait Apply { fn apply<T: Direct>(&self, other: &T) -> u32; }"
        + "\nimpl Apply for Safe { fn apply<T: Direct>(&self, other: &T) -> u32 { other.fixed() } }";
    let through = method.replace("a.apply(&b)", "pass(&a, &b)")
        + "\nfn pass<X: Apply, Y: Direct>(x: &X, y: &Y) -> u32 { flip(&y, &x) }"
        + "\nfn flip<Y: Direct, X: Apply>(y: &Y, x: &X) -> u32 { x.apply(&y) }";
    // Ignoring Forward and reading Safe are legal together. Combining
    // the arguments across calls would invent a read of Forward.
    let paired = through.replace(
        "pass(&a, &b)",
        "let e = Ignore {}; let _r = pass(&e, &b); pass(&a, &a)",
    ) + "\nstruct Ignore {} impl Apply for Ignore { fn apply<T: Direct>(&self, other: &T) -> u32 { 0u32 } }";
    let crossed = paired.replace("pass(&a, &a)", "pass(&a, &b)");
    let reverse = paired.replace("pass(&e, &b); pass(&a, &a)", "pass(&a, &a); pass(&e, &b)");
    let deep_read = deep.replace("let a = Safe", "let a = Forward");
    let generated_parent = child.replace("let a = Safe", "let a = A");
    let ignore_parent = generated_parent.replace("x.fixed()", "17u32");
    let ignored = generic_forward.replace("x.fixed()", "17u32");
    let both = generic_safe.replace(
        "let a = Safe {}; relay(&a)",
        "let a = Safe {}; let b = Forward {}; let _x = relay(&a); relay(&b)",
    );
    for (label, text, valid) in [
        ("initial", &src, true),
        ("argument", &edit, true),
        ("duplicate", &duplicate, true),
        ("one left", &once, true),
        ("still reachable", &indirect(&once), false),
        ("repair", &once, true),
        ("last removed", &detached, true),
        ("ordinary", &indirect(&detached), true),
        ("reconnected", &reconnect, false),
        ("unused", &unused, false),
        ("unselected", &unselected, false),
        ("remove from unselected", &repaired, true),
        ("written override", &safe, true),
        ("switch override", &forward, false),
        ("repair override", &fixed, true),
        ("restore edge", &forward, false),
        ("switch back", &safe, true),
        ("unplaced safe override", &quoted_safe, true),
        ("unplaced forwarding override", &quoted_forward, false),
        ("repair unplaced override", &quoted_safe, true),
        ("forward safe dictionary", &generic_safe, true),
        ("forward reading dictionary", &generic_forward, false),
        ("ignore dictionary", &ignored, true),
        ("invoke again", &generic_forward, false),
        ("two dictionaries", &both, false),
        ("safe only", &generic_safe, true),
        ("unplaced generic", &generic(&quoted_forward), false),
        ("unplaced generic repair", &generic(&quoted_safe), true),
        ("inherited safe", &inherited(&generic_safe), true),
        ("inherited override", &inherited(&generic_forward), false),
        ("inherited ignored", &inherited(&ignored), true),
        (
            "unplaced inherited",
            &inherited(&generic(&quoted_forward)),
            false,
        ),
        (
            "unplaced inherited repair",
            &inherited(&generic(&quoted_safe)),
            true,
        ),
        ("inherited written parent", &child, true),
        ("inherited generated parent", &generated_parent, false),
        ("inherited unused parent", &ignore_parent, true),
        ("restore inherited read", &generated_parent, false),
        ("restore written parent", &child, true),
        ("nested parent safe", &deep, true),
        ("nested parent read", &deep_read, false),
        ("nested parent repair", &deep, true),
        ("method argument", &method, false),
        (
            "method ignored",
            &method.replace("other.fixed()", "42u32"),
            true,
        ),
        ("method via reordered bounds", &through, false),
        (
            "method repaired",
            &through.replace("b = Forward {}", "b = Safe {}"),
            true,
        ),
        ("independent calls", &paired, true),
        ("changed argument", &crossed, false),
        ("restore argument", &paired, true),
        ("reverse calls", &reverse, true),
        (
            "reverse read",
            &reverse.replace("pass(&a, &a)", "pass(&a, &b)"),
            false,
        ),
        ("nested safe", &nested(&safe), true),
        ("nested override", &nested_forward, false),
        ("nested ignored", &nested_ignore, true),
        ("unplaced nested override", &nested(&quoted_forward), false),
        ("unplaced nested repair", &nested(&quoted_safe), true),
        ("restore", &src, true),
    ] {
        let (r, _) = session.resolve(std, live_module(text), 1);
        assert_eq!(r.errors(), 0, "{label}: {}", r.render());
        memory.1.as_mut().unwrap().advance(&r, 2, |_| false);
        let (warm, work) = check_for_export(types, &r, 2, std.target(), Some((&memory, false)));
        let (fresh, _) = check_for_export(types, &r, 1, std.target(), None);
        assert_eq!(warm.render(&r), fresh.render(&r), "{label}");
        assert_eq!(warm.errors() == 0, valid, "{label}: {}", warm.render(&r));
        if valid {
            assert_eq!(
                typed_out::into_trees(&r, warm),
                typed_out::into_trees(&r, fresh),
                "{label}"
            );
        } else {
            assert!(
                warm.render(&r).contains("depends on a generated method"),
                "{label}: {}",
                warm.render(&r)
            );
        }
        memory.1 = work.resident;
        let saved = memory.1.as_ref().unwrap();
        if matches!(label, "argument" | "duplicate") {
            assert!(saved.sparse && saved.visited == 2);
        }
    }
}

#[test]
fn empty_implementation_uses_the_same_guest_as_an_empty_items_splice() {
    for body in [
        "`impl S {}`",
        "let xs: Items = ``; `impl S { $xs }`",
        "let result: Impl<S> = `impl S {}`; result",
    ] {
        let source = format!(
            "use std::macros::{{Struct, Impl, Items}}; macro fn empty<S>(s: Struct<S>) -> Impl<S> {{ {body} }} #[derive(empty)] struct P {{ x: u32 }} fn read(p: &P) -> u32 {{ p.x }}"
        );
        let (std, types) = prefix();
        let files = PackageSource::from_example(&source);
        let parsed = parse_all(&files, 1);
        let r = proverb_resolve::resolve_beside(std, files, parsed, 1);
        let (checked, work) = check_for_export(types, &r, 1, std.target(), None);
        assert_eq!(r.errors(), 0, "{}", r.render());
        assert_eq!(checked.errors(), 0, "{source}\n{}", checked.render(&r));
        assert_eq!(work.macros.evaluations, 1, "{source}");
        assert_eq!(work.macros.placements, 1, "{source}");
        for (_, tree) in typed_out::into_trees(&r, checked) {
            tree.unwrap();
        }
    }
}

#[test]
fn derive_options_select_methods_for_same_shape_subjects() {
    check_derive_options(OPTIONS);
    let optional = OPTIONS
        .replace(
            "prefix: bool, upper: Option<bool>",
            "prefix: Option<bool>, upper: bool",
        )
        .replace("prefix = true", "upper = true")
        .replace(
            "let mut gs",
            "let p = match o.prefix { Some(b) => b, None => true }; let mut gs",
        )
        .replace("if o.prefix", "if p");
    check_derive_options(&optional);
}

fn check_derive_options(src: &str) {
    let (r, c) = after_prefix(PackageSource::from_example(src));
    assert_eq!(r.errors(), 0, "{}", r.render());
    assert_eq!(c.errors(), 0, "{}", c.render(&r));
    for (_, tree) in typed_out::into_trees(&r, c) {
        tree.unwrap();
    }
}

const OPTIONS: &str = r#"use std::macros::{Struct, Impl, Items, concat};
use std::logical::PartialEquiv; use std::logical::Equiv; #[derive(Copy, Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Literal, Structural)]
struct Opts { prefix: bool, upper: Option<bool> }

macro fn getters<S>(s: Struct<S>, o: Opts) -> Impl<S> {
    let mut gs: Items = ``;
    for f in s.fields { gs += `fn $(concat(if o.prefix { "get_" } else { "read_" }, f.name))(&self) -> &$(f.ty) { &self.$f }`; }
    `impl S { $gs }`
}

#[derive(getters(prefix = true))]
struct P { x: u32 }

fn f(p: &P) -> &u32 { p.get_x() }
#[derive(getters(upper = true, prefix = false))]
struct Q { x: u32 }
fn g(q: &Q) -> &u32 { q.read_x() }
"#;

#[test]
fn derive_options_receive_immutable_text_by_value() {
    let src = include_str!("../../testkit/tests/source-runs/macro-text-options.prvb");
    check_derive_options(src);
    let malformed = src.replace(r#"["same_"; 2]"#, r#"["same_"; 3]"#);
    let (r, c) = after_prefix(PackageSource::from_example(&malformed));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let report = c.render(&r);
    assert_eq!(c.errors(), 1, "{report}");
    assert!(
        report.contains("error[P0200]: expected `[Static<str>; 2]`, found `[Static<str>; 3]`")
            && report.contains("main.prvb:20:27"),
        "{report}"
    );
}

#[test]
fn derive_options_recheck_edited_arguments_and_constants() {
    let original = OPTIONS.replace(
        "#[derive(getters(prefix = true))]",
        "const FLAG: bool = true;\n#[derive(getters(prefix = FLAG))]",
    );
    let changed = original.replace("bool = true;", "bool = false;");
    let literal = changed.replace("prefix = FLAG", "prefix = true");
    compare_member_edits(
        "get_x",
        &[
            (original.clone(), true),
            (changed.clone(), false),
            (changed.replace("p.get_x", "p.read_x"), true),
            (literal.clone(), true),
            (literal.replace("prefix = true", "prefix = false"), false),
            (original.clone(), true),
        ],
    );
}

#[test]
fn computed_counts_republish_before_checking_callers() {
    let src = include_str!("../../testkit/tests/source-runs/macro-computed-count.prvb");
    // This harness starts after driver closure lowering. Use an explicit
    // match here and run the closure form in the driver tests.
    let source = src.replace(
        "f.attrs.get<Rename>().map(|r| r.to).unwrap_or(0u32)",
        "match f.attrs.get<Rename>() { Some(r) => r.to, None => 0u32 }",
    );
    let src = source.as_str();
    let same_count = src.replace("43u32,", "21u32,");
    let longer = src
        .replace("wrapping_add(1usize)", "wrapping_add(2usize)")
        .replace("43u32,", "43u32, 19u32,");
    let repaired = longer.replace("-> [u32; 3]", "-> [u32; 4]");
    let empty = src
        .replace("#[attr(Rename { to: 1u32 })] user_id: u64, name: u32", "")
        .replace("-> [u32; 3]", "-> [u32; 1]");
    compare_member_edits(
        "expected `[u32; 3]`, found `[u32; 4]`",
        &[
            (src.to_owned(), true),
            (same_count, true),
            (longer, false),
            (repaired, true),
            (empty.split("fn main").next().unwrap().to_owned(), true),
            (src.to_owned(), true),
        ],
    );
}

fn compare_member_edits(reason: &str, edits: &[(String, bool)]) {
    let (std, types) = prefix();
    for resident in [false, true] {
        let mut memory = Memory(Default::default(), resident.then(Default::default));
        for (source, valid) in edits {
            let files = PackageSource::from_example(source);
            let parsed = parse_all(&files, 1);
            let r = proverb_resolve::resolve_beside(std, files, parsed, 1);
            assert_eq!(r.errors(), 0, "{}", r.render());
            let (warm, reuse) =
                check_for_export(types, &r, 2, std.target(), Some((&memory, false)));
            let (fresh, _) = check_for_export(types, &r, 1, std.target(), None);
            assert_eq!(
                fresh.errors() == 0,
                *valid,
                "{source}\n{}",
                fresh.render(&r)
            );
            assert_eq!(warm.render(&r), fresh.render(&r), "{source}");
            if *valid {
                let trees = typed_out::into_trees(&r, warm);
                assert!(!trees.is_empty() && trees.iter().all(|(_, t)| t.is_ok()));
                assert_eq!(trees, typed_out::into_trees(&r, fresh), "{source}");
            } else {
                assert!(fresh.render(&r).contains(reason), "{}", fresh.render(&r));
            }
            if resident {
                memory.1 = reuse.resident;
            }
        }
    }
}

#[test]
fn derive_options_check_record_fields_before_publication() {
    let src = r#"use std::macros::{Struct, Impl};
use std::logical::PartialEquiv; use std::logical::Equiv; #[derive(Copy, Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Literal, Structural)]
struct Config { width: usize, upper: Option<bool> }
const WIDTH: usize = 4 * 8;
macro fn make<S>(s: Struct<S>, config: Config) -> Impl<S> { `impl S {}` }
#[derive(make(width = WIDTH))]
struct P {}
"#;
    // As a key in an assignment, derive names a field.
    check_derive_options(&src.replace("width", "derive"));
    for (args, expected) in [
        ("width = WIDTH", None),
        (
            "width = WIDTH, derive(Clone)",
            Some("make takes no derives"),
        ),
        ("derive(), width = WIDTH", Some("make takes no derives")),
        (
            "true",
            Some("arguments of a macro in a derive list are written key = value"),
        ),
        (
            "Config { width: 3usize, upper: None }",
            Some("the options of make are given by name"),
        ),
        ("upper = false, width = 3usize", None),
        ("upper = true", Some("option width is not given")),
        (
            "width = 3usize, extra = true",
            Some("Config has no field extra"),
        ),
        (
            "width = WIDTH, width = WIDTH",
            Some("this macro option is given twice"),
        ),
        ("width = true", Some("expected `usize`, found `bool`")),
    ] {
        let source = src.replace("width = WIDTH", args);
        let (r, checked) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let report = checked.render(&r);
        assert_eq!(
            checked.errors(),
            usize::from(expected.is_some()),
            "{source}\n{report}"
        );
        if let Some(reason) = expected {
            assert!(report.contains(reason), "{report}");
        }
    }
}

#[test]
fn derive_options_flow_into_methods_with_reserved_signatures() {
    let src = r#"use std::macros::{Struct, Impl};
use std::logical::PartialEquiv; use std::logical::Equiv; #[derive(Copy, Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Literal, Structural)]
struct Config { width: usize }
const WIDTH: usize = 4 * 8;
macro fn make<S>(s: Struct<S>, config: Config) -> Impl<S> {
    `impl S { fn width() -> usize { $(config.width) } }`
}
#[derive(make(width = WIDTH))]
struct P {}
fn read() -> usize { P::width() }
"#;
    check_derive_options(src);
    let missing = src.replace("make(width = WIDTH)", "make");
    let (r, c) = after_prefix(PackageSource::from_example(&missing));
    assert!(
        c.render(&r).contains("option width is not given"),
        "{}",
        c.render(&r)
    );
}

#[test]
fn derive_options_reject_layout_observations_by_identity() {
    let src = r#"use std::macros::{Struct, Impl};
use std::mem::{size_of as bytes, align_of};
use std::logical::PartialEquiv; use std::logical::Equiv; #[derive(Copy, Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Literal, Structural)]
struct Config { width: usize }
fn inner() -> usize { bytes<u32>() }
fn outer() -> usize { inner() }
fn size_of() -> usize { 4usize }
macro fn make<S>(s: Struct<S>, config: Config) -> Impl<S> { `impl S {}` }
#[derive(make(width = WIDTH))]
struct P {}
"#;
    for (arg, reason) in [
        (
            "bytes<u32>()",
            "an argument of a macro does not use size_of",
        ),
        ("outer()", "an argument of a macro does not use size_of"),
        (
            "align_of<u32>()",
            "an argument of a macro does not use align_of",
        ),
        (
            "size_of()",
            "this macro argument must be a constant expression",
        ),
    ] {
        let source = src.replace("WIDTH", arg);
        let (r, c) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(r.errors(), 0, "{}", r.render());
        assert_eq!(c.errors(), 1, "{}", c.render(&r));
        assert!(c.render(&r).contains(reason), "{}", c.render(&r));
    }
}

#[test]
fn declaration_views_stay_read_only_through_mutable_locals() {
    let src = r#"use std::macros::{Struct, Impl};
macro fn inspect<S>(s: Struct<S>) -> Impl<S> {
    BODY
    `impl S {}`
}
#[derive(inspect)]
struct Pair { a: u32 }
"#;
    for (body, reason) in [
        (
            r#"s.name = "Other";"#,
            "name of a declaration cannot be assigned",
        ),
        (
            "let mut t = s; t.name = t.name;",
            "name of a declaration cannot be assigned",
        ),
        (
            "let mut t = s; t.fields = t.fields;",
            "field list of a declaration cannot be assigned",
        ),
        (
            "let mut t = s; let p = &mut t.name;",
            "name of a declaration cannot be borrowed",
        ),
    ] {
        let source = src.replace("BODY", body);
        let (r, c) = after_prefix(PackageSource::from_example(&source));
        let report = c.render(&r);
        assert_eq!(r.errors(), 0, "{}", r.render());
        assert!(report.contains(reason), "{source}\n{report}");
    }
}

#[test]
fn macro_local_aliases_update_the_original_value() {
    let src = OPTIONS
        .replace(
            "let mut gs",
            "let mut flip = false; { let slot = &mut flip; slot = o.prefix; } let mut gs",
        )
        .replace("if o.prefix", "if flip");
    check_derive_options(&src);
}

#[test]
fn derive_options_pass_shared_records_through_ordinary_helpers() {
    let src = OPTIONS
        .replace(
            "macro fn getters",
            "fn prefix_of(o: &Opts) -> bool { o.prefix }\nmacro fn getters",
        )
        .replace("if o.prefix", "if prefix_of(&o)");
    check_derive_options(&src);
    let nested = src
        .replace(
            "fn prefix_of",
            "fn enabled(flag: &bool) -> bool { flag }\nfn prefix_of",
        )
        .replace("{ o.prefix }", "{ enabled(&o.prefix) }");
    check_derive_options(&nested);
    let reversed = nested
        .replace("{ flag }", "{ !flag }")
        .replace("p.get_x()", "p.read_x()")
        .replace("q.read_x()", "q.get_x()");
    compare_member_edits(
        "get_x",
        &[
            (nested.clone(), true),
            (nested.replace("{ flag }", "{ !flag }"), false),
            (reversed, true),
            (src, true),
        ],
    );
}

#[test]
fn fallible_derives_unwrap_only_the_returned_implementation() {
    let src = r#"use std::macros::{Struct, Impl, Error};
macro fn unit_impl<S>(s: Struct<S>) -> Result<Impl<S>, Error> {
    let i: Impl<S> = `impl S { fn unit() {} }`;
    Ok(i)
}
#[derive(unit_impl)]
struct P {}
fn f() { P::unit(); }
"#;
    check_derive_options(src);
    check_derive_options(&src.replace("fn unit() {}", "").replace("P::unit();", ""));
}

#[test]
fn fallible_derives_reject_only_when_an_error_is_returned() {
    let src = r#"use std::macros::{Struct, Impl, Error};
macro fn nonempty<S>(s: Struct<S>) -> Result<Impl<S>, Error> {
    if s.fields.is_empty() { return Err(Error::at(s, "a field is required")); }
    let i: Impl<S> = `impl S {}`;
    Ok(i)
}
#[derive(nonempty)]
struct One { x: u32 }
"#;
    for source in [
        src.to_owned(),
        src.replace("impl S {}", "impl S { fn unused() {} }"),
    ] {
        check_derive_options(&source);
        let empty = source.replace("x: u32", "");
        let (r, c) = after_prefix(PackageSource::from_example(&empty));
        let report = c.render(&r);
        assert_eq!(r.errors(), 0, "{}", r.render());
        assert_eq!(c.errors(), 1, "{report}");
        assert!(
            report.contains("error[P0271]: a field is required"),
            "{report}"
        );
        assert!(report.contains("main.prvb:8:8"), "{report}");
        assert!(report.contains("rejected by macro `nonempty`"), "{report}");
        assert!(
            report.contains("7 | #[derive(nonempty)]") && report.contains("requested here"),
            "{report}"
        );
        let moved = empty.replace("struct One", "\nstruct Another");
        compare_member_edits(
            "a field is required",
            &[
                (source.clone(), true),
                (empty, false),
                (moved.clone(), false),
                (moved.replace("#[derive(nonempty)]", ""), true),
                (source, true),
            ],
        );
    }
}

#[test]
fn fallible_derives_cannot_blame_an_ordinary_value() {
    let src = r#"use std::macros::{Struct, Impl, Error};
macro fn bad<S>(s: Struct<S>) -> Result<Impl<S>, Error> {
    let bad = Error::at(true, "oops");
    let i: Impl<S> = `impl S {}`;
    Ok(i)
}
#[derive(bad)]
struct P {}
"#;
    let (r, c) = after_prefix(PackageSource::from_example(src));
    let report = c.render(&r);
    assert!(
        report.contains("a macro error needs an expression or declaration input"),
        "{report}"
    );
}

#[test]
fn a_declaration_quote_needs_its_category_before_header_reservation() {
    let src = r#"use std::macros::{Struct, Impl, Error};
macro fn build<S>(s: Struct<S>) -> Result<Impl<S>, Error> {
    Ok(`impl S { fn unit() {} }`)
}
"#;
    let (r, c) = after_prefix(PackageSource::from_example(src));
    let report = c.render(&r);
    assert_eq!(c.errors(), 1, "{report}");
    assert!(
        report.contains("name the template with a typed `let`"),
        "{report}"
    );
    assert!(report.contains(":3:8"), "{report}");
}

#[test]
fn a_total_macro_handles_both_arms_of_a_helper_result() {
    check_derive_options(include_str!(
        "../../testkit/tests/source-runs/macro-handled-result.prvb"
    ));
}

#[test]
fn a_local_result_does_not_turn_the_entry_into_a_fallible_macro() {
    check_derive_options(
        r#"use std::macros::{Expr, Error};
macro fn local(e: Expr<u32>, ok: bool) -> Expr<u32> {
    let r = if ok { Ok(e) } else { Err(Error::at(e, "recovered")) };
    let fallback: Expr<u32> = `42u32`;
    match r { Ok(x) => x, Err(_) => fallback }
}
fn main() -> u32 { local!(1u32, true) | local!(0u32, false) }
"#,
    );
}

#[test]
fn name_arguments_and_payloads_remain_checked() {
    let src = include_str!("../../testkit/tests/source-runs/macro-handled-result.prvb");
    for (bad, reason) in [
        (
            src.replace("choose!(\"wide\")", "choose!(1u32)"),
            "a name argument needs a string literal",
        ),
        (
            src.replace("Err(\"unknown width\")", "Err(true)"),
            "expected `Name`, found `bool`",
        ),
        (
            src.replace("choose!(\"wide\")", "width(\"wide\")"),
            "a macro helper can only run while computing code",
        ),
    ] {
        let (r, c) = after_prefix(PackageSource::from_example(&bad));
        let report = c.render(&r);
        assert_eq!(c.errors(), 1, "{report}");
        assert!(report.contains(reason), "{report}");
    }
}

#[test]
fn written_method_parameters_bind_in_computed_trait_bodies() {
    let src = r#"use std::macros::{Struct, Impl, concat, Name};
trait Describe { fn describe(&self) -> &str; }
fn label(s: Name) -> Name { concat(s, "!") }
macro fn loud<S>(s: Struct<S>) -> Impl<S: Describe> {
    `impl Describe for S { fn describe(&self) -> &str { $(label(s.name)) } }`
}
#[derive(loud)]
struct P { x: u32 }
fn f(p: &P) -> &str { p.describe() }
"#;
    check_derive_options(src);
    check_derive_options(&src.replace(
        "#[derive(loud)]",
        "derive Describe using loud;\n#[derive(Describe)]",
    ));
}

#[test]
fn written_method_parameters_are_lexical_even_with_an_inner_shadow() {
    let src = include_str!("../../testkit/tests/source-runs/macro-written-binders.prvb");
    check_derive_options(src);
    let mixed = src
        .replace("Struct, Impl", "Struct, Impl, Var")
        .replace(
            "let enabled",
            "let me: Var<S> = Var::receiver(); let enabled",
        )
        .replace(
            "fn select(&self, x: u32) -> u32 {",
            "fn select(&$me, x: u32) -> u32 {",
        )
        .replace("let _r = &self;", "let _r = &$me;");
    check_derive_options(&mixed);
}

#[test]
fn field_attributes_control_generated_members() {
    let src = r#"use std::macros::{Struct, Impl, Items, concat};
use std::logical::PartialEquiv; use std::logical::Equiv; #[derive(Copy, Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Literal, Structural)]
struct Skip;

macro fn getters<S>(s: Struct<S>) -> Impl<S> {
    let mut gs: Items = ``;
    for f in s.fields {
        if !f.attrs.has<Skip>() { gs += `fn $(concat("get_", f.name))(&self) -> &$(f.ty) { &self.$f }`; }
    }
    `impl S { $gs }`
}

#[derive(getters)]
struct P { x: u32, #[attr(Skip)] secret: u32 }

fn f(p: &P) -> &u32 { p.get_x() }
"#;
    check_derive_options(src);
    let helper = src.replace("macro fn getters", "use std::macros::Attrs;\nfn hidden(a: Attrs) -> bool { a.has<Skip>() }\nmacro fn getters")
        .replace("f.attrs.has<Skip>()", "hidden(f.attrs)");
    for program in [src, &helper] {
        let missing = program.replace("p.get_x()", "p.get_secret()");
        let visible = missing.replace("#[attr(Skip)] ", "");
        compare_member_edits(
            "get_secret",
            &[(visible.clone(), true), (missing, false), (visible, true)],
        );
    }
}

#[test]
fn field_attributes_rejection_tracks_the_original_field() {
    let src = r#"use std::macros::{Struct, Impl, Error};
use std::logical::PartialEquiv; use std::logical::Equiv; #[derive(Copy, Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Literal, Structural)]
struct Skip;
#[derive(Copy, Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Literal, Structural)]
struct Rename { to: u32 }

macro fn serial<S>(s: Struct<S>) -> Result<Impl<S>, Error> {
    for f in s.fields.rev() {
        if f.attrs.has<Skip>() && f.attrs.has<Rename>() { return Err(Error::at(f, "a skipped field is not renamed")); }
    }
    let i: Impl<S> = `impl S {}`;
    Ok(i)
}

#[derive(serial)]
struct P { first: u32,
    #[attr(Skip)] #[attr(Rename { to: 1u32 })] x: u32 }
"#;
    let (r, c) = after_prefix(PackageSource::from_example(src));
    let report = c.render(&r);
    assert_eq!(r.errors(), 0, "{}", r.render());
    assert_eq!(c.errors(), 1, "{report}");
    assert!(report.contains("main.prvb:17:48"), "{report}");
    let fixed = src.replace("#[attr(Skip)] ", "");
    let moved = src.replace("x: u32", "\n        x: u32");
    compare_member_edits(
        "a skipped field is not renamed",
        &[
            (fixed.clone(), true),
            (src.to_owned(), false),
            (moved, false),
            (fixed, true),
        ],
    );
}

#[test]
fn field_attributes_check_payloads_even_without_a_consumer() {
    let src = r#"use std::logical::PartialEquiv; use std::logical::Equiv; #[derive(Copy, Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Literal, Structural)]
struct Rename { to: u32 }
struct User { #[attr(Rename { to: 1u32 })] x: u32 }
"#;
    check_derive_options(src);
    for (bad, reason) in [
        (src.replace("1u32", "true"), "found `bool`"),
        (src.replace("to: 1u32", "unknown: 1u32"), "unknown"),
        (
            src.replace("Rename { to: 1u32 }", "true"),
            "needs a struct or enum value",
        ),
        (
            src.replace("1u32", "read()") + "fn read() -> u32 { 1u32 }\n",
            "must be a constant",
        ),
        (
            src.replace(", Literal, Structural", ", Structural"),
            "must be `Literal`",
        ),
    ] {
        let (r, c) = after_prefix(PackageSource::from_example(&bad));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let report = c.render(&r);
        assert!(
            c.errors() > 0 && report.contains(reason) && report.contains("main.prvb:3:"),
            "{bad}\n{report}"
        );
    }
}

#[test]
fn attribute_admission_checks_unevaluated_operands_without_running_them() {
    let src = r#"use std::mem::{size_of as bytes, align_of};
use std::logical::PartialEquiv; use std::logical::Equiv; #[derive(Copy, Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Literal, Structural)]
struct Flag { on: bool }
struct User { #[attr(Flag { on: true || TEST })] x: u32 }
"#;
    for (arg, extra, reason) in [
        ("bytes<u32>() == 0usize", "", "does not use size_of"),
        ("align_of<u32>() == 0usize", "", "does not use align_of"),
        (
            "outer()",
            "fn outer() -> bool { bytes<u32>() == 0usize }",
            "does not use size_of",
        ),
        (
            "FLAG",
            "const FLAG: bool = true || bytes<u32>() == 0usize;",
            "does not use size_of",
        ),
        (
            "Aux::READY",
            "struct Aux {} impl Aux { const READY: bool = true || bytes<u32>() == 0usize; }",
            "does not use size_of",
        ),
        (
            "on",
            "const on: bool = true || bytes<u32>() == 0usize;",
            "does not use size_of",
        ),
        ("read()", "fn read() -> bool { true }", "must be a constant"),
    ] {
        let source = if arg == "on" {
            src.replace("on: true || TEST", arg)
        } else {
            src.replace("TEST", arg)
        } + extra;
        let (r, c) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let report = c.render(&r);
        assert_eq!(c.errors(), 1, "{report}");
        assert!(
            report.contains(&format!("error[P0271]: a field attribute {reason}"))
                && report.contains("main.prvb:4:22"),
            "{report}"
        );
        let repaired = source
            .replacen("|| read()", "|| true", 1)
            .replacen("|| outer()", "|| true", 1)
            .replace("bytes<u32>()", "4usize")
            .replace("align_of<u32>()", "4usize");
        check_derive_options(&repaired);
    }
    check_derive_options(&src.replace("TEST", "1usize / 0usize == 0usize"));
}

#[test]
fn omitted_option_calls_the_generic_library_method() {
    let src = r#"use std::macros::{Struct, Impl, Items, concat};
use std::logical::PartialEquiv; use std::logical::Equiv; #[derive(Copy, Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Literal, Structural)]
struct Opts { prefix: Option<bool>, upper: bool }

macro fn getters<S>(s: Struct<S>, o: Opts) -> Impl<S> {
    let p = o.prefix.unwrap_or(true);
    let mut gs: Items = ``;
    for f in s.fields { gs += `fn $(concat(if p { "get_" } else { "read_" }, f.name))(&self) -> &$(f.ty) { &self.$f }`; }
    `impl S { $gs }`
}

#[derive(getters(upper = true))]
struct P { x: u32 }

fn f(p: &P) -> &u32 { p.get_x() }
"#;
    check_derive_options(src);
    let two = src
        .replace("upper: bool", "upper: Option<u32>")
        .replace("upper = true", "upper = 7u32")
        .replace("if p {", "if p && o.upper.unwrap_or(0u32) == 7u32 {");
    check_derive_options(&two);
    check_derive_options(
        &two.replace("upper = 7u32", "prefix = true")
            .replace("p.get_x()", "p.read_x()"),
    );
    let supplied = src.replace("upper = true", "prefix = false, upper = true");
    let read = supplied.replace("p.get_x()", "p.read_x()");
    check_derive_options(&read);
    compare_member_edits(
        "get_x",
        &[
            (src.to_owned(), true),
            (supplied, false),
            (read, true),
            (src.to_owned(), true),
        ],
    );
}

#[test]
fn field_attributes_each_producer_observes_its_own_key() {
    let src = r#"use std::macros::{Struct, Impl, Items, concat};
use std::logical::PartialEquiv; use std::logical::Equiv; #[derive(Copy, Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Literal, Structural)]
struct Skip;
#[derive(Copy, Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Literal, Structural)]
struct Hide;

macro fn getters<S>(s: Struct<S>) -> Impl<S> {
    let mut gs: Items = ``;
    for f in s.fields {
        if !f.attrs.has<Skip>() { gs += `fn $(concat("get_", f.name))(&self) -> &$(f.ty) { &self.$f }`; }
    }
    `impl S { $gs }`
}

macro fn readers<S>(s: Struct<S>) -> Impl<S> {
    let mut gs: Items = ``;
    for f in s.fields {
        if !f.attrs.has<Hide>() { gs += `fn $(concat("read_", f.name))(&self) -> &$(f.ty) { &self.$f }`; }
    }
    `impl S { $gs }`
}

#[derive(getters)]
struct P { #[attr(Hide)] x: u32 }
#[derive(readers)]
struct Q { #[attr(Skip)] x: u32 }
fn p(a: &P) -> &u32 { a.get_x() }
fn q(a: &Q) -> &u32 { a.read_x() }
"#;
    check_derive_options(src);
    for (from, to, missing) in [
        ("attr(Hide)", "attr(Skip)", "get_x"),
        ("attr(Skip)", "attr(Hide)", "read_x"),
    ] {
        compare_member_edits(
            missing,
            &[
                (src.to_owned(), true),
                (src.replace(from, to), false),
                (src.to_owned(), true),
            ],
        );
    }
}

#[test]
fn field_attributes_get_returns_checked_data() {
    let src = r#"use std::macros::{Struct, Impl, Items, concat};
use std::logical::PartialEquiv; use std::logical::Equiv; #[derive(Copy, Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Literal, Structural)]
struct Rename { enabled: bool, to: u32 }

macro fn readers<S>(s: Struct<S>) -> Impl<S> {
    let mut gs: Items = ``;
    for f in s.fields {
        let key = match f.attrs.get<Rename>() { Some(r) => r.enabled && r.to == 1u32, None => false };
        gs += `fn $(concat(if key { "id_" } else { "get_" }, f.name))(&self) -> &$(f.ty) { &self.$f }`;
    }
    `impl S { $gs }`
}

#[derive(readers)]
struct P { #[attr(Rename { to: 1u32, enabled: true })] x: u32, y: u32 }

fn f(p: &P) -> &u32 { p.id_x() }
fn g(p: &P) -> &u32 { p.get_y() }
"#;
    check_derive_options(src);
    let named = src
        .replace(
            "#[attr(Rename { to: 1u32, enabled: true })]",
            "#[attr(KEY)]",
        )
        .replace(
            "#[derive(readers)]",
            "const KEY: Rename = Rename { enabled: true, to: 1u32 };\n#[derive(readers)]",
        );
    check_derive_options(&named);
    let altered = named.replace("enabled: true", "enabled: false");
    compare_member_edits(
        "id_x",
        &[(named.clone(), true), (altered, false), (named, true)],
    );
    let changed = src.replace("to: 1u32", "to: 2u32");
    let fixed = changed.replace("p.id_x()", "p.get_x()");
    compare_member_edits(
        "id_x",
        &[
            (src.to_owned(), true),
            (changed, false),
            (fixed, true),
            (src.to_owned(), true),
        ],
    );
}

#[test]
fn callback_evidence_tracks_the_implementation_body() {
    let src = include_str!("../../testkit/tests/source-runs/macro-callback.prvb")
        .replace("struct Rename", "pub struct Rename")
        .replace(
            "macro fn getters",
            r#"use foundation::option::Transform;

#[derive(Copy, Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Literal, Structural)]
struct Pick {}
impl Transform<Rename> for Pick {
    type Output = u32;
    fn apply(self, value: Rename) -> u32 { value.to }
}
macro fn getters"#,
        )
        .replace("map(|r| r.to)", "map(Pick {})");
    check_derive_options(&src);
    let changed = src.replace("value.to", "0u32");
    let fixed = changed.replace("u.get_id()", "u.get_user_id()");
    compare_member_edits(
        "has no method `get_id`",
        &[
            (src.clone(), true),
            (changed, false),
            (fixed, true),
            (src, true),
        ],
    );
}

#[test]
fn implementation_requires_methods_from_checked_item_helpers() {
    let source = r#"use std::macros::{Impl, Struct, Items, concat};
fn parts<T>(s: Struct<T>) -> Items {
    `struct $(concat(s.name, "Box")) { inner: T }`
}
macro fn mount<S>(s: Struct<S>) -> Impl<S> {
    let items = parts(s);
    `impl S { $items }`
}
#[derive(mount)]
struct P { x: u32 }
"#;
    let (resolved, checked) = after_prefix(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let errors = checked.render(&resolved);
    assert_eq!(checked.errors(), 1, "{errors}");
    assert!(
        errors.contains("expected a checked function") && errors.contains("9:10"),
        "{errors}"
    );
    let repaired = source.replace(
        "struct $(concat(s.name, \"Box\")) { inner: T }",
        "fn $(concat(s.name, \"Box\"))() -> u32 { 43u32 }",
    );
    let (resolved, checked) = after_prefix(PackageSource::from_example(&repaired));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
}

#[test]
fn records_from_checked_helpers_reach_earlier_signatures() {
    let src = r#"use std::macros::{Struct, Items, concat};
fn wrapper<S>(s: Struct<S>) -> Items { `struct $(concat(s.name, "Box")) { inner: S }` }

macro fn boxed<S>(s: Struct<S>) -> Items { wrapper(s) }

#[derive(boxed)]
struct P { x: u32 }

fn f(p: P) -> PBox { PBox { inner: p } }
"#;
    let (std, types) = prefix();
    let target = proverb_target::Target::host();
    let resolved = proverb_elab::macro_code::resolve_records(std, types, &live_module(src), 1)
        .expect("typed declaration stage");
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let (checked, _) = check_for_export(types, &resolved, 1, target, None);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    for (_, tree) in typed_out::emit_all(&resolved, &checked) {
        tree.unwrap();
    }
}

#[test]
fn record_publication_preserves_order_and_aborts_on_late_collisions() {
    let (std, types) = prefix();
    let source = include_str!("../../testkit/tests/source-runs/macro-record-helper.prvb");
    let resolve = |s: &str| {
        proverb_elab::macro_code::resolve_records(std, types, &live_module(s), 1)
            .expect("typed declaration stage")
    };
    let good = resolve(source);
    assert_eq!(good.errors(), 0, "{}", good.render());
    let origin = |name: &str| {
        let item = good.world.item(good.world.by_name[name][0]);
        good.world
            .file(item.file)
            .expansion
            .as_ref()
            .unwrap()
            .origin(item.name_span.start)
            .unwrap()
            .at
    };
    assert!(origin("PBox").start < origin("Nothing").start);
    let conflict = resolve(&format!("{source}\nstruct Nothing {{}}"));
    assert!(
        conflict.render().contains("`Nothing` is already declared"),
        "{}",
        conflict.render()
    );
    assert!(!conflict.world.by_name.contains_key("PBox"));
    let wrong = resolve(&source.replace("inner: p", "inner: 0u32"));
    assert_eq!(wrong.errors(), 0, "{}", wrong.render());
    let (checked, _) = check_for_export(types, &wrong, 1, proverb_target::Target::host(), None);
    let errors = checked.render(&wrong);
    assert_eq!(checked.errors(), 1, "{errors}");
    assert!(errors.contains("expected `P`, found `u32`"), "{errors}");
}

#[test]
fn assignment_to_a_generated_field_checks_the_unplaced_method() {
    let src = include_str!("../../testkit/tests/source-runs/macro-assign-field.prvb");
    let (r, c) = after_prefix(PackageSource::from_example(src));
    assert_eq!(r.errors(), 0, "{}", r.render());
    assert_eq!(c.errors(), 0, "{}", c.render(&r));

    let definition = src.split_once("#[derive(builder)]").unwrap().0;
    for (from, to, code, token) in [
        ("let mut next", "let next", codes::NOT_MUTABLE, "next.$slot"),
        ("Some(v)", "Some(true)", codes::MISMATCH, "Some(true)"),
    ] {
        let bad = definition.replace(from, to);
        let (r, c) = after_prefix(PackageSource::from_example(&bad));
        assert_eq!(r.errors(), 0, "{}", r.render());
        assert_eq!(c.errors(), 1, "{}", c.render(&r));
        let d = c
            .files
            .iter()
            .flat_map(|f| &f.diags)
            .find(|d| !d.is_warning())
            .unwrap();
        assert_eq!(d.code, code, "{}", c.render(&r));
        let span = d.primary.span;
        assert_eq!(&bad[span.start as usize..span.end as usize], token);
    }
}

#[test]
fn record_handle_is_distinct_from_a_subject_and_an_item_sequence() {
    let src = r#"use std::macros::{Struct, Impl, Items, concat};
fn forward(d: Struct) -> Struct { d }
macro fn view<S>(s: Struct<S>) -> Impl<S> {
    let candidate: Struct = `struct $(concat(s.name, "View")) {}`;
    let unused: Struct = forward(candidate);
    `impl S {}`
}
#[derive(view)] struct P { x: u32 }
fn f(v: P) {}
"#;
    let (r, c) = after_prefix(PackageSource::from_example(src));
    assert_eq!(r.errors(), 0, "{}", r.render());
    assert_eq!(c.errors(), 0, "{}", c.render(&r));
    assert!(!r.world.by_name.contains_key("PView"));

    let (r, _) = after_prefix(PackageSource::from_example(
        &src.replace("v: P", "v: PView"),
    ));
    assert_eq!(r.errors(), 1, "{}", r.render());
    assert!(r.render().contains("nothing named `PView` is in scope"));

    // A record's field list is readable, but cannot stand for the record.
    check_derive_options(&src.replace(
        "let unused: Struct = forward(candidate);",
        "let n = candidate.fields.len();",
    ));
    for (replacement, reason) in [
        ("s", "expected `Struct`, found `Struct<S>`"),
        (
            "candidate.fields",
            "expected `Struct`, found `ConstArray<Field>`",
        ),
        (
            "`fn another() {}`",
            "expected `Struct`, found `Fragments<Fn>`",
        ),
    ] {
        let bad = src.replace("forward(candidate)", replacement);
        let (r, c) = after_prefix(PackageSource::from_example(&bad));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let report = c.render(&r);
        assert_eq!(c.errors(), 1, "{report}");
        assert!(
            report.contains(&format!("error[P0200]: {reason}"))
                && report.contains("main.prvb:5:26"),
            "{report}"
        );
    }
}

#[test]
fn generated_records_follow_the_subjects_generic_parameters() {
    let source = include_str!("../../testkit/tests/source-runs/macro-generic-parameters.prvb");
    let (std, types) = prefix();
    for name in ["B", "Changed", "B"] {
        let text = source
            .replace(", B>", &format!(", {name}>"))
            .replace("right: B", &format!("right: {name}"))
            .replace("Marker_B", &format!("Marker_{name}"));
        let resolved =
            proverb_elab::macro_code::resolve_records(std, types, &live_module(&text), 1)
                .expect("typed declaration stage");
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        assert!(resolved.world.by_name.contains_key("Marker_A"));
        assert_eq!(resolved.world.by_name.contains_key("Marker_B"), name == "B");
        assert_eq!(
            resolved.world.by_name.contains_key("Marker_Changed"),
            name == "Changed"
        );
        let (checked, _) =
            check_for_export(types, &resolved, 1, proverb_target::Target::host(), None);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    }
}

#[test]
fn selected_helpers_determine_the_result_order_at_lookup() {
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
#[derive(make)] struct A { x: u32 }
#[derive(make)] struct B { x: u32, y: bool }
fn first_result() -> (usize, bool) { A::metric() }
fn second_result() -> (usize, bool) { B::metric() }
"#;

    let repair = provider.replace(
        "(bool, usize) { (true, 1usize)",
        "(usize, bool) { (1usize, true)",
    );
    let adapt = provider.replace(
        "second_result() -> (usize, bool)",
        "second_result() -> (bool, usize)",
    );
    for (input, bad) in [
        (provider, true),
        (repair.as_str(), false),
        (adapt.as_str(), false),
    ] {
        let (r, checked) = after_prefix(PackageSource::from_example(input));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let errors: Vec<_> = checked
            .files
            .iter()
            .flat_map(|f| &f.diags)
            .filter(|d| !d.is_warning())
            .collect();
        assert_eq!(errors.len(), usize::from(bad), "{}", checked.render(&r));
        if bad {
            let span = errors[0].primary.span;
            assert_eq!(errors[0].code, codes::MISMATCH);
            assert_eq!(
                &input[span.start as usize..span.end as usize],
                "B::metric()"
            );
            assert!(
                checked
                    .render(&r)
                    .contains("expected `(usize, bool)`, found `(bool, usize)`")
            );
        }
    }
}

#[test]
fn computed_field_lists_bind_each_type_before_publishing_the_record() {
    let (std, types) = prefix();
    let source = include_str!("../../testkit/tests/source-runs/macro-computed-fields.prvb");
    let resolve = |s: &str| {
        proverb_elab::macro_code::resolve_records(std, types, &live_module(s), 1)
            .expect("typed declaration stage")
    };
    let check = |s: &str, expected: usize| {
        let resolved = resolve(s);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let (checked, _) =
            check_for_export(types, &resolved, 1, proverb_target::Target::host(), None);
        assert_eq!(checked.errors(), expected, "{}", checked.render(&resolved));
        if expected == 0 {
            for (_, tree) in typed_out::emit_all(&resolved, &checked) {
                tree.unwrap();
            }
        }
        checked.render(&resolved)
    };
    check(source, 0);
    check(&source.replace("x: u32, y: bool", "y: bool, x: u32"), 0);
    let errors = check(&source.replace("y: bool", "y: u32"), 1);
    assert!(
        errors.contains("expected `Option<u32>`, found `Option<bool>`"),
        "{errors}"
    );
    assert!(errors.contains("slot_y"), "{errors}");
    check(
        &source
            .replace("y: bool", "y: u32")
            .replace("Some(false)", "Some(1u32)"),
        0,
    );
    let duplicate = resolve(&source.replace("fields += slot;", "fields += slot; fields += slot;"));
    assert!(
        duplicate.errors() > 0 && !duplicate.world.by_name.contains_key("PairView"),
        "{}",
        duplicate.render()
    );
}

#[test]
fn comparison_derives() {
    let source = r#"
        use std::logical::{PartialEquiv, Equiv, ModelOf};
        #[derive(Logical, Copy, PartialEquiv, Equiv)]
        struct Point { x: Nat, y: Nat }
        #[derive(Logical, Copy, PartialEquiv, Equiv)]
        enum Choice { Empty, Pair(Nat, Nat) }
        #[derive(Model, PartialEq, Eq)]
        #[model(derive(PartialEquiv, Equiv))]
        struct Record { id: u32, flag: bool }
        #[derive(Model, PartialEq, Eq)]
        #[model(derive(PartialEquiv, Equiv))]
        enum Maybe { Empty, Value(u32) }
        #[derive(Model, PartialEq, Eq)]
        #[model(derive(PartialEquiv, Equiv))]
        struct Wrap<T> { x: T }
        #[derive(Model(derive(PartialEquiv, Equiv)))]
        struct Tagged { tag: u32 }
        logic fn tags(a:ModelOf<Tagged>,b:ModelOf<Tagged>)->Prop {a == b}
        logic fn points(a: Point,b: Point) -> Prop { a == b }
        logic fn choices(a: Choice,b: Choice) -> Prop { a != b }
        logic fn records(a: ModelOf<Record>,b: ModelOf<Record>) -> Prop { a == b }
        logic fn generic<T: Logical + Copy + Equiv>(a:T, b:T)->Prop { a == b }
        fn records_eq(a: Record, b: Record) -> bool { a == b }
        fn maybe(a: Maybe, b: Maybe) -> bool { a == b }
        fn wrap(a: Wrap<u32>, b: Wrap<u32>) -> bool { a == b }
    "#;
    // PartialEq runs a library producer, so this needs the guest evaluator.
    let (resolved, checked) = after_prefix(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let trees = proverb_types::typed_out::emit_all(&resolved, &checked);
    assert!(!trees.is_empty());
    for (_, tree) in trees {
        tree.expect("the source declarations and generated impls must reach elaboration");
    }
}

#[test]
fn clone_alias_exports_the_requested_implementation() {
    let source = "use std::clone::Clone as Duplicate; #[derive(Duplicate)] struct S {}";
    let (resolved, checked) = after_prefix(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let mut found = false;
    for (_, tree) in typed_out::emit_all(&resolved, &checked) {
        let tree = tree.expect("all generated declarations must export");
        found |= tree.path_of(tree.path).ends_with("::clone");
    }
    assert!(found, "missing Clone implementation");
}

// The positive controls need the real library derives before a macro
// can inspect a value of an options type.
const OPTIONS_EVIDENCE: &str = "use std::logical::{PartialEquiv, Equiv};
#[derive(Copy, Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Literal, Structural)]";

#[test]
fn fixed_expression_macro_options_check_both_sides_of_the_boundary() {
    let cases = [
        (
            "struct Flags { on: bool, replace: Option<u32> }\nmacro fn pick(e: Expr<u32>, opts: Flags) -> Expr<u32> { if opts.on { e } else { match opts.replace { Some(n) => `$n`, None => `0u32`, } } }\nfn read() -> u32 { pick!(5u32, on = true) | pick!(1u32, replace = 4u32, on = false) }",
            &[][..],
        ),
        (
            "use std::macros::ConstArray; struct Flags { on: bool }\nmacro fn count(..xs: ConstArray<Expr<u32>>, opts: Flags) -> Expr<usize> { if opts.on { `$(xs.len())` } else { `0usize` } }\nfn n() -> usize { count!(on = false) | count!(2u32, 3u32, on = true) }",
            &[],
        ),
        (
            "struct Flags { on: bool }\nmacro fn m(opts: Flags) -> Expr<bool> { `$(opts.on)` } fn f() -> bool { m!() }",
            &[codes::MACRO_STAGE],
        ),
        (
            "struct Flags { on: bool }\nmacro fn m(opts: Flags) -> Expr<bool> { `$(opts.on)` } fn f() -> bool { m!(on = true, on = false) }",
            &[codes::MACRO_STAGE],
        ),
        (
            "struct Flags { on: bool }\nmacro fn m(opts: Flags) -> Expr<bool> { `$(opts.on)` } fn f() -> bool { m!(on = true, ghost = true) }",
            &[codes::MACRO_STAGE],
        ),
        (
            "struct Flags { on: bool }\nmacro fn m(opts: Flags) -> Expr<bool> { `$(opts.on)` } fn f(on: bool) -> bool { m!(on = on) }",
            &[codes::MACRO_STAGE],
        ),
        (
            "struct Flags { on: bool }\nmacro fn m(opts: Flags) -> Expr<bool> { `$(opts.on)` } fn f() -> bool { m!(on = 1u32) }",
            &[codes::MISMATCH],
        ),
        (
            "struct Flags { on: bool }\nmacro fn m(x: Expr<bool>, opts: Flags) -> Expr<bool> { x } fn f() -> bool { m!(on = true, false) }",
            &[codes::MACRO_STAGE],
        ),
    ];
    for (source, expected) in cases {
        let text = format!(
            "use std::macros::Expr;\n{}",
            source.replace("struct Flags", &format!("{OPTIONS_EVIDENCE} struct Flags"))
        );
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
}

#[test]
fn macro_options_explain_code_fields_at_the_parameter_and_keep_unrelated_errors() {
    let program = r#"use std::macros::{Struct, Impl, Expr};
struct Config { filter: Expr<bool>, value: Expr<u32> }
macro fn checked<S>(s: Struct<S>, cfg: Config) -> Impl<S> { `impl S {}` }
"#;
    let other = "struct Other { value: Expr<u32> }";
    let repaired = program.replace(
        "struct Config { filter: Expr<bool>, value: Expr<u32> }",
        &format!("{OPTIONS_EVIDENCE} struct Config {{ filter: bool, value: u32 }}"),
    );
    for (source, count, fields) in [
        (program.to_owned(), 1, 2),
        (format!("{program}{other}"), 2, 2),
        (program.lines().take(2).collect::<Vec<_>>().join("\n"), 2, 0),
        (repaired, 0, 0),
    ] {
        let (r, checked) = after_prefix(PackageSource::from_example(&source));
        assert_eq!(r.errors(), 0, "{}", r.render());
        assert_eq!(checked.errors(), count, "{}", checked.render(&r));
        if fields != 0 {
            let error = checked
                .files
                .iter()
                .flat_map(|f| &f.diags)
                .find(|d| d.message == "Config is not Literal")
                .unwrap();
            assert_eq!(
                error.primary.span.start as usize,
                source.find("cfg:").unwrap()
            );
            assert_eq!(error.secondary.len(), fields);
            for (label, text) in error.secondary.iter().zip(["Expr<bool>", "Expr<u32>"]) {
                assert_eq!(label.span.start as usize, source.find(text).unwrap());
                assert!(label.text.contains("describes code"));
            }
        }
    }
}

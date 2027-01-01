//! Exercise the handoff between the two checked programs in a computed
//! expression macro. Check the handoff in isolation and from source.

use proverb_core::chapter13 as c;
use proverb_elab::from_typed::{Env, FactSearch, elaborate_program_with_origins};
use proverb_erase::chapter13::{Checked13, Specialization, erase_with};
use proverb_eval::{
    Budget, Val,
    expressions::{Expressions, Quote},
};
use proverb_resolve::{PackageSource, resolve};
use proverb_target::Target;
use proverb_typed::{
    DeclKind, TypedDecl,
    place::{Application, compose_expression, place_macros},
};

fn named(decls: &[TypedDecl], path: &str) -> TypedDecl {
    decls
        .iter()
        .find(|d| d.path_of(d.path) == path)
        .unwrap()
        .clone()
}

/// Both halves use the normal proof checker and exact-type erasure.
/// Neither needs a library function body.
#[track_caller]
fn compile(decls: &[TypedDecl], constructor: Option<&str>) -> proverb_erase::Program {
    try_compile(decls, constructor).unwrap()
}

#[track_caller]
fn try_compile(
    decls: &[TypedDecl],
    constructor: Option<&str>,
) -> Result<proverb_erase::Program, Box<c::error::CoreError>> {
    let st = &mut c::new_store();
    let text = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../litmus-chapter13/prelude.json"),
    )
    .unwrap();
    let prelude = c::terms::with_store(st, || serde_json::from_str(&text)).unwrap();
    let env = Env::on(Target::LITTLE_64).with(st, decls);
    let (mut p, _) = elaborate_program_with_origins(st, &env, decls).unwrap();
    if let Some(name) = constructor {
        // The source fixture gives the synthetic function a placeholder
        // body. Only its signature exists in the checked helper program.
        assert!(p.bodies.names().any(|n| n == name));
        p.bodies.retain(|row| row.name() != name);
    }
    let mut program = p.after(&prelude);
    let checked = Checked13::filling(st, &mut program, &FactSearch)?;
    Ok(erase_with(
        &checked,
        Target::LITTLE_64,
        Specialization::AlwaysSpecialize,
        1,
    )
    .unwrap())
}

fn index(p: &proverb_erase::Program, name: &str) -> usize {
    p.functions.iter().position(|f| f.name == name).unwrap()
}

#[test]
fn one_helper_run_four_caller_effects() {
    let source = r#"
#[derive(Copy)] struct Code {}
fn quote(a: Code, b: Code) -> Code { a }
fn twice(e: Code) -> Code { quote(e, e) }
fn quad(e: Code) -> Code { let t = twice(e); quote(t, t) }

fn both(x: bool, y: bool) -> bool { x && y }
fn apply(x: bool) -> bool { x }
fn main() -> u32 {
    let mut a = false;
    let mut b = false;
    let mut c = false;
    let mut d = false;
    let mut extra = false;
    let result = apply({ extra = d; d = c; c = b; b = a; a = true; true });
    if result && d && !extra { 14u32 } else { 99u32 }
}
"#;
    let resolved = resolve(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_beside_checked_std(&resolved, 1, true, Target::LITTLE_64);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let mut helper = proverb_types::typed_out::emit_all(&resolved, &checked)
        .into_iter()
        .map(|(_, d)| d.unwrap())
        .collect::<Vec<_>>();
    let both = named(&helper, "example::both");
    let mut signature = named(&helper, "example::apply");
    let caller = named(&helper, "example::main");
    helper.retain(|d| {
        !matches!(
            d.path_of(d.path),
            "example::both" | "example::apply" | "example::main"
        )
    });
    let p = compile(&helper, Some("example::quote"));
    let quote = Quote {
        function: index(&p, "example::quote"),
        template: 0,
        holes: 2,
    };
    let quad = index(&p, "example::quad");
    let module = Expressions::new(p, &[quote]).unwrap();
    let prepared = module.entry(quad).unwrap();
    let (result, used) = prepared.expand(Budget::default());
    let result = result.unwrap();
    assert_eq!(used.steps, 23);
    assert_eq!(result.inputs, 1);
    assert_eq!(result.applications.len(), 2);
    let applications = result
        .applications
        .iter()
        .map(|a| {
            let proverb_eval::expressions::Application::Quote { template, splices } = a else {
                panic!("expected a quote");
            };
            assert_eq!(*template, 0);
            Application::Quote {
                template: &both,
                splices,
            }
        })
        .collect::<Vec<_>>();
    let DeclKind::Fn(f) = &mut signature.kind else {
        panic!("expected function")
    };
    f.body = None;
    // With just the inner quote the argument runs twice and the guest
    // must fail its own count. No compile-time helper survives into it.
    for (root, expected) in [(result.result, 14), (result.inputs, 99)] {
        let template = compose_expression(signature.clone(), &applications, root, 100).unwrap();
        let mut main = caller.clone();
        let placed = place_macros(&mut main, 1000, &|name| {
            (name == "example::apply").then_some(&template)
        })
        .unwrap();
        assert_eq!(placed, 1);
        let runtime = compile(&[main], None);
        let (value, _) = proverb_eval::run(
            &runtime,
            index(&runtime, "example::main"),
            Budget::default(),
        );
        assert_eq!(value, Ok(Val::Int(expected)));
    }
}

const QUAD_SOURCE: &str = r#"
use std::macros::Expr;
fn twice(e: Expr<bool>) -> Expr<bool> { `$e && $e` }
macro fn quad(e: Expr<bool>) -> Expr<bool> { let t = twice(e); `$t && $t` }
fn main() -> u32 {
    let mut a = false;
    let mut b = false;
    let mut c = false;
    let mut d = false;
    let mut extra = false;
    let result = quad!({ extra = d; d = c; c = b; b = a; a = true; true });
    if result && d && !extra { 14u32 } else { 99u32 }
}
"#;

#[test]
fn helper_stage_violations_are_rejected_before_export() {
    use proverb_resolve::{StdPrefix, parse_all, resolve_beside};
    use proverb_types::{TypesPrefix, check_for_export_using};
    let target = Target::LITTLE_64;
    let std = StdPrefix::new(target, 1);
    let prefix = TypesPrefix::new(&std, 1);
    for src in [
        QUAD_SOURCE.replace("`$t && $t`", "`t && $t`"),
        QUAD_SOURCE.replace("let result =", "let helper = twice; let result ="),
        QUAD_SOURCE.replace("let t = twice(e);", "let t = quad(e);"),
        QUAD_SOURCE.replace("`$t && $t`", "`twice($t)`"),
    ] {
        assert_ne!(
            src, QUAD_SOURCE,
            "the mutation must change the test program"
        );
        let sources = PackageSource::from_example(&src);
        let parsed = parse_all(&sources, 1);
        let resolved = resolve_beside(&std, sources, parsed, 1);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let (checked, _) = check_for_export_using(
            &prefix,
            &resolved,
            1,
            target,
            None,
            Some(proverb_elab::macro_code::prepare),
        );
        let diagnostic = checked.render(&resolved);
        assert!(
            checked.errors() > 0 && diagnostic.contains("P0271"),
            "{src}\n{diagnostic}"
        );
    }
}

#[test]
fn source_helpers_compute_templates_before_runtime_export() {
    use proverb_resolve::{StdPrefix, parse_all, resolve_beside};
    use proverb_types::typed_out::macro_code::{Expand, Program, Rejection};
    use proverb_types::{TypesPrefix, check_for_export_using, typed_out::into_trees};
    use std::sync::atomic::{AtomicUsize, Ordering};
    static CHECKS: AtomicUsize = AtomicUsize::new(0);
    static RUNS: AtomicUsize = AtomicUsize::new(0);
    fn prepare(
        resolved: &proverb_resolve::Resolved,
        target: Target,
        program: &mut Program,
    ) -> Result<Expand, Rejection> {
        CHECKS.fetch_add(1, Ordering::Relaxed);
        let expand = proverb_elab::macro_code::prepare(resolved, target, program)?;
        Ok(std::sync::Arc::new(move |signature, constants| {
            RUNS.fetch_add(1, Ordering::Relaxed);
            expand(signature, constants)
        }))
    }
    let target = Target::LITTLE_64;
    let std = StdPrefix::new(target, 1);
    let prefix = TypesPrefix::new(&std, 1);
    let source = QUAD_SOURCE;
    // Mirror --verify-incremental. Keep every checked body and export it
    // serially without using the worker path or its prepared program.
    let reference = |text: &str| {
        let sources = PackageSource::from_example(text);
        let parsed = parse_all(&sources, 1);
        let resolved = resolve_beside(&std, sources, parsed, 1);
        let fresh = proverb_types::check_with_prefix_using(
            &prefix,
            &resolved,
            1,
            true,
            target,
            Some(proverb_elab::macro_code::prepare),
        );
        assert_eq!(fresh.errors(), 0, "{}", fresh.render(&resolved));
        let serial = proverb_types::typed_out::emit_all_using(
            &resolved,
            &fresh,
            Some(proverb_elab::macro_code::prepare),
        )
        .into_iter()
        .map(|(_, t)| t.unwrap())
        .collect::<Vec<_>>();
        // The testkit also consumes retained bodies through the shared
        // path used by live revisions. It has no worker exports to take.
        let shared = proverb_types::typed_out::into_shared_using(
            &resolved,
            fresh,
            Some(proverb_elab::macro_code::prepare),
        )
        .into_iter()
        .map(|(_, t)| std::sync::Arc::unwrap_or_clone(t.unwrap()))
        .collect::<Vec<_>>();
        assert_eq!(serial, shared);
        serial
    };
    let last = std::cell::Cell::new(proverb_types::MacroWork::default());
    let export = |source: &str, threads| {
        let sources = PackageSource::from_example(source);
        let parsed = parse_all(&sources, threads);
        let resolved = resolve_beside(&std, sources, parsed, threads);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let (checked, reuse) =
            check_for_export_using(&prefix, &resolved, threads, target, None, Some(prepare));
        last.set(reuse.macros);
        if checked.errors() != 0 {
            return Err(checked.render(&resolved));
        }
        into_trees(&resolved, checked)
            .into_iter()
            .map(|(file, d)| {
                d.map_err(|e| {
                    let at = resolved
                        .world
                        .file(proverb_resolve::FileId(file))
                        .parsed
                        .tree
                        .node(e.node);
                    format!("{:?} at {:?}: {}", e.problem, at.kind(), e.what)
                })
            })
            .collect::<Result<Vec<_>, _>>()
    };
    for (src, expected) in [
        (source.to_string(), 14),
        (
            source.replace(
                "let t = twice(e); `$t && $t`",
                "`$(twice(e)) && $(twice(e))`",
            ),
            14,
        ),
        (source.replace("`$t && $t`", "t"), 99),
    ] {
        let decls = export(&src, 1).unwrap();
        assert_eq!(decls, export(&src, 4).unwrap());
        assert_eq!(decls, reference(&src));
        assert_eq!(decls.len(), 1);
        let runtime = compile(&decls, None);
        let (value, _) = proverb_eval::run(
            &runtime,
            index(&runtime, "example::main"),
            Budget::default(),
        );
        assert_eq!(value, Ok(Val::Int(expected)));
    }
    for (src, expected) in [
        (
            "macro fn id(e: Expr<u32>) -> Expr<u32> { `$e` } fn f() -> fn(u32) -> u32 { id }",
            "P0274",
        ),
        (
            "macro fn id(e: Expr<u32>) -> Expr<u32> { `$e` } fn f() { let x = id; }",
            "P0274",
        ),
        (
            "trait Mark {} macro fn mark(e: Expr<u32>) -> Expr<u32> { `{ impl Mark for u32 {} $e }` }",
            "P0271",
        ),
        (
            "fn wrap(e: Expr<u32>) -> Expr<u32> { `$e` } macro fn twice(e: Expr<u32>) -> Expr<u32> { wrap(`$e`) }",
            "P0271",
        ),
    ] {
        let msg = export(&format!("use std::macros::Expr; {src}"), 1).unwrap_err();
        assert!(msg.contains(expected), "{msg}");
    }
    // The builder runs before placement. Report its failed proof at the
    // arithmetic in the helper, even when another entry came first.
    let unsafe_builder = "use std::macros::Expr;
        macro fn other(n: u32) -> Expr<u32> { `$n` }
        fn increment(n: u32) -> Expr<u32> { `$(n + 1u32)` }
        macro fn add(n: u32) -> Expr<u32> { increment(n) }
        fn f() -> u32 { add!(2u32) }";
    let error = export(unsafe_builder, 4).unwrap_err();
    assert!(
        error.contains("P0312") && error.contains("n + 1u32"),
        "{error}"
    );
    assert!(!error.contains("P0272"), "{error}");
    let safe = unsafe_builder.replace("n + 1u32", "n ^ 1u32");
    assert_eq!(export(&safe, 1).unwrap(), reference(&safe));

    // The argument is a proposition in the caller's scope. The proof
    // must still be discharged at that use, once the proposition and all
    // its free locals have been substituted in the body and term table.
    for valid in [true, false] {
        let goal = if valid { "n > 2u32" } else { "n > 3u32" };
        let src = format!(
            "use std::macros::Expr;
            macro fn known(p: Expr<Prop>) -> Expr<()> {{ `{{ prove!($p); }}` }}
            fn f(n: u32) needs(@(n > 2u32)) {{ known!({goal}); }}"
        );
        let trees = export(&src, 1).unwrap();
        assert_eq!(trees, reference(&src));
        assert_eq!(trees.len(), 1);
        let mut store = c::new_store();
        let env = Env::on(target).with(&mut store, &trees);
        let (program, _) = elaborate_program_with_origins(&mut store, &env, &trees).unwrap();
        let mut program = program.after(c::prelude());
        let result = Checked13::filling(&mut store, &mut program, &FactSearch);
        if valid {
            result.unwrap();
        } else {
            let err = result
                .err()
                .expect("the caller does not know the stronger claim");
            assert_eq!(err.decl, "example::f", "{err}");
        }
    }
    let named_local = "use std::macros::Expr;
        fn wrap(e: Expr<bool>) -> Expr<bool> { `!$e` }
        macro fn twice(e: Expr<bool>) -> Expr<bool> {
            let t: Expr<bool> = `!$e`;
            wrap(t)
        }
        fn f() -> bool { twice!(true) }";
    assert_eq!(export(named_local, 1).unwrap(), reference(named_local));
    for invalid in [
        named_local.replace("let t: Expr<bool>", "let t"),
        named_local.replace("let t: Expr<bool>", "let t: Expr<u32>"),
        named_local.replace("`!$e`;", "`{ let x: Expr<bool> = $e; true }`;"),
    ] {
        assert!(export(&invalid, 1).is_err());
    }
    // Each trip through the guest loop builds a new expression from
    // the previous one. An early return bypasses the loop. Count the
    // effects in the placed program as well as the two builder runs.
    let loop_source = include_str!("../../crates/testkit/tests/source-runs/macro-loop.prvb");
    let repeated = export(loop_source, 4).unwrap();
    assert_eq!(last.get().evaluations, 2);
    assert_eq!(last.get().placements, 2);
    assert_eq!(repeated, reference(loop_source));
    let ir = compile(&repeated, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(43))
    );

    let pairs = include_str!("../../crates/testkit/tests/source-runs/macro-tuple.prvb");
    for (src, expected) in [
        (pairs.to_owned(), 43),
        (pairs.replace("(value, true)", "(value, false)"), 1),
    ] {
        let packed = export(&src, 4).unwrap();
        assert_eq!(last.get().private_bodies, 3);
        assert_eq!(last.get().evaluations, 1);
        assert_eq!(last.get().placements, 1);
        assert_eq!(packed, reference(&src));
        let ir = compile(&packed, None);
        assert_eq!(
            proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
            Ok(Val::Int(expected))
        );
    }

    // The number of callers cannot multiply preparation, proof checking
    // or execution of the helper. A single fixed template skips it all.
    let checked = CHECKS.load(Ordering::Relaxed);
    let before = RUNS.load(Ordering::Relaxed);
    let fixed = "use std::macros::Expr; macro fn id(e: Expr<bool>) -> Expr<bool> { `$e` } fn f() -> bool { id!(true) }";
    assert_eq!(export(fixed, 1).unwrap().len(), 1);
    assert_eq!(RUNS.load(Ordering::Relaxed), before);
    assert_eq!(CHECKS.load(Ordering::Relaxed), checked);
    let mut many = source.to_owned();
    for i in 0..64 {
        many.push_str(&format!("fn f{i}(a: bool) -> bool {{ quad!(a) }}\n"));
    }
    let outputs = export(&many, 4).unwrap();
    assert_eq!(outputs.len(), 65);
    assert_eq!(
        last.get(),
        proverb_types::MacroWork {
            private_bodies: 2,
            local_executable_hits: 0,
            evaluations: 1,
            placements: 65,
            placed_functions: 0
        }
    );
    assert_eq!(RUNS.load(Ordering::Relaxed), before + 1);
    assert_eq!(CHECKS.load(Ordering::Relaxed), checked + 1);

    // Every helper is checked. No entry is interpreted until that
    // particular entry is used, even when a sibling has callers.
    let recursive = r#"
fn again(e: Expr<bool>) -> Expr<bool> { again(e) }
macro fn recurse(e: Expr<bool>) -> Expr<bool> { again(e) }
"#;
    many.push_str(recursive);
    assert_eq!(export(&many, 4).unwrap().len(), 65);
    assert_eq!(RUNS.load(Ordering::Relaxed), before + 2);
    many.push_str("fn rejected() -> bool { recurse!(true) }");
    many.push_str("fn rejected_too() -> bool { recurse!(false) }");
    let err = export(&many, 4).unwrap_err();
    assert!(err.contains("Some(MacroExpansion) at BangExpr"), "{err}");
    assert!(
        err.contains("example::recurse") && err.contains("call depth"),
        "{err}"
    );
    assert_eq!(RUNS.load(Ordering::Relaxed), before + 4);

    // Despite identical projected parameter types, the middle argument
    // is a value and the others are code. Both expansions select the
    // original input number, including after the constant position.
    let choose = r#"
use std::macros::Expr;
macro fn choose(a: Expr<bool>, high: bool, b: Expr<bool>) -> Expr<bool> {
    if high { `$a` } else { `$b` }
}
fn main() -> u32 {
    let mut flag = true;
    let x = choose!(flag, true, { flag = false; false });
    let y = choose!({ flag = false; false }, false, flag);
    let z = choose!(false, true, true);
    if x && y && !z && flag { 14u32 } else { 99u32 }
}
"#;
    let mut mixed = choose.to_owned();
    for i in 0..64 {
        let pick = i % 2 == 0;
        mixed.push_str(&format!(
            "fn f{i}(x: bool) -> bool {{ choose!(x, {pick}, !x) }}\n"
        ));
    }
    let at = RUNS.load(Ordering::Relaxed);
    let decls = export(&mixed, 4).unwrap();
    assert_eq!(
        last.get(),
        proverb_types::MacroWork {
            private_bodies: 1,
            local_executable_hits: 0,
            evaluations: 2,
            placements: 67,
            placed_functions: 0
        }
    );
    assert_eq!(RUNS.load(Ordering::Relaxed), at + 2);
    assert_eq!(decls.len(), 65);
    assert_eq!(decls, export(&mixed, 1).unwrap());
    assert_eq!(decls, reference(&mixed));
    let program = compile(&decls, None);
    let (value, _) = proverb_eval::run(
        &program,
        index(&program, "example::main"),
        Budget::default(),
    );
    assert_eq!(value, Ok(Val::Int(14)));
    // A fill chooses the template, leaving only the chosen argument's
    // effects in the caller. It uses the same value key as ordinary if.
    let fill = mixed.replace(
        "if high { `$a` } else { `$b` }",
        "`$if high { $a } else $if !high { $b } else { false }`",
    );
    let filled = export(&fill, 4).unwrap();
    assert_eq!(
        last.get(),
        proverb_types::MacroWork {
            private_bodies: 1,
            local_executable_hits: 0,
            evaluations: 2,
            placements: 67,
            placed_functions: 0
        }
    );
    assert_eq!(filled, reference(&fill));
    let runtime = compile(&filled, None);
    assert_eq!(
        proverb_eval::run(
            &runtime,
            index(&runtime, "example::main"),
            Budget::default()
        )
        .0,
        Ok(Val::Int(14))
    );
    let matched = mixed.replace(
        "if high { `$a` } else { `$b` }",
        "`$match high { true => $a, false => $b }`",
    );
    let arms = export(&matched, 4).unwrap();
    assert_eq!(last.get().evaluations, 2);
    assert_eq!(last.get().placements, 67);
    assert_eq!(arms, reference(&matched));
    let ir = compile(&arms, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(14))
    );
    let nested = include_str!("../../crates/testkit/tests/source-runs/macro-nested-fill.prvb");
    let decls = export(nested, 4).unwrap();
    assert_eq!(last.get().evaluations, 2);
    assert_eq!(last.get().placements, 3);
    assert_eq!(decls, reference(nested));
    let ir = compile(&decls, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(43))
    );
    // One selected branch reads a binding through an intervening
    // branch. Two calls share the selection and bind independent locals.
    let scoped = include_str!("../../crates/testkit/tests/source-runs/macro-scoped.prvb");
    let decls = export(scoped, 4).unwrap();
    assert_eq!(last.get().evaluations, 2);
    assert_eq!(last.get().placements, 3);
    assert_eq!(decls, reference(scoped));
    let ir = compile(&decls, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(43))
    );
    let incomplete = matched.replace(", false => $b", "");
    let diag = export(&incomplete, 1).unwrap_err();
    assert!(!diag.contains("P0010") && !diag.contains("P090"), "{diag}");
    let bad = "use std::macros::Expr;
        macro fn start(high: bool) -> Expr<u64> { `$if high { 100u64 } else { true }` }
        fn f() -> u64 { start!(true) }";
    let diag = export(bad, 1).unwrap_err();
    assert!(diag.contains("P0200"), "{diag}");
    // Fold the written constant before indexing results. The three
    // spellings share the two values, while code arguments remain opaque.
    let mut flags = choose
        .replace("flag, true,", "flag, !false,")
        .replace("false, flag);", "(ON && false), flag);");
    flags.insert_str(0, "const YES: bool = true; const ON: bool = YES; ");
    let folded = export(&flags, 4).unwrap();
    assert_eq!(last.get().evaluations, 2);
    assert_eq!(folded, reference(&flags));
    let ir = compile(&folded, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(14))
    );
    let skipped = choose.replace("flag, true,", "flag, true || flag,");
    assert!(export(&skipped, 1).unwrap_err().contains("P0271"));
    // A value splice becomes a literal. Only the expression argument
    // has caller-side effects, subject to ordinary runtime short circuiting.
    let guards = "use std::macros::Expr;
        macro fn guarded(on: bool, e: Expr<bool>) -> Expr<bool> { `$on && $e` }
        macro fn test(e: Expr<bool>) -> Expr<bool> { `$(true) && $e` }
        fn main() -> u32 {
            let mut flag = false;
            let x = guarded!(false, { flag = true; true });
            let y = guarded!(!false, !flag);
            if !x && test!(y) && !flag { 14u32 } else { 99u32 }
        }";
    let helpers = guards
        .replace(
            "macro fn test",
            "fn observe(e: Expr<bool>) {}
        fn enabled(e: Expr<bool>, off: bool) -> bool { let _q: Expr<bool> = `$e`; !off }
        macro fn test",
        )
        .replace(
            "{ `$(true) && $e` }",
            "{ observe(e); `$(enabled(e, false)) && $e` }",
        );
    let output = export(&helpers, 4).unwrap();
    assert_eq!(output, reference(&helpers));
    let ir = compile(&output, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(14))
    );
    let guarded = export(guards, 4).unwrap();
    assert_eq!(guarded, reference(guards));
    let ir = compile(&guarded, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(14))
    );
    // A named scalar in a fixed splice becomes a literal directly.
    // In a computed splice its initializer feeds the private program.
    let constants = "use std::macros::Expr;
        const BASE: u32 = 42u32;
        const MASK: u32 = BASE;
        macro fn fixed() -> Expr<u32> { `$MASK` }
        fn main() -> u32 { fixed!() }";
    let folded = export(constants, 4).unwrap();
    assert_eq!(last.get().evaluations, 0);
    assert_eq!(last.get().private_bodies, 0);
    assert_eq!(last.get().placements, 1);
    assert_eq!(folded, reference(constants));
    let ir = compile(&folded, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(42))
    );
    let spliced = constants.replace("$MASK", "$(MASK ^ 1u32)");
    let expanded = export(&spliced, 1).unwrap();
    assert_eq!(last.get().evaluations, 1);
    assert_eq!(last.get().private_bodies, 1);
    assert_eq!(expanded, reference(&spliced));
    let ir = compile(&expanded, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(43))
    );

    // A collected sequence is a range of handles. Only its length and
    // the scalar index can affect the plan. Calls c and d share a plan
    // but neither places the discarded expressions.
    let pick = r#"
use std::macros::ConstArray;
use std::macros::Expr;

macro fn pick<T>(fallback: Expr<T>, index: usize, ..xs: ConstArray<Expr<T>>) -> Expr<T> {
    if xs.is_empty() {
        fallback
    } else {
        match xs.get(index) {
            Some(e) => e,
            None => fallback,
        }
    }
}

fn main() -> u32 {
    let mut used = false;
    let a = pick!(1u32, 1usize);
    let b = pick!(2u32, 1usize, { used = true; 4u32 });
    let c = pick!(0u32, 1usize, { used = true; 4u32 }, 8u32);
    let d = pick!({ used = true; 4u32 }, 1usize, 16u32, 32u32);
    let ok = pick!(false, 0usize, true, false);
    if ok && !used { a | b | c | d } else { 0u32 }
}
"#;
    let values = export(pick, 4).unwrap();
    assert_eq!(last.get().evaluations, 4);
    assert_eq!(last.get().placements, 5);
    assert_eq!(values, reference(pick));
    let ir = compile(&values, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(43))
    );
    let reverse = r#"use std::macros::{ConstArray, Expr};
macro fn last<T>(fallback: Expr<T>, ..xs: ConstArray<Expr<T>>) -> Expr<T> {
    let ys = xs.rev();
    match ys.get(0usize) {
        Some(e) => e,
        None => fallback,
    }
}

fn main() -> u32 {
    let mut used = false;
    let a = last!(1u32);
    let b = last!(0u32, 2u32);
    let c = last!(0u32, { used = true; 4u32 }, 8u32);
    let d = last!({ used = true; 4u32 }, 16u32, 32u32);
    if !used { a | b | c | d } else { 0u32 }
}"#;
    let values = export(reverse, 4).unwrap();
    assert_eq!(last.get().evaluations, 3);
    assert_eq!(last.get().placements, 4);
    assert_eq!(values, reference(reverse));
    let ir = compile(&values, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(43))
    );
    // b and c have the same arity but different ordered constants.
    // c and d spell the same values differently, sharing one run.
    // The three uses of get have distinct checked Option payloads.
    let scalars = include_str!("../../crates/testkit/tests/source-runs/macro-scalar-pack.prvb");
    let values = export(scalars, 4).unwrap();
    assert_eq!(last.get().evaluations, 6);
    assert_eq!(last.get().placements, 7);
    assert_eq!(values, reference(scalars));
    let ir = compile(&values, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(43))
    );
    // Key the record by declaration order. a and b have different
    // opaque arguments, c and d have reordered fields. Omitted and
    // explicit zero options must still produce two distinct plans.
    let options = include_str!("../../crates/testkit/tests/source-runs/macro-options.prvb");
    // Count the two library derives separately from the four option
    // plans. Each generated method is placed at lookup and at export.
    let (flags, _) = options.split_once("macro fn select").unwrap();
    export(flags, 4).unwrap();
    let derives = last.get();
    assert_eq!(derives.evaluations, 2);
    assert_eq!(derives.placements, 4);
    let values = export(options, 4).unwrap();
    assert_eq!(last.get().evaluations, derives.evaluations + 4);
    assert_eq!(last.get().placements, derives.placements + 6);
    assert_eq!(values, reference(options));
    // The tiny prelude has no Structural or PartialEq dictionaries.
    // Compile main in isolation to also check that the placed code
    // has no runtime dependency on the options or their derives.
    let main = values
        .iter()
        .find(|d| d.path_of(d.path) == "example::main")
        .unwrap();
    let ir = compile(std::slice::from_ref(main), None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(43))
    );
    // Name computation and the unselected effect stay in the private
    // program. The two callers share the run but keep their own values.
    let names = include_str!("../../crates/testkit/tests/source-runs/macro-name.prvb");
    let values = export(names, 4).unwrap();
    assert_eq!(last.get().evaluations, 1);
    assert_eq!(last.get().placements, 2);
    assert_eq!(values, reference(names));
    let ir = compile(&values, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(43))
    );
    let maybe = include_str!("../../crates/testkit/tests/source-runs/macro-outcome.prvb");
    let values = export(maybe, 4).unwrap();
    assert_eq!(last.get().evaluations, 1);
    assert_eq!(last.get().placements, 2);
    assert_eq!(values, reference(maybe));
    let ir = compile(&values, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(43))
    );
    // Three spellings through a helper, with the outside comment
    // discarded. An unrelated computed entry still shares one run.
    let spelling = include_str!("../../crates/testkit/tests/source-runs/macro-source.prvb");
    let values = export(spelling, 4).unwrap();
    assert_eq!(last.get().evaluations, 4);
    assert_eq!(last.get().placements, 6);
    assert_eq!(values, reference(spelling));
    let ir = compile(&values, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(43))
    );
    // A join in a loop must not turn its length into expression
    // nesting. Add more than 64 statement quotes before the effects.
    let joined = include_str!("../../crates/testkit/tests/source-runs/macro-joined.prvb");
    let many = joined.replace(
        "run_all!({",
        &format!("run_all!({}{{", "0u32, ".repeat(100)),
    );
    let decls = export(&many, 4).unwrap();
    assert_eq!(last.get().evaluations, 2);
    assert_eq!(last.get().placements, 2);
    assert_eq!(decls, reference(&many));
    let ir = compile(&decls, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(43))
    );

    // A computed field view builds one private producer and runs it
    // once per subject. Fixed templates need neither.
    for (type_uses, subjects) in [
        (
            include_str!("../../crates/testkit/tests/source-runs/macro-declaring.prvb"),
            0,
        ),
        (
            include_str!("../../crates/testkit/tests/source-runs/macro-field-count.prvb"),
            2,
        ),
        (
            include_str!("../../crates/testkit/tests/source-runs/macro-getters.prvb"),
            1,
        ),
        (
            include_str!("../../crates/testkit/tests/source-runs/macro-initializers.prvb"),
            3,
        ),
        (
            include_str!("../../crates/testkit/tests/source-runs/macro-initializer-handles.prvb"),
            3,
        ),
        (
            include_str!("../../crates/testkit/tests/source-runs/macro-module.prvb"),
            0,
        ),
        (
            include_str!("../../crates/testkit/tests/source-runs/macro-items.prvb"),
            0,
        ),
        (
            include_str!("../../crates/testkit/tests/source-runs/macro-functions.prvb"),
            0,
        ),
        (
            include_str!("../../crates/testkit/tests/source-runs/macro-fields.prvb"),
            0,
        ),
        (
            include_str!("../../crates/testkit/tests/source-runs/macro-fragments.prvb"),
            0,
        ),
        (
            include_str!("../../crates/testkit/tests/source-runs/macro-members.prvb"),
            0,
        ),
        (
            include_str!("../../crates/testkit/tests/source-runs/macro-opaque.prvb"),
            0,
        ),
        (
            include_str!("../../crates/testkit/tests/source-runs/macro-builder-fields.prvb"),
            0,
        ),
        (
            include_str!("../../crates/testkit/tests/source-runs/macro-append.prvb"),
            0,
        ),
        (
            include_str!("../../crates/testkit/tests/source-runs/macro-companion.prvb"),
            0,
        ),
        (
            include_str!("../../crates/testkit/tests/source-runs/macro-pair-methods.prvb"),
            0,
        ),
        (
            include_str!("../../crates/testkit/tests/source-runs/macro-method-inputs.prvb"),
            0,
        ),
        (
            include_str!("../../crates/testkit/tests/source-runs/macro-builder.prvb"),
            0,
        ),
        (
            include_str!("../../crates/testkit/tests/source-runs/macro-trait.prvb"),
            0,
        ),
        (
            include_str!("../../crates/testkit/tests/source-runs/macro-function-input.prvb"),
            0,
        ),
        (
            include_str!("../../crates/testkit/tests/source-runs/macro-function-modes.prvb"),
            0,
        ),
        (
            include_str!("../../crates/testkit/tests/source-runs/macro-function-generic.prvb"),
            0,
        ),
        (
            include_str!("../../crates/testkit/tests/source-runs/macro-function-bound.prvb"),
            0,
        ),
        (
            include_str!("../../crates/testkit/tests/source-runs/macro-function-contract.prvb"),
            0,
        ),
        (
            include_str!("../../crates/testkit/tests/source-runs/macro-type.prvb"),
            0,
        ),
        (
            include_str!("../../crates/testkit/tests/source-runs/macro-pattern.prvb"),
            0,
        ),
    ] {
        let decls = export(type_uses, 4).unwrap();
        if type_uses == include_str!("../../crates/testkit/tests/source-runs/macro-functions.prvb")
        {
            assert_eq!(last.get().placed_functions, 2);
        }
        assert_eq!(last.get().evaluations, subjects, "{type_uses}");
        assert_eq!(
            last.get().private_bodies,
            usize::from(subjects != 0),
            "{type_uses}"
        );
        assert_eq!(decls, reference(type_uses));
        // Option now has a derived Drop implementation. Execute the
        // same source with the checked library that supplies its bounds
        // and destructor, after comparing the two exports above.
        let result = proverb_testkit::checked::with_program(type_uses, target, |checked, main| {
            let ir = erase_with(&checked, target, Specialization::AlwaysSpecialize, 1).unwrap();
            proverb_eval::run(&ir, index(&ir, &main), Budget::default()).0
        })
        .unwrap();
        assert_eq!(result, Ok(Val::Int(43)));
    }

    let contract =
        include_str!("../../crates/testkit/tests/source-runs/macro-function-contract.prvb");
    // Use exactly the same typed bodies for both policies. The handwritten
    // identity result and the caller's literal argument need reflexivity.
    // Neither has the required fact in scope. A forwarding call, by
    // contrast, gets its facts from its signature and the original call.
    let direct_call = contract.replace("protected(check(43u32))", "protected(43u32)");
    let decls = export(&direct_call, 4).unwrap();
    let saved = serde_json::to_vec(&decls).unwrap();
    let restored: Vec<TypedDecl> = serde_json::from_slice(&saved).unwrap();
    assert_eq!(restored, decls);
    for (name, generated) in [
        ("example::same", true),
        ("example::protected", true),
        ("example::guarded", false),
        ("example::identity", false),
        ("example::main", false),
    ] {
        let DeclKind::Fn(f) = named(&restored, name).kind else {
            panic!("expected a function")
        };
        assert_eq!(f.attrs.module_output, generated, "{name}");
    }
    compile(&restored, None);
    for who in ["example::identity", "example::main"] {
        let mut limited = restored.clone();
        let d = limited
            .iter_mut()
            .find(|d| d.path_of(d.path) == who)
            .unwrap();
        let DeclKind::Fn(f) = &mut d.kind else {
            panic!("expected a function")
        };
        f.attrs.module_output = true;
        let failure = try_compile(&limited, None)
            .err()
            .expect("a fact is required");
        assert_eq!(failure.decl, who, "{failure:?}");
        assert_eq!(failure.rule, c::error::Rule::ElabHole, "{failure:?}");
        assert!(
            matches!(failure.why.as_deref(), Some(c::error::Why::Note(note))
            if note.contains("matching fact")),
            "{failure:?}"
        );
    }

    // A written prove! in the declaration can use its exact premise.
    // Reflexivity is true for every x, but the premise does not state it.
    let fact = include_str!("../../crates/testkit/tests/source-runs/macro-function-fact.prvb");
    let decls = export(fact, 4).unwrap();
    assert_eq!(decls, reference(fact));
    compile(&decls, None);
    let different = fact.replace("prove!(x === 43u32)", "prove!(x === x)");
    let mut decls = export(&different, 4).unwrap();
    let failure = try_compile(&decls, None).err().expect("no identical fact");
    assert_eq!(failure.decl, "example::answer", "{failure:?}");
    assert_eq!(failure.rule, c::error::Rule::ElabHole, "{failure:?}");
    let answer = decls
        .iter_mut()
        .find(|d| d.path_of(d.path) == "example::answer")
        .unwrap();
    let DeclKind::Fn(f) = &mut answer.kind else {
        panic!("expected a function")
    };
    assert!(f.attrs.module_output);
    f.attrs.module_output = false;
    compile(&decls, None);

    let (identity, _) = contract.split_once("fn guarded").unwrap();
    // Even a use with u32 cannot assume that every forwarded result
    // has this type. The template fails before checking its proofs.
    let constant =
        identity.replace("$f($(f.arguments))", "0u32") + "forward!(\"wrong\", identity);\n";
    let message = export(&constant, 4).unwrap_err();
    assert!(message.contains("forwarded result"), "{message}");

    // These bodies type check. The helper's precondition is unmet
    // inside the generated body. A caller must also meet a forwarded
    // precondition and cannot assume a stronger result than was given.
    let missing = identity.replace("$f($(f.arguments))", "demand(); $f($(f.arguments))")
        + "fn demand() needs(@(0u32 === 1u32)) {}\nforward!(\"wrong\", identity);\n";
    for (source, who) in [
        (missing, "example::wrong"),
        (
            contract.replace("protected(check(43u32))", "protected(42u32)"),
            "example::main",
        ),
        (
            contract.replace("answer === n", "answer === 0u32"),
            "example::check",
        ),
    ] {
        let decls = export(&source, 4).unwrap();
        let failure = try_compile(&decls, None).err().expect("proof required");
        assert_eq!(failure.decl, who, "{failure:?}");
        assert_eq!(failure.rule, c::error::Rule::ElabHole, "{failure:?}");
    }

    let variables = include_str!("../../crates/testkit/tests/source-runs/macro-variables.prvb");
    let decls = export(variables, 4).unwrap();
    assert_eq!(last.get().evaluations, 1);
    assert_eq!(last.get().placements, 2);
    assert_eq!(decls, reference(variables));
    let ir = compile(&decls, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(43))
    );
    // Neither the caller's slot nor the other identically named
    // handle may provide the declaration for this read.
    for replacement in ["", "{ let $second = $y; }", "let $second = $b;"] {
        let missing = variables.replace("let $second = $y;", replacement);
        let diag = export(&missing, 1).unwrap_err();
        assert!(
            diag.contains("variable slot is outside the scope"),
            "{diag}"
        );
    }

    let fragments = include_str!("../../crates/testkit/tests/source-runs/macro-fragment-vars.prvb");
    for text in [
        fragments.to_string(),
        fragments
            .replace("begin + check", "`$begin $check`")
            .replace("let both =", "let both: Stmts ="),
    ] {
        let decls = export(&text, 4).unwrap();
        assert_eq!(decls, reference(&text));
        let ir = compile(&decls, None);
        assert_eq!(
            proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
            Ok(Val::Int(43))
        );
    }
    let backwards = fragments.replace("begin + check", "check + begin");
    let diag = export(&backwards, 1).unwrap_err();
    assert!(
        diag.contains("variable entry is outside the scope"),
        "{diag}"
    );

    let writes = include_str!("../../crates/testkit/tests/source-runs/macro-variable-writes.prvb");
    let decls = export(writes, 4).unwrap();
    assert_eq!(decls, reference(writes));
    let ir = compile(&decls, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(43))
    );
    let immutable = writes.replace("let mut $v", "let $v");
    let diag = export(&immutable, 1).unwrap_err();
    assert!(
        diag.contains("variable value is declared without `mut`"),
        "{diag}"
    );

    let operators = include_str!("../../crates/testkit/tests/source-runs/macro-statement-ops.prvb");
    let many = operators.replace("apply!({", &format!("apply!({}{{", "0u32, ".repeat(100)));
    let decls = export(&many, 4).unwrap();
    assert_eq!(last.get().evaluations, 2);
    assert_eq!(last.get().placements, 2);
    assert_eq!(decls, reference(&many));
    let ir = compile(&decls, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(43))
    );

    let sequence = include_str!("../../crates/testkit/tests/source-runs/macro-statements.prvb");
    let decls = export(sequence, 4).unwrap();
    assert_eq!(last.get().evaluations, 1);
    assert_eq!(last.get().placements, 2);
    assert_eq!(decls, reference(sequence));
    let ir = compile(&decls, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(43))
    );

    let optional =
        include_str!("../../crates/testkit/tests/source-runs/macro-match-statements.prvb");
    let decls = export(optional, 4).unwrap();
    assert_eq!(last.get().evaluations, 2);
    assert_eq!(last.get().placements, 3);
    assert_eq!(decls, reference(optional));
    let ir = compile(&decls, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(43))
    );

    let filtered = include_str!("../../crates/testkit/tests/source-runs/macro-filter.prvb");
    let decls = export(filtered, 4).unwrap();
    assert_eq!(last.get().evaluations, 4);
    assert_eq!(last.get().placements, 4);
    assert_eq!(decls, reference(filtered));
    let ir = compile(&decls, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(43))
    );

    // A statement repetition shares the loop for the two equal
    // lengths. It must give every repetition its own local.
    let repeated = include_str!("../../crates/testkit/tests/source-runs/macro-repetition.prvb");
    let decls = export(repeated, 4).unwrap();
    assert_eq!(last.get().evaluations, 3);
    assert_eq!(last.get().placements, 4);
    assert_eq!(decls, reference(repeated));
    let ir = compile(&decls, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(43))
    );
    // Forward and reversed loops reuse the ordinary loop machinery.
    // The two expression folds with two holes share a single selection.
    let iteration = include_str!("../../crates/testkit/tests/source-runs/macro-iterate.prvb");
    let decls = export(iteration, 4).unwrap();
    assert_eq!(last.get().evaluations, 4);
    assert_eq!(last.get().placements, 5);
    assert_eq!(decls, reference(iteration));
    let ir = compile(&decls, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(43))
    );
    // An observer distinguishes spellings. An entry that only asks
    // for the length shares one run across both heterogeneous lists.
    let mixed = include_str!("../../crates/testkit/tests/source-runs/macro-heterogeneous.prvb");
    let values = export(mixed, 4).unwrap();
    assert_eq!(last.get().evaluations, 4);
    assert_eq!(last.get().placements, 5);
    assert_eq!(values, reference(mixed));
    let ir = compile(&values, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(43))
    );
    let sizes = r#"use std::macros::{ConstArray, Expr};
        macro fn count(..xs: ConstArray<Expr<u32>>) -> Expr<usize> { `$(xs.len())` }
        fn main() -> usize {
            count!() | count!(1u32, 2u32, 3u32) | count!(4u32, 5u32, 6u32)
        }"#;
    let forwarded = sizes
        .replace(
            "macro fn count",
            "fn length<U>(xs: ConstArray<Expr<U>>) -> usize { xs.len() } macro fn count",
        )
        .replace("$(xs.len())", "$(length(xs))");
    let values = export(sizes, 4).unwrap();
    let through_helper = export(&forwarded, 4).unwrap();
    assert_eq!(through_helper, reference(&forwarded));
    let forwarded_ir = compile(&through_helper, None);
    assert_eq!(
        proverb_eval::run(
            &forwarded_ir,
            index(&forwarded_ir, "example::main"),
            Budget::default()
        )
        .0,
        Ok(Val::Int(3))
    );
    assert_eq!(last.get().evaluations, 2);
    assert_eq!(last.get().placements, 3);
    assert_eq!(values, reference(sizes));
    let ir = compile(&values, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(3))
    );

    // Equal nested tuples share a run. Equal leaves in a different order
    // select a different value, even with the same element types.
    let tuples = "use std::macros::Expr;
        const INPUT: (bool, (u32, u32)) = (false, (32u32, 11u32));
        macro fn selected(pair: (bool, (u32, u32))) -> Expr<u32> {
            let (flag, (x, y)) = pair;
            if flag { `$x` } else { `$y` }
        }
        fn main() -> u32 {
            let a = selected!(INPUT);
            let b = selected!((false, (32u32, 8u32 | 3u32)));
            let c = selected!((false, (11u32, 32u32)));
            a | b | c
        }";
    let tuple_values = export(tuples, 4).unwrap();
    assert_eq!(last.get().evaluations, 2);
    assert_eq!(last.get().placements, 3);
    assert_eq!(tuple_values, reference(tuples));
    let ir = compile(&tuple_values, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(43))
    );

    // The same numeric value from two spellings shares one run. The
    // runtime arguments are different and each placed use must retain its own.
    // This test links only the prelude. Use primitive bit operators so
    // the generated program needs no methods from the std image. The
    // high bits distinguish the two input expressions, the low bits
    // identify the computed constant.
    let numbers = "use std::macros::Expr;
        const BASE: u32 = 4u32;
        macro fn tag(e: Expr<u32>, n: u32) -> Expr<u32> { `$e | $n` }
        fn main() -> u32 {
            let left = tag!(16u32, BASE * 2u32);
            let right = tag!(32u32, 8u32);
            left | right
        }";
    let numeric = export(numbers, 4).unwrap();
    assert_eq!(last.get().evaluations, 1);
    assert_eq!(last.get().placements, 2);
    assert_eq!(numeric, reference(numbers));
    let ir = compile(&numeric, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(56))
    );
    let xor = numbers.replace("$n", "$(n ^ 1u32)");
    let shaped = export(&xor, 4).unwrap();
    assert_eq!(last.get().evaluations, 1);
    assert_eq!(last.get().placements, 2);
    assert_eq!(shaped, reference(&xor));
    let ir = compile(&shaped, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(57))
    );
    let different = numbers.replace("4u32", "5u32");
    let changed = export(&different, 1).unwrap();
    assert_eq!(last.get().evaluations, 2);
    let ir = compile(&changed, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(58))
    );
    for (arg, code) in [
        ("left", "P0271"),
        ("4294967295u32 + 1u32", "P0207"),
        ("false", "P0200"),
    ] {
        let diagnostic =
            export(&numbers.replace("32u32, 8u32", &format!("32u32, {arg}")), 1).unwrap_err();
        assert!(diagnostic.contains(code), "{diagnostic}");
    }
    // The same interpreter run can place two indexes. The template is
    // still checked against the written generic declaration, and the
    // second use must not inherit the type of the first.
    let generic = "use std::macros::Expr;
        macro fn pick<T>(x: Expr<T>, first: bool, y: Expr<T>) -> Expr<T> {
            if first { `$x` } else { y }
        }
        fn main() -> u32 {
            let flag = pick!(true, true, false);
            let n = pick!(14u32, true, 99u32);
            if flag { n } else { 77u32 }
        }";
    let forward = generic
        .replace(
            "macro fn pick",
            "fn choose<U>(x: Expr<U>, first: bool, y: Expr<U>) -> Expr<U> {
            if first { x } else { y }
        } macro fn pick",
        )
        .replace("if first { `$x` } else { y }", "choose<T>(x, first, y)");
    for src in [forward.replace("choose<T>", "choose"), forward] {
        let selected = export(&src, 4).unwrap();
        assert_eq!(last.get().evaluations, 1);
        assert_eq!(last.get().placements, 2);
        assert_eq!(selected, reference(&src));
        let ir = compile(&selected, None);
        assert_eq!(
            proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
            Ok(Val::Int(14))
        );
    }
    // Use one helper under two types. Its quote writes the parameter
    // explicitly and must receive the index of this call, not the index
    // of an earlier invocation. A later helper forms a new tuple index.
    let relay = "use std::macros::Expr;
        fn keep<U>(e: Expr<U>) -> Expr<U> { `{ let x: U = $e; x }` }
        fn pack<V>(e: Expr<V>) -> Expr<(V, bool)> { `($e, true)` }
        fn both<A>(e: Expr<A>) -> Expr<(A, bool)> { keep(pack(keep(e))) }
        macro fn wrap<T>(e: Expr<T>) -> Expr<(T, bool)> { both(e) }
        fn main() -> u32 {
            let (n, flag) = wrap!(43u32);
            let (x, y) = wrap!(true);
            if flag && x && y { n } else { 1u32 }
        }";
    let packed = export(relay, 4).unwrap();
    assert_eq!(last.get().evaluations, 1);
    assert_eq!(last.get().placements, 2);
    assert_eq!(packed, reference(relay));
    let ir = compile(&packed, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(43))
    );
    let selected = export(generic, 4).unwrap();
    assert_eq!(last.get().evaluations, 1);
    assert_eq!(last.get().placements, 2);
    assert_eq!(selected, reference(generic));
    let ir = compile(&selected, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(14))
    );
    assert!(
        export(&generic.replace("true, 99u32", "true, false"), 1)
            .unwrap_err()
            .contains("P0200")
    );
    let invalid = choose.replace("flag, true,", "flag, flag,");
    let diag = export(&invalid, 1).unwrap_err();
    assert!(diag.contains("P0271"), "{diag}");
}

/// The same checked body feeds the guest and the runtime. A call written
/// in a quote is independent of a call made to construct the quote.
#[test]
fn shared_scalar_calls_keep_their_runtime_declarations() {
    use proverb_resolve::{StdPrefix, parse_all, resolve_beside};
    use proverb_types::{TypesPrefix, check_for_export_using, typed_out};

    let target = Target::LITTLE_64;
    let std = StdPrefix::new(target, 1);
    let prefix = TypesPrefix::new(&std, 1);
    let source = "use std::macros::Expr;
        fn enabled(n: u32) -> bool { n == 3u32 }
        fn include(n: u32) -> bool { enabled(n) }
        fn runtime(x: bool) -> bool { !x }
        macro fn build(n: u32) -> Expr<bool> { `runtime($(include(n)))` }
        fn main() -> u32 {
            if !build!(3u32) && build!(2u32) && include(3u32) { 43u32 } else { 99u32 }
        }";
    let guest: typed_out::macro_code::Prepare = |resolved, target, input| {
        let names: Vec<_> = input
            .runs
            .iter()
            .map(|tree| tree.path_of(tree.path))
            .collect();
        assert_eq!(
            names.iter().filter(|&&n| n == "example::enabled").count(),
            1
        );
        assert_eq!(
            names.iter().filter(|&&n| n == "example::include").count(),
            1
        );
        assert!(!names.contains(&"example::runtime"));
        proverb_elab::macro_code::prepare(resolved, target, input)
    };
    let sources = PackageSource::from_example(source);
    let parsed = parse_all(&sources, 1);
    let resolved = resolve_beside(&std, sources, parsed, 1);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let (checked, reuse) = check_for_export_using(&prefix, &resolved, 4, target, None, Some(guest));
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    assert_eq!(reuse.macros.private_bodies, 1);
    assert_eq!(reuse.macros.evaluations, 2);
    let serial = proverb_types::check_with_prefix(&prefix, &resolved, 1, true, target);
    let expected = typed_out::emit_all_using(&resolved, &serial, Some(guest))
        .into_iter()
        .map(|(_, t)| t.unwrap())
        .collect::<Vec<_>>();
    let trees = typed_out::into_trees(&resolved, checked)
        .into_iter()
        .map(|(_, t)| t.unwrap())
        .collect::<Vec<_>>();
    assert_eq!(trees, expected);
    assert_eq!(trees.len(), 4);
    let ir = compile(&trees, None);
    assert_eq!(
        proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
        Ok(Val::Int(43))
    );
}

/// A cached checker result is never a cached evaluator or a proof.
#[test]
fn private_replay_rebuilds_the_program_from_current_bodies() {
    use proverb_resolve::{StdPrefix, parse_all, resolve_beside};
    use proverb_types::identity::Identity;
    use proverb_types::replay::{Revision, SourceCache};
    use proverb_types::{TypesPrefix, check_for_export_using, typed_out};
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

    let target = Target::LITTLE_64;
    let std = StdPrefix::new(target, 1);
    let prefix = TypesPrefix::new(&std, 1);
    for resident in [false, true] {
        let mut cache = Memory(Default::default(), resident.then(Default::default));
        for (body, argument, expected, misses, verify) in [
            ("$x | 2u32", "40u32", Some(42), 2, false),
            ("$x | 2u32", "41u32", Some(43), 0, false),
            ("$x | 4u32", "41u32", Some(45), 1, false),
            ("true", "41u32", None, 1, false),
            ("$x | 2u32", "41u32", Some(43), 0, true),
        ] {
            let text = format!(
                "use std::macros::Expr;
                fn build(x: Expr<u32>) -> Expr<u32> {{ `{body}` }}
                macro fn run(e: Expr<u32>) -> Expr<u32> {{ let out = build(e); out }}
                fn main() -> u32 {{ run!({argument}) }}"
            );
            let sources = PackageSource::from_example(&text);
            let parsed = parse_all(&sources, 1);
            let resolved = resolve_beside(&std, sources, parsed, 1);
            assert_eq!(resolved.errors(), 0, "{}", resolved.render());
            let check = |memory| {
                check_for_export_using(
                    &prefix,
                    &resolved,
                    2,
                    target,
                    memory,
                    Some(proverb_elab::macro_code::prepare),
                )
            };
            let (fresh, _) = check(None);
            let (warm, reuse) = check(Some((&cache as &dyn SourceCache, verify)));
            assert!(
                reuse.differs.is_empty() && reuse.signatures_differ.is_empty(),
                "{text}"
            );
            assert_eq!(warm.render(&resolved), fresh.render(&resolved), "{text}");
            assert_eq!(reuse.macros.private_bodies, misses, "{text}");
            let got = typed_out::into_trees(&resolved, warm);
            assert_eq!(got, typed_out::into_trees(&resolved, fresh), "{text}");
            if let Some(result) = expected {
                assert_eq!(reuse.macros.evaluations, 1);
                assert_eq!(got.len(), 1);
                let decls = got.into_iter().map(|(_, t)| t.unwrap()).collect::<Vec<_>>();
                let ir = compile(&decls, None);
                assert_eq!(
                    proverb_eval::run(&ir, index(&ir, "example::main"), Budget::default()).0,
                    Ok(Val::Int(result))
                );
            } else {
                assert_eq!(reuse.macros.evaluations, 0);
                assert!(got.is_empty());
            }
            if resident {
                cache.1 = reuse.resident;
            }
        }
    }

    // A session has a retained declaration epoch. Exercise both a hit
    // and a miss in the private program with ordinary siblings outside
    // its closure. Restoring an old helper must not re-emit it.
    let mut session = proverb_resolve::ResolutionSession::default();
    let mut cache = Memory(Default::default(), Some(Default::default()));
    for (body, misses, sparse) in [
        ("$x | 2u32", 2, false),
        ("$x | 4u32", 1, true),
        ("$x | 2u32", 0, true),
        ("$x | 8u32", 1, true),
    ] {
        let text = format!(
            "use std::macros::Expr;
            fn build(x: Expr<u32>) -> Expr<u32> {{ `{body}` }}
            macro fn run(e: Expr<u32>) -> Expr<u32> {{ let out = build(e); out }}
            fn caller() -> u32 {{ run!(41u32) }}
            fn spare() -> u32 {{ 7u32 }}
            fn unrelated() -> bool {{ false }}"
        );
        let (resolved, _) = session.resolve(&std, live_macro_module(&text), 1);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        cache.1.as_mut().unwrap().advance(&resolved, 1, |_| false);
        let check = |memory| {
            check_for_export_using(
                &prefix,
                &resolved,
                1,
                target,
                memory,
                Some(proverb_elab::macro_code::prepare),
            )
        };
        let (fresh, _) = check(None);
        let (warm, reuse) = check(Some((&cache as &dyn SourceCache, false)));
        assert_eq!(warm.errors(), 0, "{}", warm.render(&resolved));
        assert_eq!(
            typed_out::into_trees(&resolved, warm),
            typed_out::into_trees(&resolved, fresh),
            "{text}"
        );
        assert_eq!(reuse.macros.private_bodies, misses, "{text}");
        assert_eq!(reuse.macros.evaluations, 1, "{text}");
        cache.1 = reuse.resident;
        let state = cache.1.as_ref().unwrap();
        assert_eq!(state.sparse, sparse, "{text}");
        assert_eq!(state.visited, if sparse { 3 } else { 5 }, "{text}");
    }
}

fn live_macro_module(text: &str) -> proverb_resolve::Inputs {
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

/// A handle can be copied even if the runtime expression is a linear
/// value. Check both the failing and the successful use after placement.
#[test]
fn code_is_copy_even_when_its_index_is_not_discardable() {
    use c::error::Cause;
    use proverb_resolve::{StdPrefix, parse_all, resolve_beside};
    use proverb_types::{TypesPrefix, check_for_export_using, typed_out::into_trees};
    let target = Target::LITTLE_64;
    let std = StdPrefix::new(target, 1);
    let prefix = TypesPrefix::new(&std, 1);
    let source = r#"
use std::macros::Expr;
#[derive(!Discard)]
enum Ticket { Seat(bool) }
fn redeem(t: Ticket) -> bool { match t { Ticket::Seat(value) => value } }
fn inspect(t: Expr<Ticket>) -> Expr<bool> { `redeem($t)` }
macro fn test_ticket(t: Expr<Ticket>) -> Expr<bool> {
    let first = inspect(t);
    let second = inspect(t);
    `$first && $second`
}
fn use_ticket(t: Ticket) -> bool { test_ticket!(t) }
"#;
    // A fill reads the enclosing binding itself. Creating a new
    // binding for each read would lose the second move or the first
    // transfer. An unselected branch contributes neither.
    let scoped = r#"
use std::macros::Expr;
#[derive(!Discard)]
enum Ticket { Seat(bool) }
fn redeem(t: Ticket) -> bool { match t { Ticket::Seat(value) => value } }
macro fn test_ticket(t: Expr<Ticket>, twice: bool) -> Expr<bool> {
    `{ let seat = $t; $if twice { redeem(seat) && redeem(seat) } else { redeem(seat) } }`
}
fn use_ticket(t: Ticket) -> bool { test_ticket!(t, true) }
"#;
    for (src, twice) in [
        (source.replace("`$first && $second`", "first"), false),
        (source.to_owned(), true),
        (scoped.replace("!(t, true)", "!(t, false)"), false),
        (scoped.to_owned(), true),
    ] {
        let sources = PackageSource::from_example(&src);
        let parsed = parse_all(&sources, 1);
        let resolved = resolve_beside(&std, sources, parsed, 1);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let (checked, _) = check_for_export_using(
            &prefix,
            &resolved,
            1,
            target,
            None,
            Some(proverb_elab::macro_code::prepare),
        );
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let decls = into_trees(&resolved, checked)
            .into_iter()
            .map(|(_, d)| d.unwrap())
            .collect::<Vec<_>>();
        let mut store = c::new_store();
        let env = Env::on(target).with(&mut store, &decls);
        let (program, _) = elaborate_program_with_origins(&mut store, &env, &decls).unwrap();
        let mut program = program.after(c::prelude());
        let result = Checked13::filling(&mut store, &mut program, &FactSearch);
        if twice {
            let err = result
                .err()
                .expect("the second use must still consume the ticket");
            assert_eq!(err.decl, "example::use_ticket");
            assert_eq!(err.cause, Some(Cause::UnavailableMove), "{err}");
        } else {
            result.unwrap();
        }
    }
}

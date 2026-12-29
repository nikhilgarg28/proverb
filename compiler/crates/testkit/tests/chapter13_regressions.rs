//! Chapter 13 regressions from the migration off the legacy compiler
//! (ledger M1-*): each test pairs a recovered behavior with nearby
//! programs that must still reject. Programs of the frozen legacy corpus
//! they start from are kept in `tests/frozen`, one per input id, as captured
//! but for proofs that used `rewrite`, which now use strategies (RFC 0120).
use proverb_testkit::litmus;

#[test]
fn proof_search_cannot_supply_a_data_argument() {
    for result in ["False", "(1 === 2)"] {
        let source = format!(
            "use std::logical::False; logic fn no_witness(n: Nat, h: Nat -> @{result}, p: Prop) -> @p {{ _ }}"
        );
        let report = litmus::report(&source);
        let error = report.all().next().expect("instantiated a data argument");
        assert_eq!(error.code, "P0312", "{}", error.rendered);
    }
    for (args, body, valid) in [
        ("n: Nat, h: Nat -> @p", "h(n)", true),
        ("n: Nat, h: Nat -> @p", "_", false),
        ("q: Prop, h: Prop -> @p", "_", false),
        ("q: Prop, a: @q, h: @(q ==> p)", "_", true),
    ] {
        let source = format!("logic fn law(p: Prop, {args}) -> @p {{ {body} }}");
        let report = litmus::report(&source);
        let first = report.all().next();
        assert_eq!(
            first.is_none(),
            valid,
            "{source}: {:?}",
            first.map(|e| &e.rendered)
        );
        if let Some(error) = first {
            assert_eq!(error.code, "P0312", "{}", error.rendered);
        }
    }
}

/// Each part of a `&&` fact is known, however deep it stands
/// (`logic.hole.fact`): `a && b && ..` nests once for each part.
#[test]
fn every_part_of_a_long_conjunction_is_known() {
    let given = "a: bool, b: bool, c: bool, d: bool, e: bool, f: bool, g: bool";
    for (part, known) in [("a", true), ("d", true), ("f", true), ("g", false)] {
        for fact in [
            "a && b && c && d && e && f",
            "a && (b && (c && (d && (e && f))))",
        ] {
            let source = format!("logic fn part({given}, h: @({fact})) -> @({part}) {{ _ }}");
            let report = litmus::report(&source);
            let codes: Vec<_> = report.all().map(|e| e.code.clone()).collect();
            assert_eq!(
                codes,
                if known { vec![] } else { vec!["P0312"] },
                "{source}"
            );
        }
    }
}

/// A tuple's type reads the value of a local that is not a parameter
/// (`types.tuple.dependent`), so its proof is checked against that value:
/// a false one is refused, wherever the local was given it. A local with
/// no value where the tuple is made has none to read.
#[test]
fn a_tuple_type_reads_the_value_of_the_local_it_names() {
    let program = |body: &str| {
        format!(
            "fn f(x: u64, y: u64, c: bool, p: @(x === y)) -> u64 {{ {body} low }} fn main() {{}}"
        )
    };
    let pair = "let (low, h): (low: u64, @(low === high)) =";
    for body in [
        format!("let high = y; {pair} (x, p);"),
        format!("let high: u64; {pair} {{ high = y; (x, p) }};"),
        format!("let high: u64; {pair} {{ let k = x; {{ high = y; (k, p) }} }};"),
        format!("let high: u64; {pair} {{ high = y; if c {{ (x, p) }} else {{ (y, _) }} }};"),
    ] {
        expect_accepted(&program(&body));
    }
    for (body, code) in [
        (format!("let high = 7; {pair} (x, p);"), "P0200"),
        (format!("let high = 7; {pair} (x, _);"), "P0312"),
        (
            format!("let high: u64; {pair} {{ high = 7; (x, _) }};"),
            "P0312",
        ),
        (format!("let mut high = y; {pair} (x, p);"), "P0268"),
        (format!("let high: u64; {pair} (x, p); high = y;"), "P0310"),
        (
            format!(
                "let high: u64; {pair} if c {{ high = y; (x, p) }} else {{ high = x; (x, _) }};"
            ),
            "P0300",
        ),
    ] {
        expect_source_error(&program(&body), code);
    }
}

/// A proof written for a tuple's component or a struct's field that proves
/// something else is a mismatch in the program, as it is for a `let`.
#[test]
fn a_component_proved_by_another_fact_is_a_mismatch() {
    let given = "x: u64, y: u64, z: u64, p: @(x === y)";
    for program in [
        format!("fn f({given}) {{ let h: @(x === z) = p; }}"),
        format!("fn f({given}) {{ let (low, h): (low: u64, @(low === z)) = (x, p); }}"),
        format!(
            "struct S {{ low: u64, z: u64, h: @(low === z) }}
             fn f({given}) {{ let s = S {{ low: x, z, h: p }}; }}"
        ),
    ] {
        expect_source_error(&format!("{program} fn main() {{}}"), "P0200");
    }
    // the function's own result is given at its return, as `gives` is
    for list in ["(low: u64, @(low === z))", "(low: u64, h: @(low === z))"] {
        let program = format!("fn f({given}) -> {list} {{ (x, p) }} fn main() {{}}");
        expect_source_error(&program, "P0312");
    }
}

/// Decision 1 (`logic.decide`): a condition in logic is a `bool`. 026921's
/// `if n === 0` is rejected with a fix-it; its migration `decide!(n === 0)`
/// checks, and each branch knows the decision. A proposition with no
/// decider is P0325, and `decide!` in run-time code P0213.
#[test]
fn logical_conditions_decide_their_propositions_explicitly() {
    let first = |source: &str| {
        let report = litmus::report(source);
        report
            .all()
            .next()
            .map(|e| (e.code.to_string(), e.rendered.clone()))
    };
    let (code, rendered) =
        first("logic fn pending(n:Nat)->Nat { if n === 0 { 0 } else { n } }").expect("rejected");
    assert_eq!(code, "P0200", "{rendered}");
    assert!(rendered.contains("decide!(n === 0)"), "{rendered}");
    for source in [
        "logic fn pending(n:Nat)->Nat { if decide!(n === 0) { 0 } else { n } }",
        "logic fn both(a:Nat, b:Int)->Nat { if decide!(a < 3 && b >= 0) { 1 } else { 0 } }",
        "logic fn flag(b:bool)->Nat { if b { 1 } else { 0 } }",
        "logic fn bit(n:Nat)->bool { decide!(n % 2 === 1) }",
        // the then branch knows the decided fact
        "logic fn pick(n:Nat)->Nat { if decide!(n === 0) { let h: @(n === 0) = _; 0 } else { n } }",
    ] {
        if let Some((_, rendered)) = first(source) {
            panic!("{source}\n{rendered}");
        }
    }
    for (source, code) in [
        (
            "logic fn f(n:Nat)->Nat { if decide!(forall |x: Nat| x === x) { n } else { 0 } }",
            "P0325",
        ),
        (
            "fn f(n:u32)->u32 { if decide!(n === 0) { 0 } else { n } }",
            "P0213",
        ),
        // the else branch does not know it
        (
            "logic fn pick(n:Nat)->Nat { if decide!(n === 0) { 0 } else { let h: @(n === 0) = _; n } }",
            "P0312",
        ),
    ] {
        let (found, rendered) = first(source).unwrap_or_else(|| panic!("accepted {source}"));
        assert_eq!(found, code, "{rendered}");
    }
}

/// Decision 7 (`ops.reachable`): code after a statement that cannot
/// finish is rejected as unreachable (P0255) before anything checks the
/// proofs in it, and so is plain code there.
#[test]
fn unreachable_statements_are_rejected_before_their_proofs() {
    let mut count = 0;
    // the legacy tests proofs_after_zero_code_declarations_and_returns_are_not_omitted,
    // unreachable_logical_member_calls_are_never_silently_erased and
    // conditional_proof_values_check_every_arm_and_export_only_the_result
    for id in [
        "01407d98a41668823471",
        "234d49d724aa16734f75",
        "4521685f766e459b8b0f",
        "5445a9c6db85eb8a5b79",
        "76c95d62d60c7f98cff5",
        "93ac0aa884de2a157f33",
        "af53e7a5298c3754c4ec",
        "cf6e018d13bf7ff4f3e6",
        "d5ee6668e476995a6994",
        "fad20dd3805ebf6c9435",
    ] {
        let source = frozen_source(id);
        let report = litmus::report(&source);
        let error = report
            .all()
            .next()
            .unwrap_or_else(|| panic!("accepted {source}"));
        assert_eq!(error.code, "P0255", "{}", error.rendered);
        count += 1;
    }
    assert_eq!(count, 10);
    // the old spelling of plain dead code, now rejected; its migration and
    // a reachable near miss stay accepted
    let report = litmus::report("fn f(x: u32) -> u32 { return x; let y = x; }");
    let error = report.all().next().expect("rejected");
    assert_eq!(error.code, "P0255", "{}", error.rendered);
    for source in [
        "fn f(x: u32) -> u32 { return x; }",
        "fn f(x: u32) -> u32 { if x == 0 { return x; } prove(x === x); x }",
    ] {
        if let Some(error) = litmus::report(source).all().next() {
            panic!("{}", error.rendered);
        }
    }
}

#[test]
fn unused_proof_parameters_still_have_to_match() {
    for (quantified, parameter) in [("Nat", "bool"), ("bool", "Nat")] {
        for found in [parameter, quantified] {
            let source =
                format!("logic fn f()->@(forall |x:{quantified}| x === x) {{ |x:{found}| _ }}");
            let report = litmus::report(&source);
            let errors: Vec<_> = report.all().collect();
            if found == quantified {
                assert!(errors.is_empty(), "{source}");
            } else {
                assert_eq!(errors.len(), 1, "{source}");
                let error = errors[0];
                assert_eq!(error.code, "P0200", "{}", error.rendered);
                assert!(
                    error.rendered.contains(&format!(
                        "type `{quantified}`, but this parameter has type `{found}`"
                    )),
                    "{}",
                    error.rendered
                );
            }
        }
    }
}

#[test]
fn final_of_a_mutable_accessor_result_is_known_at_release() {
    let program = r#"
        fn view(p: &mut u32) -> (out: &mut u32)
            gives(@(out === p), @(final!(p) === final!(out))) { p }
        fn main() -> u32 {
            let mut n: u32 = 7;
            { let value = &mut view(&mut n); prove!(value === 7); value = 42; }
            prove!(n === 42);
            n
        }
    "#;
    if let Some(error) = litmus::report(program).all().next() {
        panic!("{}", error.rendered);
    }
    for wrong in [
        program.replace("value === 7", "value === 42"),
        program.replace("n === 42", "n === 7"),
        program.replace("final!(out)", "out"),
    ] {
        let report = litmus::report(&wrong);
        let error = report
            .all()
            .next()
            .unwrap_or_else(|| panic!("accepted {wrong}"));
        assert_eq!(error.code, "P0312", "{}", error.rendered);
    }
}

/// M1-24. An equation alone cannot transport a proof, and a rewrite
/// already visited is not reapplied to a later rewrite's result.
#[test]
fn an_opening_does_not_install_a_rewrite() {
    let mut reviewed = 0;
    for id in ["7f242ccf78dfd63531f9", "e0536199c2539709439d"] {
        let source = frozen_source(id);
        let changes = match id {
            "7f242ccf78dfd63531f9" => [
                ("let h = prove!(relation(n) === unfold!(relation(n))); ", ""),
                ("n === n", "n === 0"),
                ("@(relation(n))", "@(relation(0))"),
            ],
            "e0536199c2539709439d" => [
                (
                    "rewrite first(n) => (n) by prove!(first(n) === unfold!(first(n))); ",
                    "",
                ),
                (
                    "rewrite second(n) => (first(n)) by prove!(second(n) === unfold!(second(n))); ",
                    "",
                ),
                ("@(second(n) === n)", "@(second(n) === 0)"),
            ],
            _ => unreachable!(),
        };
        let explicit = if id.starts_with("7f242") {
            source.replace("; _", "; rewrite relation(n) => (n === n) by h; _")
        } else {
            let first = changes[0].0;
            let second = changes[1].0;
            source.replace(&format!("{first}{second}"), &format!("{second}{first}"))
        };
        assert_ne!(source, explicit);
        if let Some(error) = litmus::report(&explicit).all().next() {
            panic!("{id}: {}", error.rendered);
        }
        for changed in std::iter::once(source.clone()).chain(changes.into_iter().map(
            |(original, replacement)| {
                let changed = source.replace(original, replacement);
                assert_ne!(source, changed);
                changed
            },
        )) {
            let report = litmus::report(&changed);
            let errors: Vec<_> = report.all().collect();
            assert_eq!(errors.len(), 1, "{changed}");
            assert_eq!(errors[0].code, "P0312", "{}", errors[0].rendered);
        }
        reviewed += 1;
    }
    assert_eq!(reviewed, 2);
}

#[test]
fn a_linear_enum_needs_a_consuming_use_even_with_plain_payloads() {
    for body in [
        "0",
        "match t { _ => 0 }",
        "match t { Ticket::Seat(n) if n == 1 => n, _ => 0 }",
        "match &t { Ticket::Seat(n) => n, Ticket::Row(n) => n }",
    ] {
        let source = format!(
            "#[derive(!Discard)] enum Ticket {{ Seat(u32), Row(u32) }}
             fn f(t: Ticket) -> u32 {{ {body} }}"
        );
        let report = litmus::report(&source);
        let errors: Vec<_> = report.all().collect();
        assert_eq!(errors.len(), 1, "{source}");
        assert_eq!(errors[0].code, "P0311", "{}", errors[0].rendered);
        let ordinary = source.replace("#[derive(!Discard)]", "");
        if let Some(error) = litmus::report(&ordinary).all().next() {
            panic!("{}", error.rendered);
        }
    }
    for body in [
        "match t { Ticket::Seat(n) => n, Ticket::Row(n) => n }",
        "redeem(t)",
    ] {
        let source = format!(
            "#[derive(!Discard)] enum Ticket {{ Seat(u32), Row(u32) }}
             fn redeem(t: Ticket) -> u32 {{ match t {{ Ticket::Seat(n) => n, Ticket::Row(n) => n }} }}
             fn f(t: Ticket) -> u32 {{ {body} }}"
        );
        if let Some(error) = litmus::report(&source).all().next() {
            panic!("{}", error.rendered);
        }
    }
}

#[test]
fn nominal_requirements_survive_logical_annotations() {
    let header = "use std::logical::ModelOf;
        #[derive(Copy)] enum Maybe<T: Copy> { Nothing, Value(T) }
        struct R { n: u32 }";
    for wrapper in ["Maybe<A>", "ModelOf<Maybe<A>>", "Snap<Maybe<A>>"] {
        for (binder, argument, accepted) in [
            ("", "R", false),
            ("<T: ?Discard>", "T", false),
            ("<T: Copy>", "T", true),
            ("", "u32", true),
        ] {
            let ty = wrapper.replace('A', argument);
            let source = format!("{header}\nlogic fn f{binder}(x: {ty}) -> {ty} {{ x }}");
            let report = litmus::report(&source);
            let errors: Vec<_> = report.all().collect();
            if accepted {
                if let Some(error) = errors.first() {
                    panic!("{source}\n{}", error.rendered);
                }
            } else {
                assert_eq!(errors.len(), 1, "{source}");
                assert_eq!(errors[0].code, "P0225", "{}", errors[0].rendered);
                assert!(
                    errors[0].message.contains("does not satisfy `Copy`"),
                    "{}",
                    errors[0].rendered
                );
            }
        }
    }
}

#[test]
fn explicit_receivers_and_trait_qualifiers_keep_their_requirements() {
    for (id, code, text, old, new) in [
        (
            "5ff509b282eb06ae9ae2",
            "P0201",
            "trait qualifier",
            "Truth(7)",
            "Truth",
        ),
        (
            "161db635ea40e9f6cda4",
            "P0300",
            "Deref target",
            "Handle",
            "Bag",
        ),
    ] {
        let source = frozen_source(id);
        let report = litmus::report(&source);
        let errors: Vec<_> = report.all().collect();
        assert_eq!(errors.len(), 1, "{source}");
        assert_eq!(errors[0].code, code, "{}", errors[0].rendered);
        assert!(errors[0].message.contains(text), "{}", errors[0].rendered);
        let valid = source.replace("struct Handle {}", "").replace(old, new);
        if let Some(error) = litmus::report(&valid).all().next() {
            panic!("{}", error.rendered);
        }
    }
}

#[test]
fn relaxed_enum_payload_must_still_be_consumed() {
    let source = "enum Maybe<T: ?Discard> { Nothing, Just(T) }
        fn keep<T: ?Discard>(m: Maybe<T>) {}";
    let report = litmus::report(source);
    let errors: Vec<_> = report.all().collect();
    assert_eq!(errors.len(), 1);
    assert_eq!(errors[0].code, "P0311", "{}", errors[0].rendered);
}

#[test]
fn ground_requirements_cannot_be_their_own_evidence() {
    for signature in ["logic fn f() -> Nat", "fn f() -> u32", "fn f<T>() -> u32"] {
        let source = format!("trait Need {{}} {signature} where bool: Need {{ 1 }}");
        let report = litmus::report(&source);
        assert_eq!(report.front_end.len(), 1, "{source}");
        assert_eq!(report.front_end[0].code, "P0225");
        let valid = format!("{source} impl Need for bool {{}}");
        if let Some(error) = litmus::report(&valid).front_end.first() {
            panic!("{}", error.rendered);
        }
    }
    let generic = "trait Need {} fn f<T>(x: T) -> T where T: Need { x }";
    assert!(litmus::report(generic).front_end.is_empty());
}

#[test]
fn member_contracts_preserve_structure_before_conversion() {
    for (id, before, after) in [
        ("ffd4dc93d361a6bc5052", "n === n + 0", "n === (n)"),
        ("6e25f0340d700dc1b0e4", "2+1 === 3", "1+2 === 3"),
    ] {
        let source = frozen_source(id);
        let report = litmus::report(&source);
        assert_eq!(report.front_end.len(), 1, "{source}");
        assert_eq!(report.front_end[0].code, "P0200");
        assert!(
            report.front_end[0]
                .message
                .contains("does not match the trait declaration")
        );
        let valid = source.replace(before, after);
        if let Some(error) = litmus::report(&valid).all().next() {
            panic!("{}", error.rendered);
        }
    }
    for (signature, valid, invalid) in [
        (
            "fn f(a: u32) needs(@(a === a))",
            "fn f(b: u32) needs(@(b === b)) {}",
            "fn f(b: u32) needs(@(b === b + 0)) {}",
        ),
        (
            "logic fn f(a: Nat, h: @(a === a)) -> Nat",
            "logic fn f(b: Nat, h: @(b === b)) -> Nat { b }",
            "logic fn f(b: Nat, h: @(b + 0 === b)) -> Nat { b }",
        ),
        (
            "fn f(a: u32) gives(@(a + 1 === a + 1))",
            "fn f(b: u32) gives(@(b + 1 === b + 1)) {}",
            "fn f(b: u32) gives(@(b * 1 === b + 1)) {}",
        ),
    ] {
        let source = |method: &str| {
            format!("trait T {{ {signature}; }} struct S {{}} impl T for S {{ {method} }}")
        };
        let report = litmus::report(&source(invalid));
        assert!(
            report
                .front_end
                .iter()
                .any(|d| d.code == "P0200" && d.message.contains("does not match")),
            "{invalid}"
        );
        assert!(
            litmus::report(&source(valid)).front_end.is_empty(),
            "{valid}"
        );
    }
}

#[test]
fn written_logical_arguments_keep_their_source_class() {
    let identity = "logic fn identity<A: Logical + Copy>(value: A) -> A { value }";
    for ty in ["bool", "u32", "R", "(Nat, bool)"] {
        let source = format!(
            "#[derive(Copy)] struct R {{ n: u32 }} {identity}
            logic fn bad(value: {ty}) -> {ty} {{ identity<{ty}>(value) }}"
        );
        let report = litmus::report(&source);
        assert!(
            report
                .front_end
                .iter()
                .any(|d| d.code == "P0225" && d.message.contains("logical type")),
            "{source}"
        );
    }
    for ty in ["Nat", "Snap<bool>", "ModelOf<bool>"] {
        let source = format!(
            "use std::logical::ModelOf; {identity}
            logic fn keep(value: {ty}) -> {ty} {{ identity<{ty}>(value) }}"
        );
        if let Some(error) = litmus::report(&source).all().next() {
            panic!("{source}: {}", error.rendered);
        }
    }
}

#[test]
fn logical_requirements_apply_to_defaults_and_nominal_arguments() {
    for declaration in [
        "logic fn identity<A: Logical + Copy = bool>(x: A) -> A { x }",
        "#[derive(Logical)] struct Boxed<A: Logical + Copy> { value: A } logic fn f(x: Boxed<bool>) {}",
        "trait Read<A: Logical + Copy> {} fn f<T: Read<bool>>() {}",
    ] {
        let report = litmus::report(declaration);
        assert!(
            report
                .front_end
                .iter()
                .any(|d| d.code == "P0225" && d.message.contains("logical type")),
            "{declaration}"
        );
        let current = declaration.replace("bool", "Nat");
        if let Some(error) = litmus::report(&current).front_end.first() {
            panic!("{current}: {}", error.rendered);
        }
    }
}

/// The frozen conditional 026921 was unsupported in the old compiler, and
/// owner decision 1 makes its condition a `bool` written with `decide!`
/// (M1-128). Make the branches observably distinct, then try both wrong
/// results.
#[test]
fn a_decidable_natural_equality_selects_only_its_own_branch() {
    let source = r#"
use std::proof::Goal;
logic fn choose(n: Nat) -> Nat { if decide!(n === 0) { 42 } else { n } }
logic fn zero() -> @(choose(0) === 42) {
    prove!(_) by |g: Goal| g.open(names!(choose)).check()
}
logic fn nonzero() -> @(choose(3) === 3) {
    prove!(_) by |g: Goal| g.open(names!(choose)).check()
}
"#;
    if let Some(e) = litmus::report(source).all().next() {
        panic!("{}", e.rendered);
    }
    for wrong in [
        source.replace("choose(0) === 42", "choose(0) === 0"),
        source.replace("choose(3) === 3", "choose(3) === 42"),
    ] {
        let report = litmus::report(&wrong);
        let errors: Vec<_> = report.all().collect();
        assert_eq!(errors.len(), 1, "{wrong}");
        assert_eq!(errors[0].code, "P0312", "{}", errors[0].rendered);
    }
}

#[test]
fn a_copy_supertrait_cannot_be_dropped() {
    // M1-37: validate the implementation itself, including when unused.
    for source in [
        "trait RequiresCopy: Copy {}",
        "trait RequiresCopy: Copy {} impl RequiresCopy for u32 {}
         trait Child: RequiresCopy {} impl Child for u32 {}
         fn twice<T: Child>(x: T) -> (T, T) { (x, x) }",
    ] {
        if let Some(error) = litmus::report(source).all().next() {
            panic!("{}", error.rendered);
        }
    }
    let report = litmus::report(
        "trait RequiresCopy: Copy {} struct R { x: u32 } impl RequiresCopy for R {}",
    );
    assert_eq!(report.front_end.len(), 1);
    assert_eq!(report.front_end[0].code, "P0225");
    assert!(report.front_end[0].message.contains("R: Copy"));
    let source = "trait Base {} trait Derived: Base {}
        struct R { x: u32 } impl Base for R {} impl Derived for R {}";
    if let Some(error) = litmus::report(source).all().next() {
        panic!("{}", error.rendered);
    }
}

/// The old elaborator refused a runtime type in a logical signature
/// (5ec2aa). Owner decision 4 keeps that rejection, even with `T: Copy`.
/// The migrated spelling observes the model, which needs no bound.
#[test]
fn a_runtime_type_parameter_enters_a_logical_signature_through_its_model() {
    for original in [
        "logic fn f<T:Copy>(x:T)->T { x }",
        "logic fn f<T>(x: T) -> Nat { 0 }",
        "logic fn f<T>() -> T { _ }",
        "logic fn f<T>(x: (Nat, T)) -> Nat { 0 }",
        "trait Tr { logic fn f(x: Self) -> Nat; }",
        "trait Tr<A> { logic fn f(x: A) -> Nat; }",
    ] {
        let report = litmus::report(original);
        // a `_` for a `T` is a second error of its own: a hole stands only
        // for a proof (`logic.hole`)
        let errors: Vec<_> = report
            .all()
            .filter(|e| !(e.code == "P0200" && e.message == "a hole can only stand for a proof"))
            .collect();
        assert_eq!(errors.len(), 1, "{original}");
        assert_eq!(errors[0].code, "P0225", "{}", errors[0].rendered);
        assert!(
            errors[0].message.contains("logical signature"),
            "{original}"
        );
    }
    let source = r#"
use std::logical::ModelOf;
use std::proof::Goal;
logic fn f<T>(x: ModelOf<T>) -> ModelOf<T> { x }
logic fn g(x: u32) -> @(f<u32>(x) === x) {
    prove!(_) by |g: Goal| g.open(names!(f)).check()
}
struct R { x: u32 }
logic fn moved(r: ModelOf<R>) -> ModelOf<R> { f<R>(r) }
"#;
    if let Some(error) = litmus::report(source).all().next() {
        panic!("{}", error.rendered);
    }
    let wrong = source.replace("f<u32>(x) === x)", "f<u32>(x) === 0)");
    assert!(
        litmus::report(&wrong).all().any(|e| e.code == "P0312"),
        "{wrong}"
    );
    // A bare logical receiver observes the model.
    for accepted in [
        "logic fn f<T: Logical + Copy>(x: T) -> T { x }",
        "logic fn f<T>(_x: &T) -> Nat { 0 }",
        "trait Tr { logic fn g(self) -> Nat; }",
        "trait Tr: Logical { logic fn f(x: Self) -> Nat; }",
    ] {
        if let Some(error) = litmus::report(accepted).all().next() {
            panic!("{accepted}\n{}", error.rendered);
        }
    }
}

/// Two decided litmus positives use a bare logic fn type parameter as a
/// logical type. Under owner decision 4 they reject at the signature
/// until their design migration lands. The migrated spelling only adds
/// the parameter's class; both still check (M1-125).
#[test]
fn decision_4_litmus_migrations_check_with_a_logical_bound() {
    for (original, from, to) in [
        (
            include_str!("../../../../litmus/logic-match-refine/arm-states-variable.accept.prvb"),
            "<T>(l",
            "<T: Logical + Copy>(l",
        ),
        (
            include_str!("../../../../litmus/types-logical/snapshot-numeral-inferred.accept.prvb"),
            "same<A>",
            "same<A: Logical + Copy>",
        ),
    ] {
        let report = litmus::report(original);
        assert!(
            report
                .all()
                .any(|e| e.code == "P0225" && e.message.contains("logical signature"))
        );
        let migrated = original.replace(from, to);
        assert_ne!(migrated, original);
        if let Some(error) = litmus::report(&migrated).all().next() {
            panic!("{}", error.rendered);
        }
    }
}

/// Exercise proof-only inference independently of std::logical::exact.
#[test]
fn nested_proofs_determine_type_and_value_parameters() {
    let source = r#"
logic fn keep<A: Logical + Copy, a: A, b: A>(h: @(a === b)) -> @(a === b) { h }
logic fn f(x: Nat, y: Nat, h: @(x === y)) -> @(x === y) { keep(keep<Nat>(h)) }
logic fn g(x: (Nat, bool), y: (Nat, bool), h: @(x === y)) -> @(x === y) { keep(h) }
"#;
    if let Some(error) = litmus::report(source).all().next() {
        panic!("{}", error.rendered);
    }
    let conflict = r#"
logic fn keep<A: Logical + Copy, a: A, b: A>(h: @(a === b)) -> @(a === b) { h }
logic fn f(x: Nat, y: Nat, z: Nat, h: @(x === z)) -> @(x === y) { keep<Nat, x, y>(h) }
"#;
    let report = litmus::report(conflict);
    assert_eq!(report.all().next().unwrap().code, "P0312");
}

/// af1aec used a logical default. A partial explicit argument list must
/// use the default and the declaration must check its class. Without the
/// default, a logic call's list may stop early: the argument's type fixes
/// `B` (`logic.call.infer`).
#[test]
fn a_logical_default_is_checked_and_can_be_selected() {
    let source = r#"
logic fn keep<A: Logical + Copy, B: Logical + Copy = Nat>(value: B) -> B { value }
logic fn chosen(x: Nat) -> Nat { keep<Nat>(x) }
"#;
    for accepted in [source.to_string(), source.replace(" = Nat", "")] {
        if let Some(error) = litmus::report(&accepted).all().next() {
            panic!("{}", error.rendered);
        }
    }
    let wrong = source.replace(" = Nat", " = bool");
    let report = litmus::report(&wrong);
    assert!(
        report.front_end.iter().any(|e| e.code == "P0225"),
        "{wrong}"
    );
}

/// In 471c47 the default calls through a wrapper that overrides the
/// method. Re-entering the same wrapper with no base case is different.
#[test]
fn a_constructed_receiver_can_break_default_dispatch_recursion() {
    let source = r#"
        struct Wrap<T: ?Discard> { value: T }
        trait Good {
            logic fn law(n: Nat) -> @(n === n) { helper<Wrap<Self>>(n) }
        }
        impl<T: ?Discard> Good for Wrap<T> {
            logic fn law(n: Nat) -> @(n === n) { _ }
        }
        logic fn helper<T: ?Discard + Good>(n: Nat) -> @(n === n) { T::law(n) }
        struct B {}
        impl Good for B {}
        logic fn call(n: Nat) -> @(n === n) { <B as Good>::law(n) }
    "#;
    if let Some(error) = litmus::report(source).all().next() {
        panic!("{}", error.rendered);
    }
    // A growing receiver never repeats a concrete instance, but the
    // selected witness still depends on its own generic definition.
    for receiver in ["Wrap<T>", "Wrap<Wrap<T>>"] {
        let cycle = source.replace("{ _ }", &format!("{{ helper<{receiver}>(n) }}"));
        let report = litmus::report(&cycle);
        assert!(report.all().any(|e| e.code == "P0326"), "{receiver}");
    }
}

#[test]
fn a_bare_logical_carrier_cannot_be_assumed_copyable() {
    for body in ["A { x }", "(A, A) { (x, x) }", "Nat { 0 }"] {
        let source = format!("logic fn use_value<A: Logical>(x: A) -> {body}");
        let report = litmus::report(&source);
        assert_eq!(report.elaboration.len(), 1, "{source}");
        let error = &report.elaboration[0];
        assert_eq!(error.code, "P0300", "{}", error.rendered);
        assert!(error.message.contains("Copy evidence"));
        let valid = source.replace("A: Logical", "A: Logical + Copy");
        if let Some(error) = litmus::report(&valid).all().next() {
            panic!("{valid}: {}", error.rendered);
        }
    }
}

#[test]
fn charter_evidence_belongs_to_the_stake_parameter() {
    let valid = "use std::perm::Charter as Stake;
        logic fn unit<R: ?Discard + Stake>() -> R { R::empty() }";
    if let Some(error) = litmus::report(valid).all().next() {
        panic!("{}", error.rendered);
    }
    let bad = "use std::perm::Charter as Stake;
        logic fn dup<R: Stake, A: Logical>(a: A) -> (A, A) { (a, a) }";
    let report = litmus::report(bad);
    let first = report.all().next().expect("missing carrier diagnostic");
    assert_eq!(first.code, "P0300", "{}", first.rendered);
    assert!(first.message.contains("Copy evidence"));
}

#[test]
fn runtime_results_cannot_silently_use_a_logical_slot() {
    for source in [
        "fn bad(k: Lifetime) -> Lifetime { k }",
        "fn relay(k: Lifetime) -> Lifetime { k }
         fn through(k: Lifetime) -> Lifetime { relay(k) }",
    ] {
        let report = litmus::report(source);
        let first = report.all().next().expect("missing signature diagnostic");
        assert_eq!(first.code, "P0300", "{}", first.rendered);
        assert!(first.message.contains("standalone logical value"));
    }
    let valid = "logic fn relay(k: Lifetime) -> Lifetime { k }";
    if let Some(error) = litmus::report(valid).all().next() {
        panic!("{}", error.rendered);
    }
}

#[test]
fn logical_fields_supply_expected_types_before_core() {
    let decl = "use std::logical::Nat;
                #[derive(Logical, Copy)]
                struct Record { count: Nat }";
    for (params, init) in [("", "count: true"), ("count: bool", "count")] {
        let source = format!("{decl} logic fn wrong({params}) -> Record {{ Record {{ {init} }} }}");
        let report = litmus::report(&source);
        let errors: Vec<_> = report.all().collect();
        assert_eq!(errors.len(), 1, "{source}");
        assert_eq!(errors[0].code, "P0200", "{}", errors[0].rendered);
    }
    let source = format!("{decl} logic fn valid() -> Record {{ Record {{ count: 42 }} }}");
    if let Some(error) = litmus::report(&source).all().next() {
        panic!("{}", error.rendered);
    }
}

#[test]
fn permission_step_results_bind_the_evidence_for_the_returned_value() {
    let source = include_str!("../../elab/tests/deed-call-tuples.prvb");
    let report = litmus::report(source);
    if let Some(error) = report.all().next() {
        panic!("{}", error.rendered);
    }
    let returned = "(saved_asset, n, saved_deed, proof)\n}";
    for (original, replacement, code) in [
        (returned, "(saved_asset, 8, saved_deed, proof)\n}", "P0312"),
        (returned, "(asset, n, saved_deed, proof)\n}", "P0200"),
        ("(asset, 7, share, _)", "(asset, 8, share, _)", "P0312"),
    ] {
        let stale = source.replace(original, replacement);
        assert_ne!(stale, source);
        let report = litmus::report(&stale);
        let error = report.all().next().expect("stale result accepted");
        assert_eq!(error.code, code, "{}", error.rendered);
    }
}

/// `a === c` through one middle value (`logic.hole.fact`), each equation
/// read either way. The step does not chain: through two, only `linear`
/// proves it, and only for numbers.
#[test]
fn equality_goes_through_one_middle_value() {
    let abstract_type = |source: &str| {
        source
            .replace("fn chain", "fn chain<A: Logical + Copy>")
            .replace(": Nat", ": A")
    };
    for second in ["b === c", "c === b"] {
        let one = format!(
            "logic fn chain(a: Nat, b: Nat, c: Nat, ab: @(a === b), bc: @({second})) -> @(a === c) {{ _ }}"
        );
        let two = format!(
            "logic fn chain(a: Nat, b: Nat, c: Nat, d: Nat, ab: @(a === b), bc: @({second}), cd: @(c === d)) -> @(a === d) {{ _ }}"
        );
        for source in [&one, &abstract_type(&one), &two] {
            if let Some(error) = litmus::report(source).all().next() {
                panic!("{}", error.rendered);
            }
        }
        let report = litmus::report(&abstract_type(&two));
        let error = report.all().next().expect("a chain of three equations");
        assert_eq!(error.code, "P0312", "{}", error.rendered);
    }
}

/// `x === opaque(y)` does not make `opaque(y)` a known value of `x`, to be
/// put in its place: each goal would then need one middle value and not two.
#[test]
fn an_opaque_application_is_not_a_match_pattern() {
    for (facts, goal) in [
        (["a === opaque(b)", "opaque(b) === c", "c === d"], "a === d"),
        (["b === opaque(a)", "c === b", "d === c"], "d === opaque(a)"),
    ] {
        let [first, second, third] = facts;
        let source = format!(
            "logic fn opaque<A: Logical + Copy>(x: A) -> A {{ x }}
             logic fn chain<A: Logical + Copy>(a: A, b: A, c: A, d: A, h: @({first}), i: @({second}), j: @({third})) -> @({goal}) {{ _ }}"
        );
        let report = litmus::report(&source);
        let error = report
            .all()
            .next()
            .unwrap_or_else(|| panic!("accepted {source}"));
        assert_eq!(error.code, "P0312", "{}", error.rendered);
    }
}

#[test]
fn record_equality_supplies_corresponding_fields() {
    let source = r#"
        #[derive(Logical, Copy)]
        struct Pair { start: Nat, end: Nat }
        logic fn carry(a: Pair, b: Pair, same: @(a === b), h: @(b.start <= b.end))
            -> @(a.start <= a.end) { _ }
    "#;
    if let Some(error) = litmus::report(source).all().next() {
        panic!("{}", error.rendered);
    }
    let wrong = source.replace("a.start <= a.end", "a.end <= a.start");
    let report = litmus::report(&wrong);
    let error = report.all().next().expect("reversed the field comparison");
    assert_eq!(error.code, "P0312", "{}", error.rendered);
}

#[test]
fn runtime_deed_contracts_preserve_asset_and_stake() {
    let source = r#"
        use std::perm::{Asset, Charter, Share};
        fn relay<R: ?Discard + Charter, key: Asset<R>, other: Asset<R>, stake: R, different: R>(data: u32) -> u32
            needs(held: Share<R, key, stake>)
            gives(Share<R, key, stake>)
        { data }
    "#;
    if let Some(error) = litmus::report(source).all().next() {
        panic!("{}", error.rendered);
    }
    for wrong in ["other, stake", "key, different"] {
        let changed = source.replace(
            "gives(Share<R, key, stake>)",
            &format!("gives(Share<R, {wrong}>)"),
        );
        assert_ne!(changed, source);
        let report = litmus::report(&changed);
        let error = report
            .all()
            .next()
            .unwrap_or_else(|| panic!("accepted {changed}"));
        assert_eq!(error.code, "P0224", "{}", error.rendered);
    }
}

#[test]
fn runtime_calls_instantiate_the_callees_deed_indices() {
    let source = r#"
        use std::perm::{Asset, Charter, Share};
        fn relay<R: ?Discard + Charter, key: Asset<R>, stake: R>(data: u32) -> u32
            needs(held: Share<R, key, stake>)
            gives(Share<R, key, stake>)
        { data }

        fn forward<C: ?Discard + Charter, chosen: Asset<C>, other: Asset<C>, part: C, different: C>(data: u32) -> u32
            needs(first: Share<C, chosen, part>, second: Share<C, other, part>)
            gives(Share<C, chosen, part>, Share<C, other, part>)
        {
            let result # saved = relay<C, chosen, part>(data) # (first);
            let valid = Share::validate(&saved);
            result
        }
    "#;
    let call = "relay<C, chosen, part>(data) # (first)";
    assert!(source.contains(call));
    // The written generics fix the entry's type, and the lookup takes the
    // share of exactly that type (`fn.contract.find`), whichever it is.
    for valid in [
        source.to_string(),
        source.replace(call, "relay<C, chosen, part>(data)"),
        source.replace(call, "relay<C, other, part>(data)"),
    ] {
        if let Some(error) = litmus::report(&valid).all().next() {
            panic!("{}", error.rendered);
        }
    }
    // A passed share is an ordinary argument of the instantiated type.
    for (wrong, code) in [
        (
            source.replace(call, "relay<C, other, part>(data) # (first)"),
            "P0200",
        ),
        (
            source.replace(call, "relay<C, chosen, different>(data) # (first)"),
            "P0200",
        ),
        (
            source.replace(call, "relay<C, chosen, part>(data) # (second)"),
            "P0200",
        ),
        (
            source.replace(call, "relay<C, chosen, different>(data)"),
            "P0224",
        ),
    ] {
        assert_ne!(wrong, source);
        let report = litmus::report(&wrong);
        let error = report
            .all()
            .next()
            .unwrap_or_else(|| panic!("accepted {wrong}"));
        assert_eq!(error.code, code, "{}", error.rendered);
    }
}

#[test]
fn implicit_exclusive_loans_respect_binding_mutability_and_choice_order() {
    let source = include_str!("../../elab/tests/charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("../../elab/tests/deed-mutable-contract-reserved.prvb"),
    );
    let implicit = source.replace(" # { write: &mut later }", "");
    assert_ne!(implicit, source);
    // The shared argument takes later first. The immutable older
    // binding cannot then satisfy the exclusive requirement.
    let report = litmus::report(&implicit);
    let error = report
        .all()
        .next()
        .expect("borrowed an immutable share exclusively");
    assert_eq!(error.code, "P0224", "{}", error.rendered);
    for valid in [
        source,
        implicit.replace("(older, mut later)", "(mut older, mut later)"),
    ] {
        if let Some(error) = litmus::report(&valid).all().next() {
            panic!("{}", error.rendered);
        }
    }
}

#[test]
fn returned_permissions_are_only_implicit_in_their_binding_scope() {
    let source = include_str!("../../elab/tests/charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("../../elab/tests/deed-contract-unnamed.prvb"),
    );
    if let Some(error) = litmus::report(&source).all().next() {
        panic!("{}", error.rendered);
    }
    for binding in ["inner", "inner # returned"] {
        let nested = source.replace(
            "let value = relay<R, k, e>(data) # (held);",
            &format!("let value = {{ let {binding} = relay<R, k, e>(data) # (held); inner }};"),
        );
        assert_ne!(nested, source);
        let report = litmus::report(&nested);
        let error = report.all().next().expect("returned an out-of-scope share");
        assert_eq!(error.code, "P0224", "{}", error.rendered);
    }
}

#[test]
fn ordinary_permission_arguments_respect_order_indices_and_ownership() {
    let source = r#"
        use std::lifetime::{Alive, Lifetime};
        fn inspect<k: Lifetime>(permission: &Alive<k>) -> u32 { 42 }
        fn carry<k: Lifetime>(data: u32, permission: Alive<k>) -> u32 gives(Alive<k>) { data }
        fn relay<k: Lifetime>() -> u32 needs(own: Alive<k>) gives(Alive<k>) {
            carry(inspect(&own), own)
        }
    "#;
    if let Some(error) = litmus::report(source).all().next() {
        panic!("{}", error.rendered);
    }
    let call = "carry(inspect(&own), own)";
    let wrong_key = source
        .replace("relay<k: Lifetime>", "relay<k: Lifetime, other: Lifetime>")
        .replace("inspect(&own)", "inspect<other>(&own)");
    // Alive is an ordinary !Discard value now (RFC 0080): both copies go
    // back out, so only the second move of `own` is wrong.
    let duplicate = source
        .replace(
            "data: u32, permission: Alive<k>) -> u32 gives(Alive<k>)",
            "data: u32, second: Alive<k>, permission: Alive<k>) -> u32 gives(Alive<k>, Alive<k>)",
        )
        .replace(
            "needs(own: Alive<k>) gives(Alive<k>)",
            "needs(own: Alive<k>) gives(Alive<k>, Alive<k>)",
        )
        .replace(call, "carry(42, own, own)");
    let after_move = source.replace(call, "let out = carry(42, own); inspect(&own)");
    let reversed = source
        .replace(
            "data: u32, permission: Alive<k>",
            "permission: Alive<k>, data: u32",
        )
        .replace(call, "carry(own, inspect(&own))");
    // A moved Alive is a moved value (P0310, RFC 0080 D23), and the
    // reversed call moves `own` before it lends it.
    for (bad, code) in [
        (wrong_key, "P0200"),
        (duplicate, "P0310"),
        (after_move, "P0310"),
        (reversed, "P0310"),
    ] {
        assert_ne!(bad, source);
        let report = litmus::report(&bad);
        let error = report
            .all()
            .next()
            .unwrap_or_else(|| panic!("accepted {bad}"));
        assert_eq!(error.code, code, "{}", error.rendered);
    }
}

#[test]
fn ordinary_alive_inputs_are_linear_and_cannot_be_duplicated_by_packing() {
    let header = r#"
        use std::lifetime::{Lifetime, Alive};
        #[derive(!Discard)]
        struct Holder<k: Lifetime> { alive: Alive<k> }
    "#;
    for (body, code) in [
        ("fn lose<k: Lifetime>(own: Alive<k>) -> u32 { 42 }", "P0311"),
        (
            "fn leak<k: Lifetime>(own: &Alive<k>) -> u32 gives(Alive<k>) { 42 }",
            "P0224",
        ),
        (
            "fn pack<k: Lifetime>(alive: Alive<k>) -> Holder<k> gives(Alive<k>) { Holder { alive } }",
            "P0224",
        ),
    ] {
        let source = format!("{header}{body}");
        let report = litmus::report(&source);
        let error = report
            .all()
            .next()
            .unwrap_or_else(|| panic!("accepted {source}"));
        assert_eq!(error.code, code, "{}", error.rendered);
    }
}

#[test]
fn returned_deeds_check_the_written_binding_on_runtime_and_erased_calls() {
    let runtime = include_str!("../../elab/tests/charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("../../elab/tests/deed-runtime-return.prvb"),
    );
    // The erased twin of `send` (`fn.erase`): a share is a run-time value
    // now, so a logic fn cannot take one (RFC 0080 D22).
    let erased = runtime
        .replace("fn send<", "#[attr(Erase)] fn send<")
        .replace("v: &mut u32, ", "")
        .replace("v = 42;", "")
        .replace("&mut answer, ", "");
    for source in [runtime, erased] {
        // The stake is a logical local, not an expression (RFC 0080 D20).
        let annotated = source.replace(
            "let next =",
            "let (other, extra) = Share::create(Piece::empty(), Piece::valid_empty());
    let e1: Piece = Piece::empty();
    let next: Share<Piece, key, e1> =",
        );
        assert_ne!(annotated, source);
        if let Some(error) = litmus::report(&annotated).all().next() {
            panic!("{}", error.rendered);
        }
        // A share at another asset is another type; the moved share is gone.
        for (bad, code) in [
            (
                annotated.replace("next: Share<Piece, key,", "next: Share<Piece, other,"),
                "P0200",
            ),
            (source.replace("validate(&next)", "validate(&own)"), "P0310"),
        ] {
            assert_ne!(bad, source);
            let report = litmus::report(&bad);
            let error = report
                .all()
                .next()
                .unwrap_or_else(|| panic!("accepted {bad}"));
            assert_eq!(error.code, code, "{}", error.rendered);
        }
    }
}

#[test]
fn an_owned_permission_result_moves_the_named_token() {
    let header = "use std::lifetime::{Alive, Lifetime};";
    let choose = "fn choose<k: Lifetime>(flag: bool, token: Alive<k>) -> Alive<k> {
        if flag { return token; }
        token
    }";
    if let Some(error) = litmus::report(&format!("{header}{choose}")).all().next() {
        panic!("{}", error.rendered);
    }
    let paired =
        "fn paired<k: Lifetime>(token: Alive<k>, other: Alive<k>) -> Alive<k> gives(Alive<k>) {
        let next = choose(true, token);
        next
    }";
    let valid = format!("{header}{choose}{paired}");
    if let Some(error) = litmus::report(&valid).all().next() {
        panic!("{}", error.rendered);
    }
    // The two remaining tokens have the right type. Neither may
    // silently replace the moved token named by the return expression.
    // `next` and `other` both go out through `gives`, so only the moved
    // `token` is wrong (Alive is !Discard: neither may be dropped).
    let stale = paired
        .replace("        next", "        token")
        .replace("gives(Alive<k>)", "gives(Alive<k>, Alive<k>)");
    assert_ne!(paired, stale);
    // A moved token is a moved value (P0310, RFC 0080 D23), and a
    // borrowed one cannot be moved out.
    for (body, code) in [
        (stale.as_str(), "P0310"),
        (
            "fn leak<k: Lifetime>(token: &Alive<k>) -> Alive<k> { token }",
            "P0308",
        ),
        (
            "fn swap<k: Lifetime, j: Lifetime>(token: Alive<k>) -> Alive<j> { token }",
            "P0200",
        ),
        (
            "fn duplicate<k: Lifetime>(token: Alive<k>) -> Alive<k> gives(Alive<k>) {
            let first = choose(true, token);
            let second = choose(false, token);
            second
        }",
            "P0310",
        ),
        (
            "fn lose<k: Lifetime>(token: Alive<k>) -> u32 {
            let left = choose(true, token);
            7
        }",
            "P0311",
        ),
    ] {
        let source = format!("{header}{choose}{body}");
        let report = litmus::report(&source);
        let error = report
            .all()
            .next()
            .unwrap_or_else(|| panic!("accepted {source}"));
        assert_eq!(error.code, code, "{}", error.rendered);
    }
}

fn frozen_source(id: &str) -> String {
    let path = format!("{}/tests/frozen/{id}.prvb", env!("CARGO_MANIFEST_DIR"));
    let source = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"));
    proverb_testkit::archived::rewrite_proofs_after_by(&source)
}

fn expect_source_error(source: &str, code: &str) {
    let report = litmus::report(source);
    let error = report
        .all()
        .next()
        .unwrap_or_else(|| panic!("accepted {source}"));
    assert_eq!(error.code, code, "{}", error.rendered);
}

#[test]
fn a_returned_proof_depends_on_the_actual_data() {
    let source = include_str!("../../elab/tests/dependent-result.prvb");
    if let Some(error) = litmus::report(source).all().next() {
        panic!("{}", error.rendered);
    }
    expect_source_error(&source.replace("(42, prove!", "(41, prove!"), "P0312");
    expect_source_error(&source.replace("use_it(answer,", "use_it(41,"), "P0200");
}

#[test]
fn parentheses_preserve_written_propositions() {
    for proof in ["@p", "(@p)", "((@p))"] {
        let source =
            format!("logic fn test(p: Prop, h: {proof}) -> {proof} {{ let a: {proof} = h; a }}");
        if let Some(error) = litmus::report(&source).all().next() {
            panic!("{}", error.rendered);
        }
        expect_source_error(
            &format!("logic fn test(p: Prop, q: Prop, h: @q) -> @q {{ let a: {proof} = h; a }}"),
            "P0200",
        );
        expect_source_error(
            &format!("logic fn test(p: Prop, q: Prop, h: {proof}) -> @q {{ h }}"),
            "P0312",
        );
    }
}

#[test]
fn grouped_proof_fields_and_requirements_still_need_evidence() {
    for proof in ["@(x === 0)", "((@(x === 0)))"] {
        for source in [
            format!("fn test(x:u32) needs({proof}) {{}} fn main() {{ test(1); }}"),
            format!(
                "struct S {{ x: u32, ok: {proof} }} fn main() {{ let _ = S {{ x: 1, ok: _ }}; }}"
            ),
        ] {
            expect_source_error(&source, "P0312");
            let valid = source.replace("test(1)", "test(0)").replace("x: 1", "x: 0");
            if let Some(error) = litmus::report(&valid).all().next() {
                panic!("{}", error.rendered);
            }
        }
    }
}

#[test]
fn a_tuple_annotation_cannot_replace_the_returned_proposition() {
    let source = include_str!("../../elab/tests/proof-first-result.prvb");
    let annotated = source.replace(
        "let (proof, answer) =",
        "let (proof, answer): (@(0 === 0), u32) =",
    );
    assert_ne!(source, annotated);
    if let Some(error) = litmus::report(&annotated).all().next() {
        panic!("{}", error.rendered);
    }
    expect_source_error(
        &annotated.replace("@(0 === 0), u32", "@(0 === 1), u32"),
        "P0200",
    );
}

#[test]
fn shared_deed_fields_keep_their_owners_and_indices() {
    let source = include_str!("../../elab/tests/charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("../../elab/tests/borrowed-deed-field.prvb"),
    );
    let (prefix, _) = source.split_once("fn inspect<").unwrap();
    let paired = format!(
        r#"{prefix}
#[attr(Erase)] fn same<R: ?Discard + Charter, k: Asset<R>, s: R>(
    first: &Share<R, k, s>, second: &Share<R, k, s>
) -> @(R::valid(s)) {{
    Share::validate(&first)
}}

fn inspect<R: ?Discard + Charter>(record: &Wrapped<R>, other: &Wrapped<R>) -> u32 {{
    let held = &record.owned;
    let good = same(&held, &record.owned);
    record.value
}}
"#
    );
    for good in [&source, &paired] {
        if let Some(error) = litmus::report(good).all().next() {
            panic!("{}", error.rendered);
        }
    }
    for (bad, code) in [
        (
            paired.replace("same(&held, &record.owned)", "same(&held, &other.owned)"),
            "P0200",
        ),
        (
            // moving the share out of a `&` record
            paired.replace("let held = &record.owned;", "let held = record.owned;"),
            "P0308",
        ),
        (
            paired.replace("let held = &record.owned;", "let held = &mut record.owned;"),
            "P0210",
        ),
        (
            // a fresh share is at another asset than the record's
            paired
                .replace(
                    "let held = &record.owned;",
                    "let e: R = R::empty();
    let (other_key, extra) = Share::create(e, R::valid_empty());
    let held = &record.owned;",
                )
                .replace("same(&held, &record.owned)", "same(&held, &extra)"),
            "P0200",
        ),
        (
            source
                .replace(
                    "let extracted = inspect_across_regions",
                    "let loan = &wrapped.owned; let extracted = inspect_across_regions",
                )
                .replace(
                    "if observed == extracted",
                    "let proof = Share::validate(&loan); if observed == extracted",
                ),
            "P0307",
        ),
        (source.replace("needs(&Abort)", ""), "P0224"),
        (source.replace("needs(Abort)", ""), "P0224"),
    ] {
        expect_source_error(&bad, code);
    }
}

#[test]
fn assertions_with_abort_preserve_their_lexical_proof_scope() {
    // 356c8d and fe97e0 with explicit authority, plus controls where
    // the assertion is inside the block or loop being exited.
    for (body, valid) in [
        ("assert(c); { prove(c); }; prove(c);", true),
        ("{ assert(c); }; prove(c);", false),
        (
            "assert(c); loop { if c { break; } else { continue; } } prove(c);",
            true,
        ),
        ("loop { assert(c); break; } prove(c);", false),
    ] {
        let source = format!(
            "use std::perm::Abort;
            fn keep(n:u32)->(r:u32) gives(@(r === n)) {{ n }}
            fn f(n:u32,c:bool) needs(&Abort) {{ {body} }}"
        );
        if valid {
            if let Some(error) = litmus::report(&source).all().next() {
                panic!("{}", error.rendered);
            }
            expect_source_error(&source.replace("needs(&Abort)", ""), "P0224");
        } else {
            expect_source_error(&source, "P0312");
        }
    }
}

#[test]
fn an_erased_call_can_supply_the_owned_return_directly() {
    let source = "use std::lifetime::{Alive, Lifetime};
        #[attr(Erase)] fn relay<k: Lifetime>(own: Alive<k>) -> Alive<k> { own }
        fn terminal<k: Lifetime>(own: Alive<k>, flag: bool) -> Alive<k> {
            return match flag {
                true => relay(own),
                false => relay(own)
            };
        }";
    let paired = source
        .replace(
            "own: Alive<k>, flag",
            "own: Alive<k>, other: Alive<k>, flag",
        )
        .replace(
            "flag: bool) -> Alive<k> {",
            "flag: bool) -> Alive<k> gives(Alive<k>) {",
        );
    for good in [source, &paired] {
        if let Some(error) = litmus::report(good).all().next() {
            panic!("{}", error.rendered);
        }
    }
    // Alive is an ordinary !Discard value (RFC 0080): a borrowed one
    // cannot be moved out, and a moved one is gone (P0310, D23).
    for (bad, code) in [
        (
            source.replace("own: Alive<k>, flag", "own: &Alive<k>, flag"),
            "P0308",
        ),
        // `first` goes out through `gives`, so only the second use of
        // `own` is wrong (Alive is !Discard: `first` may not be dropped).
        (
            source
                .replace(
                    "flag: bool) -> Alive<k> {",
                    "flag: bool) -> Alive<k> gives(Alive<k>) {",
                )
                .replace(
                    "return match flag",
                    "let first = relay(own); return match flag",
                ),
            "P0310",
        ),
    ] {
        assert_ne!(bad, source);
        expect_source_error(&bad, code);
    }
    expect_source_error(
        &source
            .replace(
                "terminal<k: Lifetime>",
                "terminal<k: Lifetime, j: Lifetime>",
            )
            .replace("flag: bool) -> Alive<k>", "flag: bool) -> Alive<j>"),
        "P0200",
    );
}

#[test]
fn binding_a_proof_field_keeps_its_record_identity() {
    let source = "struct Witness { x: u32, h: @(x === 42) }
        fn check(w: &Witness, other: &Witness) -> @(w.x === 42) {
            let fact = w.h;
            _
        }";
    let escaped = source.replace("let fact = w.h;", "{ let fact = w.h; };");
    expect_source_error(&escaped, "P0312");
    let annotated = source.replace("let fact =", "let fact: @(w.x === 42) =");
    expect_accepted(&annotated);
    let wrong = annotated.replace("= w.h;", "= other.h;");
    expect_source_error(&wrong, "P0200");
    let known = wrong.replace("let fact:", "let correct = w.h; let fact:");
    expect_source_error(&known, "P0200");
    let hidden = annotated
        .replace("let fact:", "{ let fact:")
        .replace("= w.h;", "= w.h; };");
    expect_source_error(&hidden, "P0312");
    expect_accepted(source);
    expect_source_error(&source.replace("fact = w.h", "fact = other.h"), "P0312");
}

#[test]
fn shared_deed_validity_uses_explicit_record_equality() {
    let source = "use std::perm::{Asset, Charter, Share};
        use std::proof::Goal;
        #[derive(Phantom, !Discard)]
        struct Right<R: ?Discard + Charter> {
            asset: Asset<R>,
            e: R, et: @(e === R::empty()), owned: Share<R, asset, e>,
        }
        #[attr(Erase)] fn certify<R: ?Discard + Charter>(right: &Right<R>) -> @(R::valid(R::empty())) {
            let eq = right.et;
            let valid = Share::validate(&right.owned);
            prove!(_) by |g: Goal| g.search(names!())
        }";
    let implicit = source.replace("let eq = right.et;", "");
    expect_source_error(&implicit, "P0312");
    let missing = source.replace("let valid = Share::validate(&right.owned);", "");
    expect_source_error(&missing, "P0312");
    expect_accepted(source);
}

#[test]
fn erased_charter_relay_must_reborrow_a_linear_record() {
    let source = "use std::perm::{Asset, Charter, Share};
        #[derive(Phantom, !Discard)]
        struct Right<R: ?Discard + Charter> {
            asset: Asset<R>,
            e: R, et: @(e === R::empty()), owned: Share<R, asset, e>,
        }
        #[attr(Erase)] fn certify<R: ?Discard + Charter>(right: &Right<R>) {
            let proof = Share::validate(&right.owned);
        }
        #[attr(Erase)] fn relay<R: ?Discard + Charter>(right: &Right<R>) {
            certify<R>(&right)
        }";
    expect_accepted(source);
    expect_source_error(
        &source.replace("certify<R>(&right)", "certify<R>(right)"),
        "P0202",
    );
}

#[test]
fn shared_tuple_groups_preserve_entry_boundaries() {
    let source = "use std::lifetime::{Alive, Lifetime};
        fn pair<k: Lifetime, j: Lifetime>() needs(&(Alive<k>, (Alive<j>, ()))) {}
        fn relay<k: Lifetime, j: Lifetime>() needs(group: &(Alive<k>, (Alive<j>, ()))) {
            pair<k, j>() #(&group);
            pair<k, j>();
        }
        fn gather<k: Lifetime>() needs(&Alive<k>) { pair<k, k>(); }";
    expect_accepted(source);
    expect_accepted(include_str!(
        "../../../../litmus/perm-record/shared-permission-tuples-erase.accept.prvb"
    ));
}

#[test]
fn shared_tuple_groups_stop_at_generic_parameters() {
    expect_accepted(
        "use std::perm::Fungible;
        impl Fungible for ((), ()) {
            fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ }
        }
        fn take_group<T: Fungible>() needs(&(T, ())) {}
        fn caller() needs(x: &(((), ()), ())) { take_group<((), ())>() #(&x); }",
    );
}

#[test]
fn shared_tuple_entries_borrow_components_without_consuming_them() {
    let source = "use std::lifetime::{Alive, Lifetime};
        fn pair<k: Lifetime, j: Lifetime>() needs(&(Alive<k>, (), Alive<j>)) {}
        fn gather<k: Lifetime, j: Lifetime>() needs(&Alive<k>) {
            pair<k, k>();
            pair<k, k>();
        }";
    expect_accepted(source);
    expect_source_error(&source.replace("pair<k, k>();", "pair<k, j>();"), "P0224");
    expect_source_error(&source.replace("needs(&(", "needs(&mut ("), "P0224");
}

#[test]
fn shared_tuple_lookup_compares_each_nested_lifetime_index() {
    let source = "use std::lifetime::{Alive, Lifetime};
        fn pair<k: Lifetime, j: Lifetime>() needs(&(Alive<k>, (Alive<j>, ()))) {}
        fn gather<k: Lifetime, j: Lifetime, h: Lifetime>() needs(&(Alive<k>, (Alive<j>, ()))) {
            pair<k, j>();
        }";
    expect_accepted(source);
    expect_source_error(&source.replace("pair<k, j>();", "pair<k, h>();"), "P0224");
    expect_source_error(&source.replace(", ()", ", u32"), "P0266");
}

#[test]
fn unit_permission_steps_work_as_statements_and_tail_expressions() {
    // 7f29c8, with Abort borrowed explicitly by the helper and caller.
    let source = include_str!("../../elab/tests/permission-match-arms.prvb");
    let statement = source.replace("=> inspect(&own),", "=> { inspect(&own); },");
    assert_ne!(statement, source);
    for good in [source, &statement] {
        if let Some(error) = litmus::report(good).all().next() {
            panic!("{}", error.rendered);
        }
    }
    expect_source_error(&source.replace("needs(&Abort)", ""), "P0224");
    let prefix = "use std::lifetime::{Alive, Lifetime};
        #[attr(Erase)] fn inspect<k: Lifetime>(own: &Alive<k>) {}";
    let tail = "fn inspect_again<k: Lifetime>(own: &Alive<k>) { inspect(&own) }";
    if let Some(error) = litmus::report(&format!("{prefix}{tail}")).all().next() {
        panic!("{}", error.rendered);
    }
}

#[test]
fn associated_values_can_only_be_abandoned_with_discard() {
    let linear = include_str!("../../../../litmus/gen-assoc/linear-item-declared.accept.prvb");
    let (decl, _) = linear.split_once("impl Mint").unwrap();
    let decl = format!("{decl}struct Wrap<T: ?Discard> {{ x: T }}\n");
    let default = decl.replace("type Out: ?Discard", "type Out");
    assert_ne!(decl, default);
    for (result, body) in [
        ("", "let x = b.make();"),
        ("", "let pair = (b.make(), false);"),
        ("", "let wrapped = Wrap { x: b.make() };"),
        ("-> B::Out", "let mut x = b.make(); x = b.make(); return x;"),
    ] {
        let check = format!("fn check<B: Mint>(b: &B) {result} {{ {body} }}");
        if let Some(error) = litmus::report(&format!("{default}{check}")).all().next() {
            panic!("{}", error.rendered);
        }
        expect_source_error(&format!("{decl}{check}"), "P0311");
    }
    let transfer = "fn transfer<B: Mint>(b: &B) -> B::Out { let x = b.make(); return x; }";
    if let Some(error) = litmus::report(&format!("{linear}{transfer}")).all().next() {
        panic!("{}", error.rendered);
    }
}

#[test]
fn projected_arguments_require_the_declared_bound_at_its_arguments() {
    let source = r#"
trait Read<A> { fn read(&self) -> u32; }
trait Factory<A> { type Out: Read<A>; fn make() -> Self::Out; }
fn need<T: Read<u32>>(value: &T) -> u32 { value.read() }
fn use_out<F: Factory<u32>>() -> u32 { let value = F::make(); need(&value) }
"#;
    if let Some(error) = litmus::report(source).all().next() {
        panic!("{}", error.rendered);
    }
    for invalid in [
        source.replace("Factory<u32>", "Factory<bool>"),
        source.replace("type Out: Read<A>", "type Out"),
        format!(
            "{source}impl Factory<u32> for () {{ type Out = bool; fn make() -> bool {{ true }} }}"
        ),
    ] {
        expect_source_error(&invalid, "P0225");
    }
}

#[test]
fn structural_permission_bounds_require_the_language_item() {
    let source = r#"
use std::perm::{Abort, Fungible};
trait Provider { type Token: ?Discard + Fungible; }
impl Provider for bool { type Token = Abort; }
"#;
    if let Some(error) = litmus::report(source).all().next() {
        panic!("{}", error.rendered);
    }
    expect_source_error(&source.replace("= Abort;", "= u32;"), "P0225");
    let unrelated = source.replace(
        "use std::perm::{Abort, Fungible};",
        "use std::perm::Abort; trait Fungible {}",
    );
    expect_source_error(&unrelated, "P0225");
}

#[test]
fn named_logical_functions_must_match_the_arrow_without_hidden_obligations() {
    let program = |item: &str| {
        format!(
            r#"
logic fn apply(f: Nat -> Nat, n: Nat) -> Nat {{ f(n) }}
{item}
logic fn invoke(n: Nat) -> Nat {{ apply(ident, n) }}
"#
        )
    };
    for item in [
        "logic fn ident(n: Nat) -> Nat { n }",
        "logic fn ident<A: Logical + Copy>(n: A) -> A { n }",
    ] {
        if let Some(error) = litmus::report(&program(item)).all().next() {
            panic!("{}", error.rendered);
        }
    }
    for item in [
        "fn ident(n: u32) -> u32 { n }",
        "logic fn ident(n: Nat) -> bool { true }",
        "logic fn ident(n: Nat) -> Nat needs(h: @(n === n)) { n }",
    ] {
        expect_source_error(&program(item), "P0200");
    }
    expect_source_error(
        &program("").replace("apply(ident,", "apply(invoke,"),
        "P0200",
    );
}

#[test]
fn an_immediately_returned_branch_result_checks_every_edge() {
    let source = r#"
fn identity(n: u32, c: bool) -> (r: u32) gives(@(r === n)) {
    let answer = if c { n } else { n };
    answer
}
"#;
    if let Some(error) = litmus::report(source).all().next() {
        panic!("{}", error.rendered);
    }
    expect_source_error(&source.replace("else { n }", "else { 7 }"), "P0312");
    let changed = source
        .replace("let answer", "let mut answer")
        .replace(";\n    answer", ";\n    answer = 7; answer");
    expect_source_error(&changed, "P0312");
}

#[test]
fn logical_arguments_still_require_their_other_bounds() {
    let definitions = r#"
trait Need {}
logic fn apply(f: Nat -> Nat, n: Nat) -> Nat { f(n) }
logic fn ident<A: Logical + Copy + Need>(n: A) -> A { n }
"#;
    for value in ["apply(ident, n)", "ident(n)"] {
        let source = format!("{definitions}logic fn invoke(n: Nat) -> Nat {{ {value} }}");
        expect_source_error(&source, "P0225");
        let valid = format!("{source} impl Need for Nat {{}}");
        if let Some(error) = litmus::report(&valid).all().next() {
            panic!("{}", error.rendered);
        }
    }
}

#[test]
fn named_logical_functions_preserve_argument_order_through_a_local() {
    let source = r#"
logic fn apply(f: Nat -> bool -> Nat, n: Nat) -> Nat { f(n, true) }
logic fn first(n: Nat, flag: bool) -> Nat { n }
logic fn invoke(n: Nat) -> Nat {
    let f: Nat -> bool -> Nat = first;
    apply(f, n)
}
"#;
    if let Some(error) = litmus::report(source).all().next() {
        panic!("{}", error.rendered);
    }
    expect_source_error(
        &source.replace("first(n: Nat, flag: bool)", "first(flag: bool, n: Nat)"),
        "P0200",
    );
}

#[test]
fn result_joins_transport_only_the_written_postcondition() {
    for (id, expected) in [
        ("58167b74ff1f564742ac", "n"),
        ("787ff3d19f238685faf8", "model(n)"),
    ] {
        let source = frozen_source(id);
        if let Some(error) = litmus::report(&source).all().next() {
            panic!("{id}: {}", error.rendered);
        }
        // Each branch must prove the result. The fact every branch's
        // result carries is known after the join too (owner decision 6,
        // M1-500), so a separate proof in the continuation succeeds; a
        // claim no branch established is not.
        let wrong = source.replace("else { keep(n) }", "else { keep(7) }");
        let prove = format!("; prove(answer === {expected}); answer }}");
        let outside = source.replace("; answer }", &prove);
        assert_ne!(source, outside);
        if let Some(error) = litmus::report(&outside).all().next() {
            panic!("{id} with a proof after the join: {}", error.rendered);
        }
        let unfounded = source.replace("; answer }", "; prove(answer === 7); answer }");
        for invalid in [wrong, unfounded] {
            assert_ne!(source, invalid);
            expect_source_error(&invalid, "P0312");
        }
    }
}

/// A case arm's fact about the matched value (`core.check.case`) meets the
/// source's facts, which observe its model: a known variant refutes every
/// other arm, whether the variant was required, assigned or written out.
/// An arm the facts do not refute still needs its proof (M1-200).
#[test]
fn a_known_variant_refutes_the_other_arms() {
    let decl = "enum Slot<T> { Empty, Full(T) }\n";
    let refuted = [
        "fn f(p: Slot<u32>) -> u32 needs(@(p === Slot::Full(3))) { match p { Slot::Full(v) => v, Slot::Empty => unreachable(_) } }",
        "fn f(p: Slot<u32>) -> u32 needs(@(match p { Slot::Full(_) => true, Slot::Empty => false })) { match p { Slot::Full(v) => v, Slot::Empty => unreachable(_) } }",
        "fn f(n: u32) -> u32 { let p = Slot::Full(n); match p { Slot::Full(v) => v, Slot::Empty => unreachable(_) } }",
        "fn f<T>(p: &mut Slot<T>, n: T) { p = Slot::Full(n); match &mut p { Slot::Full(_) => {}, Slot::Empty => unreachable(_) } }",
    ];
    for body in refuted {
        let source = format!("{decl}{body}");
        if let Some(error) = litmus::report(&source).all().next() {
            panic!("{source}\n{}", error.rendered);
        }
    }
    let open = [
        "fn f(p: Slot<u32>) -> u32 { match p { Slot::Full(v) => v, Slot::Empty => unreachable(_) } }",
        "fn f(p: Slot<u32>) -> u32 needs(@(p === Slot::Empty)) { match p { Slot::Full(v) => v, Slot::Empty => unreachable(_) } }",
        "fn f(p: Slot<u32>) -> u32 needs(@(match p { Slot::Full(_) => false, Slot::Empty => true })) { match p { Slot::Full(v) => v, Slot::Empty => unreachable(_) } }",
    ];
    for body in open {
        let source = format!("{decl}{body}");
        let report = litmus::report(&source);
        let error = report
            .all()
            .next()
            .unwrap_or_else(|| panic!("accepted {source}"));
        assert_eq!(error.code, "P0312", "{}", error.rendered);
    }
}

/// A match by value on a linear enum moves nothing until an arm wins: a
/// failed guard, or an arm that binds a part another arm tests inside,
/// leaves the value whole for the next arm, and the winning arm moves
/// the tested payload. A guarded arm that leaves its binding unconsumed
/// still discards a linear value (M1-201).
#[test]
fn a_linear_match_moves_only_at_the_winning_arm() {
    let decl = "#[derive(!Discard)]\nstruct Ticket { seat: u32 }\n\
        #[derive(!Discard)]\nenum D { Mail(Ticket), Desk(Ticket) }\n\
        enum Delivery<T: ?Discard> { Mail(T), Desk(T) }\n\
        enum Envelope<T: ?Discard> { Item(Delivery<T>) }\n\
        fn eat(t: Ticket) -> u32 { let Ticket { seat } = t; seat }\n\
        fn unpack<T: ?Discard>(d: Delivery<T>) -> T { match d { Delivery::Mail(t) => t, Delivery::Desk(t) => t } }\n\
        fn inspect<T: ?Discard>(t: &T, take: bool) -> bool { take }\n";
    let accepted = [
        // a guard that fails passes the whole value to the next arm
        "fn f(d: D, take: bool) -> u32 { match d { D::Mail(t) if take => eat(t), D::Mail(t) => eat(t), D::Desk(t) => eat(t) } }",
        "fn f(d: D, take: bool) -> u32 { match d { D::Desk(t) => eat(t), D::Mail(t) if take => eat(t), D::Mail(t) => eat(t) } }",
        // ... including to a wildcard arm that takes it whole
        "fn f<T: ?Discard>(d: Delivery<T>, take: bool) -> T { match d { Delivery::Mail(t) if inspect(&t, take) => t, _ => unpack(d) } }",
        // an arm binds a part that another arm tests inside
        "fn f<T: ?Discard>(e: Envelope<T>) -> T { match e { Envelope::Item(Delivery::Mail(t)) => t, Envelope::Item(rest) => unpack(rest) } }",
        // nested patterns that bind only at the leaves move each level
        "fn f(e: Envelope<Ticket>) -> u32 { match { e } { Envelope::Item(Delivery::Mail(t)) => eat(t), Envelope::Item(Delivery::Desk(t)) => eat(t) } }",
    ];
    for body in accepted {
        let source = format!("{decl}{body}");
        if let Some(error) = litmus::report(&source).all().next() {
            panic!("{source}\n{}", error.rendered);
        }
    }
    let discarded = [
        "fn f(d: D, take: bool) -> u32 { match d { D::Mail(t) if take => 1, D::Mail(t) => eat(t), D::Desk(t) => eat(t) } }",
        "fn f(d: D, take: bool) -> u32 { match d { D::Mail(t) if take => eat(t), _ => 0 } }",
    ];
    for body in discarded {
        let source = format!("{decl}{body}");
        let report = litmus::report(&source);
        let error = report
            .all()
            .next()
            .unwrap_or_else(|| panic!("accepted {source}"));
        assert_eq!(error.code, "P0311", "{}", error.rendered);
    }
    // a guard that consumes its binding would leave nothing for the next arm
    let source = format!(
        "{decl}fn yes(t: Ticket) -> bool {{ let Ticket {{ seat }} = t; true }}\n\
         fn f(d: D) -> u32 {{ match d {{ D::Mail(t) if yes(t) => 1, D::Mail(t) => eat(t), D::Desk(t) => eat(t) }} }}"
    );
    assert!(
        litmus::report(&source).all().next().is_some(),
        "accepted {source}"
    );
}

/// After `while a || b` the code knows `!(a || b)`, one fact about the whole
/// condition (`logic.facts.loop-exit`, RFC 0155). Two of the frozen programs
/// prove just that. The others claim what follows from it, such as
/// `a === false || b === false` after `while a && b`, which nothing searches
/// for, so they are written with a `gives` and explicit exits.
#[test]
fn compound_loop_conditions_migrate_to_written_exits() {
    for id in [
        "530d4047aed87cc709cc",
        "8e7c2137325fbf95c3b8",
        "8d3fcfea84bcccd2ab18",
        "2beed351135dd251c495",
    ] {
        expect_source_error(&frozen_source(id), "P0312");
    }
    for id in ["f07260c59448f46c5f49", "c732149d9e749d46d09c"] {
        if let Some(error) = litmus::report(&frozen_source(id)).all().next() {
            panic!("{id}: {}", error.rendered);
        }
    }
    let migrated = [
        // 530d40, and `both` in 2beed3
        "fn f(a:bool,b:bool)->bool { let mut a=a; loop gives(@(a === false || b === false)) { if a { if b { a=false; } else { break; } } else { break; } } prove(a === false || b === false); a }",
        // f07260, and `either` in 2beed3
        "fn f(a:bool,b:bool)->bool { let mut a=a; let mut b=b; loop gives(@(a === false && b === false)) { if a { a=false; b=false; } else { if b { a=false; b=false; } else { break; } } } prove(a === false && b === false); a }",
        // 8e7c21, and `mixed` in 2beed3
        "fn f(a:bool,n:u32)->bool { let mut a=a; loop gives(@(a === false || 7 <= n)) { if a { if n < 7 { a=false; } else { break; } } else { break; } } prove(a === false || 7 <= n); a }",
        // c73214
        "fn f(a:bool,b:bool)->bool { let mut a=a; loop gives(@(a === true || b === true)) { if a { break; } else { if b { break; } else { a=true; } } } prove(a === true || b === true); a }",
        // 8d3fcf
        "fn f(a:bool,b:bool,c:bool)->bool { let mut a=a; let mut c=c; loop gives(@((a === false || b === false) && c === false)) { if c { a=false; c=false; } else { if a { if b { a=false; } else { break; } } else { break; } } } prove((a === false || b === false) && c === false); a }",
    ];
    for source in migrated {
        if let Some(error) = litmus::report(source).all().next() {
            panic!("{source}: {}", error.rendered);
        }
    }
    // A written exit fact is checked at every exit: claiming more than an
    // exit knows fails.
    let stronger = migrated[0].replace(
        "gives(@(a === false || b === false))",
        "gives(@(a === false && b === false))",
    );
    assert_ne!(stronger, migrated[0]);
    expect_source_error(&stronger, "P0312");
}

/// Every run-time condition tells its branches what it came to there, and no
/// more (`logic.facts.flow`): not which operand of an `||` held, nothing of a
/// place assigned since, and nothing after a loop that a `break` leaves.
#[test]
fn a_condition_tells_its_branches_only_what_it_came_to() {
    for (source, code) in [
        (
            "fn f(a: u32, b: u32) { let mut a = a; let mut b = b; while a > 3 || b > 3 { prove!(a > 3); a = 0; b = 0; } }",
            "P0312",
        ),
        (
            "fn f(a: u32, b: u32) { let mut a = a; while a > 3 && b > 3 { a = 0; prove!(a > 3); } }",
            "P0312",
        ),
        (
            "fn f(a: u32, b: u32) { let mut a = a; while h: a > 3 && b > 3 { a = 0; prove!(a > 3 && b > 3) by h; } }",
            "P0200",
        ),
        (
            "fn f(a: u32, b: u32) { let mut b = b; while a > 3 && b > 3 { b = 0; if a == 9 { continue; } prove!(b > 3); } }",
            "P0312",
        ),
        (
            "fn f(a: u32, b: u32) { let mut a = a; while h: a > 3 && b > 3 { a -= 1; } else { prove!(a <= 3); } }",
            "P0312",
        ),
        (
            "fn f(a: u32, b: u32) { let mut a = a; while h: a > 3 && b > 3 { if a == 9 { break; } a -= 1; } prove!(!(a > 3 && b > 3)); }",
            "P0312",
        ),
        (
            "fn f(a: u32) { let mut a = a; while a > 3 { if a == 9 { break; } a -= 1; } prove!(a <= 3); }",
            "P0312",
        ),
        (
            "fn f(a: u32, b: u32) -> (r: u32) gives(@(r === 0 ==> a <= 3)) { if a > 3 && b > 3 { 1 } else { 0 } }",
            "P0312",
        ),
        ("fn f(a: u32) { if !(a > 3) { prove!(a > 3); } }", "P0312"),
        (
            "fn f(a: u32) { if h: a > 3 { } else { prove!(a > 3) by h; } }",
            "P0200",
        ),
        (
            "fn f(o: Option<u32>, n: u32) { match o { Some(k) if k < n => {}, Some(k) => { prove!(k < n); }, None => {} } }",
            "P0312",
        ),
    ] {
        expect_source_error(source, code);
    }
    for source in [
        "fn f(a: u32, b: u32) -> (r: u32) gives(@(r === 1 ==> a > 3 && b > 3), @(r === 0 ==> !(a > 3 && b > 3))) { if a > 3 && b > 3 { 1 } else { 0 } }",
        "fn f(a: u32, b: u32, c: u32) -> u32 { if (a > 3 || b > 3) && c > 3 { prove!(a > 3 || b > 3); prove!(c > 3); 1 } else { 0 } }",
        "fn f(o: Option<u32>, n: u32) { match o { Some(k) if k < n => { prove!(k < n); }, Some(k) => { prove!(k >= n); }, None => {} } }",
    ] {
        if let Some(error) = litmus::report(source).all().next() {
            panic!("{source}: {}", error.rendered);
        }
    }
}

/// A trait's proof member called through a generic bound states its
/// declared law at the bound's witness; the law is checked, not assumed
/// (M1-603).
#[test]
fn a_law_called_through_a_bound_proves_only_its_own_statement() {
    let source = r#"
use std::logical::ModelOf;
trait Order {
    logic fn below(a: ModelOf<Self>, b: ModelOf<Self>) -> Prop;
    logic fn refl(a: ModelOf<Self>) -> @(Self::below(a,a));
}
fn same<T: Copy + Order>(a: T, b: T) -> T needs(@(T::below(a,b))) { b }
fn diagonal<T: Copy + Order>(x: T, y: T) -> T {
    let law = T::refl(x);
    same<T>(x, x)
}
"#;
    if let Some(error) = litmus::report(source).all().next() {
        panic!("{}", error.rendered);
    }
    let wrong = source.replace("T::refl(x)", "T::refl(y)");
    assert_ne!(wrong, source);
    let report = litmus::report(&wrong);
    assert!(report.all().any(|e| e.code == "P0312"), "{wrong}");
}

/// A write through an enum payload lent out by `match &mut p` leaves `p`
/// with that payload replaced: `final!(p)` is a case on `p` whose arm for
/// the variant rebuilds it from the payload's final value, and the other
/// arms rebuild theirs unchanged (M1-202).
#[test]
fn a_lent_payload_states_the_final_enum() {
    let decl = "enum Slot<T: ?Discard> { Full(T), Empty }\n";
    let accessor = |gives: &str| {
        format!(
            "{decl}fn payload<T: ?Discard>(p: &mut Slot<T>) -> (out: &mut T)\n\
             needs(@(match p {{ Slot::Full(_) => true, Slot::Empty => false }}))\n\
             gives({gives}) {{\n\
             match &mut p {{ Slot::Full(v) => v, Slot::Empty => unreachable(_) }} }}"
        )
    };
    for gives in [
        "@(final!(p) === Slot<T>::Full(final!(out)))",
        "@(p === Slot<T>::Full(out)), @(final!(p) === Slot<T>::Full(final!(out)))",
    ] {
        let source = accessor(gives);
        if let Some(error) = litmus::report(&source).all().next() {
            panic!("{source}\n{}", error.rendered);
        }
    }
    for gives in [
        "@(final!(p) === Slot<T>::Empty)",
        "@(final!(p) === Slot<T>::Full(out))",
    ] {
        let source = accessor(gives);
        let report = litmus::report(&source);
        let error = report
            .all()
            .next()
            .unwrap_or_else(|| panic!("accepted {source}"));
        assert_eq!(error.code, "P0312", "{}", error.rendered);
    }
    // the written value, through an assignment and then the lent payload
    let source = format!(
        "{decl}fn put<T>(p: &mut Slot<T>, next: T) -> (out: &mut T)\n\
         gives(@(out === next), @(final!(p) === Slot<T>::Full(final!(out)))) {{\n\
         p = Slot::Full(next);\n\
         match &mut p {{ Slot::Full(v) => v, Slot::Empty => unreachable(_) }} }}"
    );
    if let Some(error) = litmus::report(&source).all().next() {
        panic!("{source}\n{}", error.rendered);
    }
}

#[test]
fn joins_keep_the_value_every_arrival_leaves() {
    let kept = [
        // 7422a7: both branches leave `copy` the content of `n`, so a written
        // witness about `n` is one about `copy`
        "fn f(n: u32, _a: @(n === 42)) -> u32 { n }
         fn g(n: u32, h: @(n === 42), flag: bool) -> u32 { let copy = if flag { n } else { n }; f(copy, h) }",
        // 6e45c5: the one exit leaves `x` the content of `b`
        "fn g<T: Copy>(a: T, b: T) -> (r: T) gives(@(r === b)) {
             let mut x = a; let mut again = false;
             loop { x = b; if again { break; } again = true; }
             x
         }",
        // a value named on each path is read through its definition
        "fn f(n: u32, _a: @(n === 43)) -> u32 { n }
         fn g(n: u32, flag: bool) -> u32 {
             if n == 42 { let copy = if flag { n + 1 } else { n + 1 }; f(copy, _) } else { 0 }
         }",
    ];
    for source in kept {
        if let Some(error) = litmus::report(source).all().next() {
            panic!("{source}: {}", error.rendered);
        }
    }
    // The branches leave different values.
    expect_source_error(
        "fn f(n: u32, _a: @(n === 42)) -> u32 { n }
         fn g(n: u32, m: u32, h: @(n === 42), flag: bool) -> u32 { let copy = if flag { n } else { m }; f(copy, h) }",
        "P0200",
    );
    // The exits leave different values.
    expect_source_error(
        "fn g<T: Copy>(a: T, b: T) -> (r: T) gives(@(r === b)) {
             let mut x = a; let mut again = false;
             loop { if again { x = b; break; } x = a; if again { break; } again = true; }
             x
         }",
        "P0312",
    );
    // Two calls leave two results, about which nothing says they are equal.
    expect_source_error(
        "fn id(n: u32) -> u32 { n }
         fn f(n: u32, _a: @(n === 42)) -> u32 { n }
         fn g(n: u32, h: @(n === 42), flag: bool) -> u32 { let copy = if flag { id(n) } else { id(n) }; f(copy, h) }",
        "P0200",
    );
}

/// A kept binding must hold only on the paths back to its loop's head
/// (`logic.kept.loop`). A `break` after a write to a local its template
/// reads leaves it about that local's earlier value, as a join does, and
/// the other parts of its template still hold after the loop (M1-507).
#[test]
fn a_break_leaves_a_kept_binding_about_earlier_values() {
    for source in [
        "fn f(c: bool) -> u32 {
             let mut x = 0u32;
             let mut e: @(x === x) = _;
             loop { x = 1u32; e = _; if c { x = 2u32; break; } }
             x
         }",
        "fn f(c: bool) -> u32 {
             let mut x = 1u32;
             let mut y = 5u32;
             let mut e: @(x === 1 && y === 5) = _;
             loop { x = 1u32; e = _; if c { x = 2u32; break; } }
             prove(y === 5);
             x
         }",
    ] {
        if let Some(error) = litmus::report(source).all().next() {
            panic!("{source}: {}", error.rendered);
        }
    }
    // After the loop the binding is not a proof about the current value.
    expect_source_error(
        "fn f(c: bool) -> u32 {
             let mut x = 1u32;
             let mut e: @(x === 1) = _;
             loop { x = 1u32; e = _; if c { x = 2u32; break; } }
             prove(x === 1) by e;
             x
         }",
        "P0200",
    );
    // A path back to the head must still re-prove it.
    expect_source_error(
        "fn f(c: bool) -> u32 {
             let mut x = 1u32;
             let mut e: @(x === 1) = _;
             loop { x = 1u32; e = _; if c { x = 2u32; continue; } else { break; } }
             x
         }",
        "P0312",
    );
}

/// A join keeps a field every arrival leaves one value, and a match that
/// rebuilds its scrutinee in every arm keeps that its value is the
/// scrutinee, read through each arm's own fact (`elab.join.common`,
/// owner decisions of 2026-12-16, M1-504 and M1-505).
#[test]
fn joins_keep_unchanged_fields_and_rebuilt_scrutinees() {
    let kept = [
        // 3cf25a: the branches write `first`, and leave `keep` as it was
        "struct Pair { first: u32, keep: u32 }
         fn f(p: &mut Pair, flag: bool) gives(@(model!(final!(p)).keep === model!(p).keep)) {
             if flag { p.first = 1u32; } else { p.first = 2u32; }
         }",
        // 8ad4bc: every arm rebuilds the scrutinee it matched
        "enum Choice { Empty, One(u32), Other(u32) }
         fn r(x: Choice) -> (r: Choice) gives(@(x === r)) {
             let y = match x {
                 Choice::Empty => Choice::Empty,
                 Choice::One(n) => Choice::One(n),
                 Choice::Other(n) => Choice::Other(n),
             };
             y
         }",
        // the same at a type parameter's enum
        "enum Maybe<T> { Nothing, Value(T) }
         fn r<T: Copy>(x: Maybe<T>) -> (r: Maybe<T>) gives(@(x === r)) {
             let y = match x { Maybe::Nothing => Maybe::Nothing, Maybe::Value(n) => Maybe::Value(n) };
             y
         }",
    ];
    for source in kept {
        if let Some(error) = litmus::report(source).all().next() {
            panic!("{source}: {}", error.rendered);
        }
    }
    // The branches leave `first` different values.
    expect_source_error(
        "struct Pair { first: u32, keep: u32 }
         fn f(p: &mut Pair, flag: bool) gives(@(model!(final!(p)).first === model!(p).first)) {
             if flag { p.first = 1u32; } else { p.first = 2u32; }
         }",
        "P0312",
    );
    // One arm builds another variant than it matched.
    expect_source_error(
        "enum Choice { Empty, One(u32), Other(u32) }
         fn r(x: Choice) -> (r: Choice) gives(@(x === r)) {
             let y = match x {
                 Choice::Empty => Choice::Empty,
                 Choice::One(n) => Choice::Other(n),
                 Choice::Other(n) => Choice::Other(n),
             };
             y
         }",
        "P0312",
    );
}

// A short-circuit join states its guard after substituting both element
// reads. The field projections must still have their record shapes.
#[test]
fn indexed_record_fields_survive_short_circuit_joins() {
    for source in [
        "struct Parcel { value: u32 }
         fn f(a: &[Parcel; 2]) -> u32 {
             if a[0].value != 1 || a[1].value != 2 { return 0; }
             42
         }",
        "struct Cell { value: u32 }
         struct Row { cell: Cell }
         fn f(a: &[Row]) -> u32 needs(@(2 <= a.len())) {
             if a[0].cell.value == 1 && a[1].cell.value == 2 { return 42; }
             0
         }",
    ] {
        if let Some(error) = litmus::report(source).all().next() {
            panic!("{source}: {}", error.rendered);
        }
    }
    expect_source_error(
        "struct Parcel { value: u32 }
         fn f(a: &[Parcel]) -> bool needs(@(1 <= a.len())) {
             a[0].value == 1 && a[1].value == 2
         }",
        "P0312",
    );
}

/// The place an accessor yields is a place: a field of it is borrowed and
/// matched, and the accessor's hold lasts for the whole match, released
/// before each exit from its arms (`elab.accessor-extent`, M1-203).
#[test]
fn a_match_holds_the_place_an_accessor_yields() {
    let decl = "enum Slot<T> { Empty, Full(T) }\nstruct Packet<T> { slot: Slot<T> }\n\
        fn get<T>(p: &Packet<T>) -> (out: &Packet<T>) { p }\n";
    for body in [
        "fn f<T: Copy>(p: &Packet<T>, d: &T) -> T { match &get(&p).slot { Slot::Empty => d, Slot::Full(x) => x } }",
        "fn f<T: Copy>(p: &Packet<T>, d: &T) -> T { match &get(&p).slot { Slot::Empty => { return d; }, Slot::Full(x) => x } }",
        "fn f<T: Copy>(p: &Packet<T>, d: &T) -> T { let v = match &get(&p).slot { Slot::Empty => d, Slot::Full(x) => x }; v }",
    ] {
        let source = format!("{decl}{body}");
        if let Some(error) = litmus::report(&source).all().next() {
            panic!("{source}\n{}", error.rendered);
        }
    }
}

/// Owner decision 9: a borrowed binding names its place with ordinary place
/// syntax, and a `let` pattern that takes apart a place reached through a
/// borrowed parameter matches it in that mode, as `match` does: its
/// bindings borrow, a linear part may stay under `..`, and moving a part out
/// through the shared borrow is rejected (M1-131).
#[test]
fn a_let_pattern_on_a_borrowed_place_binds_by_borrow() {
    let decl = "#[derive(!Discard)]\nstruct Ticket { id: u32 }\n\
        #[derive(!Discard)]\nstruct Pair { a: u32, b: Ticket }\n\
        fn eat(t: Ticket) { let Ticket { id } = t; }\n";
    for body in [
        "fn f(p: &Pair) -> u32 { let Pair { a, .. } = p; a }",
        "fn f(p: &Pair) -> u32 { let Pair { a, b } = p; a }",
        "fn f(p: &Pair) -> u32 { match p { Pair { a, .. } => a } }",
        "fn f(p: &mut Pair) -> u32 { let Pair { a, .. } = p; a = 7; 7 }",
    ] {
        let source = format!("{decl}{body}");
        if let Some(error) = litmus::report(&source).all().next() {
            panic!("{source}\n{}", error.rendered);
        }
    }
    let source = format!("{decl}fn f(p: &Pair) -> u32 {{ let Pair {{ a, b }} = p; eat(b); a }}");
    let report = litmus::report(&source);
    let error = report
        .all()
        .next()
        .unwrap_or_else(|| panic!("accepted {source}"));
    assert_eq!(error.code, "P0308", "{}", error.rendered);
}

/// A logic `match` on the snapshot of a run-time enum takes the snapshot
/// apart by its variants (`types.logical.snapshot`, `logic.match`), and
/// unfolding it computes the arm the variant selects.
#[test]
fn a_logic_match_takes_an_enum_snapshot_apart() {
    let decl = "enum Tagged<T> { Missing, Left(T), Right(T) }\n\
        logic fn left(s: Snap<Tagged<bool>>) -> bool { match s { Tagged::Left(flag) => flag, _ => false } }\n\
        logic fn payload(s: Snap<Tagged<u8>>, d: Snap<u8>) -> Snap<u8> { match s { Tagged::Missing => d, Tagged::Left(n) => n, Tagged::Right(n) => n } }\n";
    let accepted = [
        "fn f() { let t = Tagged::Left(true); prove(left(snap!(t)) === true) by prove!(left(snap!(t)) === unfold!(left(snap!(t)))); }",
        "fn f(b: u8) { let t = Tagged::Right(b); prove(payload(snap!(t), 0) === snap!(b)) by prove!(payload(snap!(t), 0) === unfold!(payload(snap!(t), 0))); }",
        "fn f(flag: bool) { let before = snap!(flag); prove(before === flag); }",
    ];
    for body in accepted {
        let source = format!("{decl}{body}");
        if let Some(error) = litmus::report(&source).all().next() {
            panic!("{source}\n{}", error.rendered);
        }
    }
    let source = format!(
        "{decl}fn f() {{ let t = Tagged::Right(true); prove(left(snap!(t)) === true) by prove!(left(snap!(t)) === unfold!(left(snap!(t)))); }}"
    );
    assert!(
        litmus::report(&source).all().next().is_some(),
        "the Right arm gives false: {source}"
    );
}

/// A logic `if` whose branches are proofs is a proof by cases on the
/// condition (`logic.if`): each branch proves the stated proposition, and a
/// `let` may name the proof. A logic fn's own type parameter stands for its
/// model, so a generic `if` selects between models.
#[test]
fn a_logic_if_proves_by_cases_on_its_condition() {
    let decl = "logic fn same(n: Nat) -> Prop { n === n }\n";
    for body in [
        "logic fn cases(b: bool) -> @(b === true || b === false) { if b { _ } else { _ } }",
        "logic fn carry(b: bool, n: Nat) -> @(n === n) { let h = if b { prove(n === n) } else { prove(n === n) }; h }",
        "logic fn select<A: Logical + Copy>(b: bool, x: A, y: A) -> A { let s = if b { x } else { y }; s }",
    ] {
        let source = format!("{decl}{body}");
        if let Some(error) = litmus::report(&source).all().next() {
            panic!("{source}\n{}", error.rendered);
        }
    }
    let source =
        format!("{decl}logic fn wrong(b: bool) -> @(b === true) {{ if b {{ _ }} else {{ _ }} }}");
    assert!(
        litmus::report(&source).all().next().is_some(),
        "the else branch cannot prove b === true: {source}"
    );
}

/// `prove(P) by { .. }` in a body: the block proves `P`, as the block of
/// `let h: @(P) = { .. }` does, with its statements where it stands
/// (`logic.prove`).
#[test]
fn a_proof_block_after_by_proves_the_stated_proposition() {
    let decl = "use std::proof::Goal;\nlogic fn same(a: Nat, b: Nat) -> Prop { a === b }\n";
    let accepted = [
        "fn f(x: u32) -> u32 { prove(x === x) by { _ }; x }",
        "fn f(x: u32) -> u32 { prove(same(x, x)) by { prove!(_) by |g: Goal| g.open(names!(same)).check() }; x }",
    ];
    for body in accepted {
        let source = format!("{decl}{body}");
        if let Some(error) = litmus::report(&source).all().next() {
            panic!("{source}\n{}", error.rendered);
        }
    }
    for body in [
        "fn f(x: u32) -> u32 { prove(x === 1) by { _ }; x }",
        "fn f(x: u32, y: u32) -> u32 { prove(x === y) by { prove(x === x) }; x }",
    ] {
        let source = format!("{decl}{body}");
        assert!(
            litmus::report(&source).all().next().is_some(),
            "the block does not prove the stated proposition: {source}"
        );
    }
}

/// A proof as a statement of a logic fn, `prove(P) by e;`, is an unnamed
/// fact for the statements after it (`logic.let`).
#[test]
fn a_proof_statement_in_logic_is_a_fact_for_the_rest() {
    let decl = "logic fn next(n: Nat) -> Nat { n + 1 }\n";
    let source = format!(
        "{decl}logic fn f(n: Nat) -> @(next(n) === n + 1) {{ prove(next(n) === n + 1) by prove!(next(n) === unfold!(next(n))); _ }}"
    );
    if let Some(error) = litmus::report(&source).all().next() {
        panic!("{source}\n{}", error.rendered);
    }
    for body in [
        "logic fn f(n: Nat) -> @(next(n) === n + 1) { _ }",
        "logic fn g(n: Nat) -> @(n === 1) { prove(n === 1); _ }",
    ] {
        let source = format!("{decl}{body}");
        assert!(
            litmus::report(&source).all().next().is_some(),
            "no fact proves the result: {source}"
        );
    }
}

/// A named arm of a `match` on a value of a generic enum proves the
/// scrutinee's model is the arm's variant, the type parameter standing for
/// its own model (`ops.match.named`, `types.logical.model`).
#[test]
fn a_named_arm_on_a_generic_enum_proves_its_variant() {
    let decl = "enum Parcel<T: ?Discard> { Empty, Item(T) }\n";
    let source = format!(
        "{decl}fn keep<T: ?Discard>(p: Parcel<T>) -> Parcel<T> {{ match p {{ e: Parcel::Empty => {{ prove(p === Parcel<T>::Empty) by e; }}, Parcel::Item(_) => {{}} }} p }}"
    );
    if let Some(error) = litmus::report(&source).all().next() {
        panic!("{source}\n{}", error.rendered);
    }
    let source = format!(
        "{decl}fn keep<T: ?Discard>(p: Parcel<T>) -> Parcel<T> {{ match p {{ e: Parcel::Empty => {{ prove(p === Parcel<T>::Empty) by e; }}, Parcel::Item(_) => {{ prove(p === Parcel<T>::Empty); }} }} p }}"
    );
    assert!(
        litmus::report(&source).all().next().is_some(),
        "the Item arm does not know the Empty variant: {source}"
    );
}

/// A named arm's proof is about the scrutinee as it is where the name is
/// written (`logic.capture`): it stays usable after the arm moves or
/// changes the value, and it says nothing about the value written later.
#[test]
fn a_named_arm_keeps_the_value_it_was_written_about() {
    let linear = "#[derive(!Discard)] enum Ticket { Seat(u32), Row(u32) }\n\
        fn redeem(t: Ticket) -> u32 { match t { Ticket::Seat(n) => n, Ticket::Row(n) => n } }\n";
    let copy = "#[derive(Copy)] enum Tag { Seat(u32), Row(u32) }\n";
    for source in [
        format!(
            "{linear}fn f(t: Ticket, go: bool) -> u32 {{ match t {{ h: Ticket::Seat(n) if go => {{ prove(h === h); n }}, _ => redeem(t) }} }}"
        ),
        format!(
            "{copy}fn f(start: Tag) -> u32 {{ let mut t = start; match t {{ h: Tag::Seat(n) => {{ t = Tag::Row(2); prove(start === Tag::Seat(n)) by h; n }}, Tag::Row(n) => n }} }}"
        ),
    ] {
        if let Some(error) = litmus::report(&source).all().next() {
            panic!("{source}\n{}", error.rendered);
        }
    }
    let source = format!(
        "{copy}fn f(start: Tag) -> u32 {{ let mut t = start; match t {{ h: Tag::Seat(n) => {{ t = Tag::Row(2); prove(t === Tag::Seat(n)) by h; n }}, Tag::Row(n) => n }} }}"
    );
    assert!(
        litmus::report(&source).all().next().is_some(),
        "h is about t before the write: {source}"
    );
}

/// A proof by closure may leave its parameters untyped: each takes the
/// type of the binder of the `forall` it proves (`logic.prop.forall`), and
/// a proof bound from a lemma's result is applied at that result.
#[test]
fn a_proof_closure_parameter_takes_the_binder_type() {
    for source in [
        "logic fn self_eq<A: Logical + Copy>() -> @(forall |x: A| x === x) { |x| _ }",
        "logic fn flip() -> @(forall |x: Nat, y: Nat| x === y ==> y === x) { |x, y, h| _ }",
        "logic fn models<T: ?Discard>() -> @(forall |x: ModelOf<T>| x === x) { |x| _ }\n\
         fn same<T: Copy>(x: T) -> (r: T) gives(@(x === r)) { let all = models<T>(); prove(x === x) by all(x); x }",
    ] {
        let source = format!("use std::logical::ModelOf;\n{source}");
        if let Some(error) = litmus::report(&source).all().next() {
            panic!("{source}\n{}", error.rendered);
        }
    }
    let source = "logic fn bad() -> @(forall |x: Nat| x === 0) { |x| _ }";
    assert!(
        litmus::report(source).all().next().is_some(),
        "x === 0 does not hold for every x: {source}"
    );
}

/// std's equality lemmas `sym`, `trans`, `congr` and `subst`
/// (`logic.eq.use`) are ordinary logic fns with checked bodies.
#[test]
fn the_equality_lemmas_are_library_logic_fns() {
    let decl = "use std::logical::{sym, trans, congr, subst};\n";
    let accepted = [
        "logic fn a(p: Nat, q: Nat, h: @(p === q)) -> @(q === p) { sym(h) }",
        "logic fn b(p: Nat, q: Nat, r: Nat, h: @(p === q), k: @(q === r)) -> @(p === r) { trans(h, k) }",
        "logic fn c(p: Nat, q: Nat, h: @(p === q)) -> @(p + 1 === q + 1) { congr(h, |s: Nat| s + 1) }",
        "logic fn d(p: Nat, q: Nat, h: @(p === q), k: @(p === 0)) -> @(q === 0) { subst(h, |s: Nat| s === 0, k) }",
    ];
    for body in accepted {
        let source = format!("{decl}{body}");
        if let Some(error) = litmus::report(&source).all().next() {
            panic!("{source}\n{}", error.rendered);
        }
    }
    let source =
        format!("{decl}logic fn a(p: Nat, q: Nat, h: @(p === q)) -> @(p === p + 1) {{ sym(h) }}");
    assert!(
        litmus::report(&source).all().next().is_some(),
        "sym proves q === p, not p === p + 1: {source}"
    );
}

/// What a `return` returns from a form with arms proves the function's
/// `gives` in each arm, with that arm's facts, as the body's tail does
/// (`fn.gives`).
#[test]
fn a_returned_match_proves_the_gives_in_each_arm() {
    let decl = "enum Split<T: ?Discard> { Left(T), Right(T) }\n";
    for body in [
        "fn f(x: u32) -> (r: u32) gives(@(x === r)) { return match x { 0 => 0, n => n }; }",
        "fn f(x: u32) -> (r: u32) gives(@(x === r)) { loop { return match x { 0 => 0, n => n }; } }",
        "fn f<T: ?Discard>(x: Split<T>) -> (r: Split<T>) gives(@(x === r)) { loop { return match x { Split::Left(n) => Split::Left(n), Split::Right(n) => Split::Right(n) }; } }",
        "fn f(x: u32, b: bool) -> (r: u32) gives(@(x === r)) { if b { return match x { 0 => 0, n => n }; } x }",
    ] {
        let source = format!("{decl}{body}");
        if let Some(error) = litmus::report(&source).all().next() {
            panic!("{source}\n{}", error.rendered);
        }
    }
    let source = format!(
        "{decl}fn f(x: u32) -> (r: u32) gives(@(x === r)) {{ loop {{ return match x {{ 0 => 1, n => n }}; }} }}"
    );
    assert!(
        litmus::report(&source).all().next().is_some(),
        "the first arm returns 1 for 0: {source}"
    );
}

/// RFC 0029's guarded name: the name of an arm with a guard proves the
/// pattern and the guard together (`h` proves `p && G`, M9). These legacy
/// programs used the name for the pattern alone, which is now a proof of the
/// wrong proposition; the migration states the conjunction (M1-133). The
/// frozen originals keep their legacy-only difference.
#[test]
fn a_guarded_arm_name_proves_the_pattern_and_the_guard() {
    let cases = [
        (
            "d2d427ef3d2dac4c2b62",
            "prove(event === Reading::Value(n)) by original",
            "prove(event === Reading::Value(n) && flag) by original",
        ),
        (
            "fc096122af66f8a59359",
            "prove(b === true) by early",
            "prove(b === true && first) by early",
        ),
    ];
    for (id, old, new) in cases {
        let original = frozen_source(id);
        expect_source_error(&original, "P0200");
        let migrated = original.replace(old, new);
        assert_ne!(migrated, original);
        if let Some(error) = litmus::report(&migrated).all().next() {
            panic!("{migrated}: {}", error.rendered);
        }
        // an unguarded arm's name still proves the pattern alone
        let stronger = migrated.replace(
            "prove(b === true) by matched",
            "prove(b === true && first) by matched",
        );
        if stronger != migrated {
            expect_source_error(&stronger, "P0200");
        }
    }
}

/// A rewrite applies to the facts in scope and to what is due
/// (`logic.rewrite.compare`), not to what the hole search derives on its
/// way: from `a < b` it can prove `a <= b`, but a goal `p` mentions no
/// `a <= b` to rewrite. Legacy rewrote the search's derived weakening. The
/// migration names the weaker fact first, so the rewrite reads it as `p`
/// (M1-141). The frozen originals keep their legacy-only difference.
#[test]
fn a_rewrite_reads_a_named_weakening_not_a_derived_one() {
    let old = "{ rewrite (a<=b) => p by e; _ }";
    let new = "{ let w: @(a <= b) = _; rewrite (a<=b) => p by e; _ }";
    for id in ["ce64f6a70eca30da3a09", "ce98e70683b09eb6ae63"] {
        let original = frozen_source(id);
        expect_source_error(&original, "P0312");
        let migrated = original.replace(old, new);
        assert_ne!(migrated, original);
        if let Some(error) = litmus::report(&migrated).all().next() {
            panic!("{migrated}: {}", error.rendered);
        }
        // the named fact is what the rewrite reads: without it, no fact
        let unnamed = migrated.replace("let w: @(a <= b) = _; ", "");
        expect_source_error(&unnamed, "P0312");
        // and the rewrite is what turns it into `p`
        let unrewritten = migrated.replace("rewrite (a<=b) => p by e; ", "");
        expect_source_error(&unrewritten, "P0312");
    }
}

/// `match p {}` on a proof of `False` is `unreachable` wherever a value or
/// proof is due, a logic fn's result included; on a proof of any other
/// proposition it leaves that proposition's proofs unmatched (M1-609).
#[test]
fn an_empty_match_needs_a_proof_of_false() {
    // Another proof in scope must never discharge the written scrutinee.
    let runtime = |subject: &str| {
        format!(
            "use std::logical::False; fn f(p: @(1 === 1), q: @False) -> ! {{ match {subject} {{}} }}"
        )
    };
    expect_accepted(&runtime("q"));
    expect_source_error(&runtime("p"), "P0200");
    expect_source_error("fn f(p: @(1 === 1)) -> ! { match p {} }", "P0200");
    let accepted = "use std::logical::False;\n\
        logic fn absurd_value(p: @False) -> Nat { match p {} }\n\
        logic fn absurd_proof(p: @False) -> @(1 === 2) { match p {} }\n\
        logic fn identity(p: @False) -> @False { p }\n\
        logic fn composed(p: @False) -> Nat { match identity(p) {} }\n";
    if let Some(error) = litmus::report(accepted).all().next() {
        panic!("{accepted}\n{}", error.rendered);
    }
    for source in [
        "logic fn absurd_value(p: @(1 === 1)) -> Nat { match p {} }",
        "logic fn absurd_proof(p: @(1 === 1)) -> @(1 === 2) { match p {} }",
    ] {
        expect_source_error(source, "P0214");
    }
}

/// A `match` with no arms on the model of an enum with no variants is the
/// value or proof due where it stands (`ops.match.exhaustive`, M1-614).
#[test]
fn an_empty_match_on_an_empty_model_is_what_is_due() {
    let accepted = "use std::logical::ModelOf;\n\
        enum Void {}\n\
        logic fn absurd_value(x: ModelOf<Void>) -> Nat { match x {} }\n\
        logic fn absurd_proof(x: ModelOf<Void>) -> @(0 === 1) { match x {} }\n";
    if let Some(error) = litmus::report(accepted).all().next() {
        panic!("{accepted}\n{}", error.rendered);
    }
    // a variant left unmatched
    expect_source_error(
        "use std::logical::ModelOf;\n#[derive(Copy)] enum One { A }\n\
         logic fn f(x: ModelOf<One>) -> Nat { match x {} }",
        "P0214",
    );
}

/// A logic fn's `match` on a parameter of a type that is not recursive,
/// where no other binder's type mentions it, unfolds to the match as
/// written (`logic.fn.total.nested`, M1-614).
#[test]
fn a_match_on_a_parameter_unfolds_as_written() {
    let decl = "use std::logical::ModelOf;\n\
        #[derive(Copy)] enum Maybe { Nothing, Value(u32) }\n\
        logic fn get(x: ModelOf<Maybe>, o: Nat) -> Nat { match x { Maybe::Nothing => o, Maybe::Value(n) => n } }\n";
    let accepted = format!(
        "{decl}fn f(x: Maybe, o: u32) -> u32 {{ let e: @(get(x, o) === match x {{ Maybe::Nothing => o, Maybe::Value(n) => n }}) = prove!(get(x, o) === unfold!(get(x, o))); o }}"
    );
    if let Some(error) = litmus::report(&accepted).all().next() {
        panic!("{accepted}\n{}", error.rendered);
    }
    // another match than the body
    expect_source_error(
        &format!(
            "{decl}fn f(x: Maybe, o: u32) -> u32 {{ let e: @(get(x, o) === match x {{ Maybe::Nothing => o, Maybe::Value(n) => o }}) = prove!(get(x, o) === unfold!(get(x, o))); o }}"
        ),
        "P0200",
    );
}

/// A proof bound from a block whose result is an `if` is the proof each
/// branch gives, as for `let h = if ..` (`logic.kept`, M1-610).
#[test]
fn a_proof_block_ending_in_an_if_takes_each_branch() {
    let decl = "use std::proof::Goal;\n\
        logic fn model(n: Nat) -> Nat { n }\n\
        fn learn(n: u32) -> u32 gives(@(model(n) === n)) { let known: @(model(n) === n) = prove!(_) by |g: Goal| g.open(names!(model)).check(); n }\n";
    let accepted = format!(
        "{decl}fn f(n: u32, b: bool) -> u32 {{ let h = {{ let a = learn(n); if b {{ let y = learn(n); prove(model(n) === n) }} else {{ prove(model(n) === n) }} }}; prove(model(n) === n) by h; n }}"
    );
    if let Some(error) = litmus::report(&accepted).all().next() {
        panic!("{accepted}\n{}", error.rendered);
    }
    // a branch that cannot prove the binding's proposition
    expect_source_error(
        &format!(
            "{decl}fn f(n: u32, b: bool) -> u32 {{ let h = {{ if b {{ let y = learn(n); prove(model(n) === n) }} else {{ prove(model(n) === n) }} }}; n }}"
        ),
        "P0312",
    );
}

/// A proof argument sees the state where it is written: a later argument
/// that writes the place it states runs after it is proved (M1-612).
#[test]
fn a_proof_argument_sees_the_state_where_it_is_written() {
    let decl = "fn write(n: &mut u32) -> u32 gives(@(final!(n) === 41)) { n = 41; 7 }\n\
        fn check(p: @(42 === 42), n: u32) -> u32 { n }\n";
    let accepted = format!(
        "{decl}fn f() -> u32 {{ let mut n: u32 = 42; check(prove(n === 42), write(&mut n)) }}"
    );
    if let Some(error) = litmus::report(&accepted).all().next() {
        panic!("{accepted}\n{}", error.rendered);
    }
    // the write has not happened where the proof is written
    expect_source_error(
        &format!(
            "{decl}fn f() -> u32 {{ let mut n: u32 = 42; check(prove(n === 41), write(&mut n)) }}"
        ),
        "P0312",
    );
}

fn expect_accepted(source: &str) {
    if let Some(error) = litmus::report(source).all().next() {
        panic!("{source}\n{}", error.rendered);
    }
}

/// Inputs whose legacy expectation needs a rule the language no longer
/// has: `assert` needs `&Abort`, a trait law is a lemma the caller states
/// (search reads no laws), and `final!` is spelled with its `!`.
#[test]
fn migrated_phase_c_inputs_follow_current_rules() {
    let cases = [
        (
            "356c8dbef6047852c983",
            include_str!("frozen/migrated/356c8dbef6047852c983.prvb"),
            "P0224",
        ),
        (
            "fe97e0d42ebceae928bb",
            include_str!("frozen/migrated/fe97e0d42ebceae928bb.prvb"),
            "P0224",
        ),
        (
            "41bf80f591483603fdfa",
            include_str!("frozen/migrated/41bf80f591483603fdfa.prvb"),
            "P0312",
        ),
        (
            "71227dc1f15532e6fe16",
            include_str!("frozen/migrated/71227dc1f15532e6fe16.prvb"),
            "P0312",
        ),
        (
            "f001403e3e3ba7fb2168",
            include_str!("frozen/migrated/f001403e3e3ba7fb2168.prvb"),
            "P0312",
        ),
        (
            "ef3cde39fb41a72eafdc",
            include_str!("frozen/migrated/ef3cde39fb41a72eafdc.prvb"),
            "P0300",
        ),
        (
            "a123ebf148e8d2671a69",
            include_str!("frozen/migrated/a123ebf148e8d2671a69.prvb"),
            "P0300",
        ),
    ];
    for (id, migrated, frozen) in cases {
        expect_source_error(&frozen_source(id), frozen);
        expect_accepted(migrated);
    }
    // the asserted fact stays in the block that asserts it
    expect_source_error(
        "fn f(c: bool) needs(&Abort) { { assert(c); }; prove(c); }",
        "P0312",
    );
    // without the law's proof, the guarantee is not found
    let law = include_str!("frozen/migrated/41bf80f591483603fdfa.prvb");
    expect_source_error(&law.replacen("let h = T::refl(x); ", "", 1), "P0312");
}

/// Logical values in run-time bodies and logic: numerals and copies of
/// `Nat` locals are terms, a borrow of a logical value is the value, a
/// lifetime-indexed struct has a model, and a proof ending a block in
/// statement position is checked and then dropped with the block.
#[test]
fn logical_values_and_proof_blocks_in_bodies() {
    expect_accepted("fn f() -> u32 { let j: Nat = 0; let k: Nat = j; prove(k === k); 1 }");
    expect_source_error(
        "fn f() -> u32 { let j: Nat = 0; let k: Nat = j; prove(k === 1); 1 }",
        "P0312",
    );
    expect_accepted("fn f() -> u32 { let h: @(0 === 0) = { let k: Nat = 0; prove(k === k) }; 1 }");
    let shared = "logic fn compare<T: Logical + Copy>(a: &T, b: &T, known: @(a === b)) -> @(snap!(a) === snap!(b)) { known }";
    expect_accepted(&format!(
        "{shared} logic fn reflexive(n: Nat) -> @(n === n) {{ compare<Nat>(&n, &n, _) }}"
    ));
    expect_source_error(
        &format!(
            "{shared} logic fn other(n: Nat, m: Nat) -> @(n === n) {{ let w = compare<Nat>(&n, &m, _); _ }}"
        ),
        "P0312",
    );
    let indexed = "use std::lifetime::Lifetime; #[derive(!Discard)] struct Indexed<key: Lifetime, T: ?Discard> { data: T } fn checked_take<key: Lifetime>(value: Indexed<key, u32>) -> (out: u32) needs(@(model!(value).data === 42)) { let Indexed { data } = value; data }";
    expect_accepted(&format!(
        "{indexed} fn forward<key: Lifetime>(value: Indexed<key, u32>) -> u32 needs(@(model!(value).data === 42)) {{ checked_take(value) }}"
    ));
    expect_source_error(
        &format!(
            "{indexed} fn forward<key: Lifetime>(value: Indexed<key, u32>) -> u32 needs(@(model!(value).data === 41)) {{ checked_take(value) }}"
        ),
        "P0312",
    );
    let learn = "use std::proof::Goal; logic fn model(n: Nat) -> Nat { n } fn learn(n: u32) -> u32 gives(@(model(n) === n)) { let known: @(model(n) === n) = prove!(_) by |g: Goal| g.open(names!(model)).check(); n }";
    expect_accepted(&format!(
        "{learn} fn f(n: u32) -> u32 {{ {{ let y = learn(n); prove(model(n) === n) }}; n }}"
    ));
    expect_source_error(
        &format!(
            "{learn} fn f(n: u32) -> u32 {{ {{ let y = learn(n); prove(model(n) === n) }}; prove(model(n) === n); n }}"
        ),
        "P0312",
    );
    expect_source_error(
        &format!("{learn} fn f(n: u32) -> u32 {{ {{ prove(model(n) === n) }}; n }}"),
        "P0312",
    );
}

/// An abstract associated type is Copy only when its declaration says so
/// (`gen.assoc.copy`), and an implementation must then give a Copy type.
#[test]
fn associated_types_declared_copy_are_copied() {
    let family = |bound: &str| {
        format!(
            "trait Family<A> {{ type Out{bound}; }} fn duplicate<T: Family<u32>>(value: &<T as Family<u32>>::Out) -> <T as Family<u32>>::Out {{ value }}"
        )
    };
    expect_accepted(&family(": Copy"));
    expect_source_error(&family(""), "P0308");
    // an implementation must supply a Copy type for it
    expect_source_error(
        "trait Mint { type Out: Copy; fn make(&self) -> Out; } struct Ticket { n: u32 } \
         struct Booth { next: u32 } \
         impl Mint for Booth { type Out = Ticket; fn make(&self) -> Ticket { Ticket { n: self.next } } }",
        "P0225",
    );
}

/// A named arm proves `s === p`, its bindings standing for the parts they
/// name (`ops.match.named`): also when the scrutinee is borrowed, and in
/// logic, where the scrutinee is already a logical value.
#[test]
fn named_arms_prove_the_scrutinee_equals_the_pattern() {
    let reading = "#[derive(Copy)] enum Reading { Sample(u32), Empty }";
    let view = |claim: &str| {
        format!(
            "{reading} fn view(x: &Reading) -> u32 {{ match &x {{ h: Reading::Sample(n) => {{ prove({claim}) by h; n }}, Reading::Empty => 0 }} }}"
        )
    };
    expect_accepted(&view("x === Reading::Sample(n)"));
    expect_source_error(&view("x === Reading::Sample(n + 1)"), "P0200");
    expect_accepted(
        "use std::logical::ModelOf; #[derive(Copy)] enum E { None, Some(u32) } \
         logic fn arms(x: ModelOf<E>) -> Nat { match x { h: E::None => { prove(x === E::None) by h; 0 }, \
         h: E::Some(n) => { prove(x === E::Some(n)) by h; n } } }",
    );
}

/// A written proof passed to a call, or given as a logic fn's value, is
/// compared with what is due along the rewrites in force
/// (`logic.rewrite.compare`); a wrong argument still fails.
#[test]
fn written_proofs_are_compared_along_rewrites() {
    let law = |arg: &str| {
        format!(
            "logic fn same(a: Nat, b: Nat) -> Prop {{ a === b }} \
             logic fn take(n: Nat, h: @(same(n, n))) -> @(same(n, n)) {{ h }} \
             logic fn law(n: Nat, h: @(n === n)) -> @(same(n, n)) {{ \
             rewrite same(n, n) => (n === n) by prove!(same(n, n) === unfold!(same(n, n))); take({arg}, h) }}"
        )
    };
    expect_accepted(&law("n"));
    expect_source_error(&law("n + 1"), "P0312");
    expect_accepted(
        "logic fn id(n: Nat) -> Nat { n } logic fn refl(n: Nat) -> @(n === n) { _ } \
         logic fn law(n: Nat) -> @(n === n) { rewrite id(n) => (n) by prove!(id(n) === unfold!(id(n))); refl(id(n)) }",
    );
}

/// A conjunction is compared along the rewrites in force part by part
/// when rewriting the whole would leave a part ill-typed (an equation of
/// proofs whose proposition the rewrite names); a false part still fails.
#[test]
fn conjunctions_are_compared_along_rewrites_part_by_part() {
    let identity = |second: &str| {
        format!(
            "use std::logical::ModelOf; \
             trait Identity {{ logic fn keep(a: ModelOf<Self>, h: @(Self::same(a, a))) -> @(Self::same(a, a)); \
             logic fn refl(a: ModelOf<Self>) -> @(Self::same(a, a)); \
             logic fn same(a: ModelOf<Self>, b: ModelOf<Self>) -> Prop; \
             fn identity(x: Self) -> (r: Self) gives(@(Self::same(x, r) && {second})); }} \
             impl Identity for u32 {{ \
             logic fn refl(a: ModelOf<Self>) -> @(Self::same(a, a)) {{ rewrite Self::same(a, a) => (a === a) by prove!(Self::same(a, a) === unfold!(Self::same(a, a))); _ }} \
             logic fn keep(a: ModelOf<Self>, h: @(Self::same(a, a))) -> @(Self::same(a, a)) {{ h }} \
             logic fn same(a: ModelOf<Self>, b: ModelOf<Self>) -> Prop {{ a === b }} \
             fn identity(x: u32) -> (r: u32) gives(@(Self::same(x, r) && {second})) {{ \
             rewrite Self::same(x, x) => (x === x) by prove!(Self::same(x, x) === unfold!(Self::same(x, x))); x }} }}"
        )
    };
    expect_accepted(&identity(
        "(Self::keep(x, Self::refl(x)) === Self::refl(x))",
    ));
    expect_source_error(&identity("!Self::same(x, r)"), "P0312");
}

/// `unfold!` of a logic fn returning a proof whose body leaves proofs for
/// the search: any two proofs of one proposition are the same, so the call
/// stands for its body; a fn returning a value still needs its body.
#[test]
fn unfolding_a_proof_whose_body_has_found_proofs() {
    expect_accepted(
        "logic fn opened(n: Nat) -> @(n === n) { _ } \
         logic fn uses(n: Nat) -> @(n === n) { let e = prove!(opened(n) === unfold!(opened(n))); opened(n) }",
    );
    expect_accepted(
        "struct State {} trait Claims { logic fn member(n: Nat) -> @(n === n); } \
         impl Claims for State { logic fn member(n: Nat) -> @(n === n) { _ } } \
         impl State { logic fn member_proof(n: Nat) -> @(n === n) { \
         let e = prove!(<State as Claims>::member(n) === unfold!(<State as Claims>::member(n))); \
         <State as Claims>::member(n) } }",
    );
}

/// A rewrite's sides are evaluated as the compared propositions are before
/// they are matched (`logic.rewrite.compare`): a `let`'s variable is its
/// value and numeral arithmetic is its numeral. A different value is not
/// matched.
#[test]
fn rewrite_sides_are_evaluated_before_matching() {
    let alias = |value: &str| {
        format!(
            "logic fn identity(n: Nat) -> Nat {{ n }} logic fn law(n: Nat) -> @(identity(n) === n) {{ \
             let alias = {value}; rewrite identity(alias) => (alias) by prove!(identity(alias) === unfold!(identity(alias))); _ }}"
        )
    };
    expect_accepted(&alias("n"));
    expect_source_error(&alias("n + 1"), "P0312");
    expect_accepted(
        "logic fn identity(n: Nat) -> Nat { n } logic fn law() -> @(identity(1) === 1) { \
         rewrite identity(0 + 1) => 1 by prove!(identity(0 + 1) === unfold!(identity(0 + 1))); _ }",
    );
}

/// `prove(P);` as a statement adds the fact `P`, which a later rewrite
/// moves as it moves a named proof (`logic.rewrite.compare`).
#[test]
fn an_unnamed_proved_fact_is_moved_along_a_rewrite() {
    let law = |fact: &str| {
        format!(
            "logic fn t(a: Nat, b: Nat, p: Prop, h: @(a < b), e: @((a <= b) === p)) -> @p {{ \
             prove({fact}); rewrite (a <= b) => p by e; _ }}"
        )
    };
    expect_accepted(&law("a <= b"));
    expect_source_error(&law("a < b"), "P0312");
}

/// Owner decision 3: implementations of two traits that use each other at
/// the same receiver, or through successively larger wrappers, form a
/// cycle the program is rejected for, with the chain of definitions in
/// the message; an override that does not use the other trait ends it.
#[test]
fn mutual_recursion_across_traits_names_its_chain() {
    let traits = "trait Even { logic fn even(n: Nat) -> @(n === n); } \
                  trait Odd { logic fn odd(n: Nat) -> @(n === n); } \
                  logic fn odd_of<T: ?Discard + Odd>(n: Nat) -> @(n === n) { T::odd(n) } \
                  logic fn even_of<T: ?Discard + Even>(n: Nat) -> @(n === n) { T::even(n) }";
    let same = |odd: &str| {
        format!(
            "{traits} struct S {{}} \
             impl Even for S {{ logic fn even(n: Nat) -> @(n === n) {{ odd_of<S>(n) }} }} \
             impl Odd for S {{ logic fn odd(n: Nat) -> @(n === n) {{ {odd} }} }} \
             logic fn use_it(n: Nat) -> @(n === n) {{ <S as Even>::even(n) }}"
        )
    };
    expect_accepted(&same("_"));
    let report = litmus::report(&same("even_of<S>(n)"));
    let error = report.all().next().expect("the cycle is rejected");
    assert_eq!(error.code, "P0326", "{}", error.rendered);
    assert!(
        error.rendered.contains(
            "`<S as Even>::even` uses `<S as Odd>::odd`, which uses `<S as Even>::even` again"
        ),
        "{}",
        error.rendered
    );
    // through successively larger wrappers: never the same instance, still
    // the same definitions
    let growing = format!(
        "{traits} struct Wrap<T: ?Discard> {{ value: T }} \
         impl<T: ?Discard + Odd> Even for Wrap<T> {{ logic fn even(n: Nat) -> @(n === n) {{ odd_of<Wrap<Wrap<T>>>(n) }} }} \
         impl<T: ?Discard + Odd> Odd for Wrap<T> {{ logic fn odd(n: Nat) -> @(n === n) {{ even_of<Wrap<T>>(n) }} }} \
         struct S {{}} impl Odd for S {{ logic fn odd(n: Nat) -> @(n === n) {{ _ }} }} \
         logic fn use_it(n: Nat) -> @(n === n) {{ <Wrap<S> as Even>::even(n) }}"
    );
    let report = litmus::report(&growing);
    let error = report.all().next().expect("the growing cycle is rejected");
    assert_eq!(error.code, "P0326", "{}", error.rendered);
    assert!(
        error.rendered.contains("`<Wrap<T> as Odd>::odd`"),
        "{}",
        error.rendered
    );
}

#[test]
fn logic_receivers_cannot_borrow_even_without_a_method_body() {
    for receiver in ["&self", "&mut self", "self: &Self", "self: &mut Self"] {
        let source = format!("trait Tr {{ logic fn f({receiver}) -> Nat; }}");
        let report = litmus::report(&source);
        let errors: Vec<_> = report.all().collect();
        assert_eq!(errors.len(), 1, "{source}");
        assert_eq!(errors[0].code, "P0269", "{}", errors[0].rendered);
        assert!(errors[0].rendered.contains("Snap<Self>"));
    }
    for receiver in ["&self", "&mut self"] {
        let source = format!("trait Tr {{ fn f({receiver}) -> u32; }}");
        if let Some(error) = litmus::report(&source).all().next() {
            panic!("{source}: {}", error.rendered);
        }
    }
}

#[test]
fn snapshot_bindings_stay_logical_through_copies() {
    let make = |tail: &str| {
        format!("fn f(x: bool) -> bool {{ let before = snap!(x); let saved = before; {tail} }}")
    };
    expect_accepted(&make("prove(saved === before); x"));
    expect_source_error(&make("saved"), "P0300");
    expect_source_error(&make("if saved { true } else { false }"), "P0300");
}

/// An unrelated definition with a hole moves admission into elaboration.
/// Both routes must blame the same explicit proof in the second arm.
#[test]
fn nested_proof_location_does_not_depend_on_admission_order() {
    let bad = include_str!("../../driver/tests/elab-ui/nested-proof/example/main.prvb");
    for extra in ["", "logic fn refl(n: Nat) -> @(n === n) { _ }"] {
        let source = format!("{bad}\n{extra}");
        let report = litmus::report(&source);
        let error = report.all().next().expect("accepted the wrong arm proof");
        assert_eq!(error.code, "P0200", "{}", error.rendered);
        assert_eq!(error.line, Some(10), "{}", error.rendered);
        expect_accepted(&source.replace(
            "prove(x === Reading::Empty) by h;\n",
            "prove(x === Reading::Sample(n)) by h;\n",
        ));
    }
}

/// `gen.std.pointer`: `==` of two pointers is about their addresses, so no
/// proof may take it for `===`, which also says that they belong to the same
/// allocation. `===` itself is about the whole pointer.
#[test]
fn equal_addresses_are_not_the_same_pointer() {
    let of = |needs: &str, gives: &str| {
        format!(
            "fn f<T>(a: Ptr<T>, b: Ptr<T>) -> bool needs(@({needs})) gives(@({gives})) {{ true }}"
        )
    };
    expect_source_error(&of("a == b", "a === b"), "P0300");
    expect_source_error(&of("a !== b", "a != b"), "P0300");
    expect_accepted(&of("a === b", "a.loc() === b.loc()"));
    expect_source_error(&of("a.loc() === b.loc()", "a !== b"), "P0312");
}

/// A call that borrows one field of a struct can take a proof field of the
/// same struct: its proposition is about what the struct holds now. A proof
/// read before the struct was replaced is not about the new one.
#[test]
fn a_proof_field_is_passed_beside_a_borrow_of_its_struct() {
    let make = |body: &str| {
        format!(
            "use std::perm::{{Asset, Charter, Share}};\n\
             #[derive(Phantom, !Discard)]\n\
             struct Right<R: ?Discard + Charter, asset: Asset<R>> {{\n\
                 e: R, et: @(e === R::empty()), owned: Share<R, asset, e>,\n\
             }}\n\
             #[attr(Erase)] fn change<R: ?Discard + Charter, key: Asset<R>>(right: &mut Right<R, key>) {{}}\n\
             #[attr(Erase)] fn read<R: ?Discard + Charter, key: Asset<R>, e: R>(\n\
                 loan: &mut Share<R, key, e>\n\
             ) -> @(0 === 0) needs(h: @(e === R::empty())) {{ _ }}\n\
             #[attr(Erase)] fn f<R: ?Discard + Charter, key: Asset<R>>(right: &mut Right<R, key>)\n\
                 -> @(0 === 0) {{\n{body}\n}}"
        )
    };
    expect_accepted(&make("read(&mut right.owned) # (right.et)"));
    expect_accepted(&make("let p = right.et; read(&mut right.owned) # (p)"));
    expect_accepted(&make(
        "change(&mut right); read(&mut right.owned) # (right.et)",
    ));
    expect_source_error(
        &make("let p = right.et; change(&mut right); read(&mut right.owned) # (p)"),
        "P0200",
    );
}

#[test]
fn logical_law_and_caller_share_the_models_equivalence() {
    let source = r#"
        use std::logical::{Equiv, PartialEquiv, ModelOf};
        trait Relation: Equiv where ModelOf<Self>: PartialEquiv {
            logic fn related(a: Self, b: Self) -> Prop;
            logic fn sound(a: Self, b: Self, h: @(Self::related(a,b))) -> @(a == b);
        }
        impl Relation for Nat {
            logic fn related(a: Nat, b: Nat) -> Prop { a === b }
            logic fn sound(a: Nat, b: Nat, h: @(<Nat as Relation>::related(a,b))) -> @(a == b) {
                rewrite <Nat as Relation>::related(a,b) => unfold!(<Nat as Relation>::related(a,b));
                _
            }
        }
        logic fn use_law<T: Relation + Copy>(a: T, b: T, h: @(T::related(a,b))) -> @(a == b) {
            T::sound(a,b,h)
        }
    "#;
    expect_accepted(source);
    let false_law = source.replace("{ a === b }", "{ a === a }");
    let report = litmus::report(&false_law);
    let error = report.all().next().expect("accepted a false law");
    assert_eq!(error.code, "P0312", "{}", error.rendered);
}

#[test]
fn total_order_proves_equivalence_without_assuming_identity() {
    let source = include_str!("../../elab/tests/logical-order-client.prvb");
    expect_accepted(source);
    for invalid in [
        source.replace("    a == b\n", "    a === b\n"),
        source.replace("h: @(a <= b)", "h: @(b <= a)"),
        source.replace("Ordering::Less\n", "Ordering::Greater\n"),
    ] {
        assert_ne!(invalid, source);
        let report = litmus::report(&invalid);
        let error = report
            .all()
            .next()
            .expect("accepted an invalid order claim");
        assert_eq!(error.code, "P0312", "{}", error.rendered);
    }
}

#[test]
fn tuple_order_requires_evidence_for_the_reverse_direction() {
    expect_accepted(include_str!("../../elab/tests/tuple-logical-order.prvb"));
    let report = litmus::report(
        r#"
        use std::logical::PartialOrder;
        logic fn reverse(a: (Nat, Nat), b: (Nat, Nat),
            ab: @(<(Nat, Nat) as PartialOrder>::le(a, b)))
            -> @(<(Nat, Nat) as PartialOrder>::le(b, a)) { _ }
    "#,
    );
    let error = report.all().next().expect("reversed an arbitrary order");
    assert_eq!(error.code, "P0312", "{}", error.rendered);
}

#[test]
fn structural_order_has_a_nominal_receiver_and_checked_laws() {
    let source = include_str!("../../elab/tests/structural-order.prvb");
    expect_accepted(source);
    // The original proof no longer has the direction this relation requires.
    expect_source_error(
        &source.replace("::le(a.value, b.value)", "::le(b.value, a.value)"),
        "P0312",
    );
    // Sharing the declaration of Tagged does not give the runtime
    // constructor access to the structural model's member bodies.
    let carrier = r#"
impl<T: ?Discard + PartialEq + Eq> Tagged<T> {
    logic fn trespass(a: ModelOf<Tagged<T>>) -> Prop {
        unfold!(<ModelOf<Tagged<T>> as PartialOrder>::le(a, a))
    }
}
"#;
    expect_source_error(&format!("{source}{carrier}"), "P0250");
}

#[test]
fn nested_matches_refine_the_remaining_proof_parameters() {
    let source = r#"
#[derive(Logical, Copy)]
enum Bit { Zero, One }
logic fn keep(a: Bit, b: Bit, h: @(a === b)) -> @(a === b) {
    match a {
        Bit::Zero => match b {
            Bit::Zero => h,
            Bit::One => h,
        },
        Bit::One => match b {
            Bit::Zero => h,
            Bit::One => h,
        },
    }
}
"#;
    expect_accepted(source);
    expect_source_error(&source.replace("h: @(a === b)", "h: @(a === a)"), "P0312");

    // Field binders move both the premises and the earlier constructor
    // arguments when the third parameter is scrutinized.
    let fields = r#"
#[derive(Logical, Copy)]
enum Cell { Empty, Item(Nat) }
logic fn preserve(a: Cell, b: Cell, c: Cell, h: @(a === b && b === c)) -> @(a === b && b === c) {
    match a {
        Cell::Empty => h,
        Cell::Item(_) => match b {
            Cell::Empty => h,
            Cell::Item(_) => match c {
                Cell::Empty => h,
                Cell::Item(_) => h,
            },
        },
    }
}
"#;
    expect_accepted(fields);
    expect_source_error(
        &fields.replace("h: @(a === b && b === c)", "h: @(a === b && b === b)"),
        "P0312",
    );
}

#[test]
fn inherited_comparison_uses_the_declared_model_evidence() {
    let source = include_str!("../../elab/tests/inherited-model-order.prvb");
    expect_accepted(source);
    // Both directions are needed even when the relation is inherited.
    expect_source_error(&source.replace(", ab, ba)", ", ab, ab)"), "P0312");
}

#[test]
fn sum_models_order_the_payload_but_do_not_reverse_inequalities() {
    let source = include_str!("../../elab/tests/sum-logical-order.prvb");
    expect_accepted(source);
    let reverse = r#"
logic fn reverse_order(a: ModelOf<Option<u8>>, b: ModelOf<Option<u8>>,
    ab: @(<ModelOf<Option<u8>> as PartialOrder>::le(a, b)))
    -> @(<ModelOf<Option<u8>> as PartialOrder>::le(b, a)) { ab }
"#;
    expect_source_error(&format!("{source}{reverse}"), "P0312");
}

/// A bound also gives the supertraits that take arguments, at the bound's
/// own arguments, in a logic fn as in a run-time one (`gen.trait.super`).
#[test]
fn logic_fns_reach_supertraits_that_take_arguments() {
    expect_accepted(
        r#"
use std::logical::ModelOf;
use std::ops::IndexMut;
trait Base<I> { type Out; logic fn ok(v: ModelOf<Self>, i: ModelOf<I>) -> Prop; }
trait Mid<I, J>: Base<J> + Base<I> {}
trait Top<K>: Mid<K, (K, K)> {}
struct S {}
impl Base<u32> for S {
    type Out = u8;
    logic fn ok(v: ModelOf<Self>, i: ModelOf<u32>) -> Prop { i < 5 }
}
impl Base<(u32, u32)> for S {
    type Out = u8;
    logic fn ok(v: ModelOf<Self>, i: ModelOf<(u32, u32)>) -> Prop { i.0 < 7 }
}
impl Mid<u32, (u32, u32)> for S {}
impl Top<u32> for S {}
logic fn one<T: Top<I>, I>(v: ModelOf<T>, i: ModelOf<I>) -> Prop { <T as Base<I>>::ok(v, i) }
logic fn two<T: Top<I>, I>(v: ModelOf<T>, i: ModelOf<(I, I)>) -> Prop {
    <T as Base<(I, I)>>::ok(v, i)
}
logic fn both(v: ModelOf<S>) -> Prop { one<S, u32>(v, 3) && two<S, u32>(v, (3, 4)) }
logic fn element<T: IndexMut<I>, I>(
    v: ModelOf<T>, i: ModelOf<I>, h: @(T::in_bounds(v, i)),
) -> ModelOf<T::Output> { T::index_value(v, i, h) }
fn main() -> u32 { 42 }
"#,
    );
}

#[test]
fn comparison_direction_distinguishes_strict_order_and_ties() {
    let source = include_str!("../../elab/tests/comparison-direction.prvb");
    expect_accepted(source);
    for claim in [
        source.replace("Ordering::Greater => false", "Ordering::Greater => true"),
        source.replace("Ordering::Equal => false", "Ordering::Equal => true"),
        source.replace(
            "!<ModelOf<T> as PartialOrder>::le(y, x)",
            "!<ModelOf<T> as PartialOrder>::le(x, y)",
        ),
    ] {
        assert_ne!(claim, source);
        expect_source_error(&claim, "P0312");
    }
}

#[test]
fn explicit_model_in_logic_functions_uses_no_dictionary_slot() {
    let source = r#"
use std::logical::{ModelOf, PartialOrder, TotalOrder};
logic fn keep<T: ?Discard + Model>(x: ModelOf<T>) -> ModelOf<T> { x }
logic fn nested<T: ?Discard + Model>(x: ModelOf<T>) -> ModelOf<T> { keep<T>(x) }
logic fn diagonal<T: ?Discard + Model + Ord>(x: ModelOf<T>) -> @(
    <ModelOf<T> as PartialOrder>::le(x, x)
) {
    <ModelOf<T> as TotalOrder>::le_refl(x)
}
fn example(n: u8) {
    let _image: Nat = nested<u8>(n);
    let _order: @(<Nat as PartialOrder>::le(n, n)) = diagonal<u8>(n);
}
"#;
    expect_accepted(source);
    expect_accepted(&source.replace(" + Model", ""));
    // Model is universal. The following Ord bound must still be met.
    let missing = source.replace(" + Model + Ord", " + Model");
    expect_source_error(&missing, "P0203");
}

#[test]
fn inherent_logic_calls_keep_record_indices() {
    let source = r#"
use std::lifetime::{Lifetime, Ref};
use std::logical::{Model, ModelOf};

pub struct Cursor<k: Lifetime, R> {
    pub source: R,
    pub pos: usize,
}

impl<k: Lifetime, T: ?Discard + Model> Cursor<k, Ref<k, [T]>> {
    pub logic fn position(b: ModelOf<Self>, n: Nat, h: @(b.pos === n)) -> @(b.pos === n) {
        h
    }
}

logic fn forward<k: Lifetime, T: ?Discard + Model>(
    b: ModelOf<Cursor<k, Ref<k, [T]>>>,
) -> @(b.pos === b.pos) {
    Cursor<k, Ref<k, [T]>>::position(b, b.pos, _)
}
"#;
    if let Some(error) = litmus::report(source).all().next() {
        panic!("{}", error.rendered);
    }
    let wrong = source.replace("position(b, b.pos, _)", "position(b, 0, _)");
    let report = litmus::report(&wrong);
    let error = report.all().next().expect("proved an arbitrary position");
    assert_eq!(error.code, "P0312", "{}", error.rendered);
}

#[test]
fn associated_model_keeps_the_snapshot_separate_from_the_receivers_model() {
    // The same T occurs as Snap<T> in the associated type and as
    // ModelOf<T> in the receiver. Instantiating at Small separates them.
    let source = r#"
        use std::logical::{Model, ModelOf};
        pub struct Wrapper<T> { t: T }
        impl<T> Model for Wrapper<T> {
            type M = Snap<T>;
            logic fn model(s: Snap<Self>) -> Snap<T> { s.t }
        }
        pub trait Produce {
            type Item;
            logic fn first(x: ModelOf<Self::Item>, y: ModelOf<Self>) -> ModelOf<Self::Item>;
        }
        pub struct Token<T> { value: T }
        impl<T> Produce for Token<T> {
            type Item = Wrapper<T>;
            logic fn first(x: ModelOf<Wrapper<T>>, y: ModelOf<Self>) -> ModelOf<Wrapper<T>> { x }
        }
        pub struct Small { n: u32 }
        impl Model for Small {
            type M = bool;
            logic fn model(s: Snap<Self>) -> bool { true }
        }
        impl<T> Wrapper<T> {
            pub logic fn identity(x: ModelOf<Self>) -> ModelOf<Self> { x }
        }
        fn selected_member(x: &Wrapper<Small>) {
            let v: ModelOf<Wrapper<Small>> = Wrapper<Small>::identity(model!(x));
        }
        fn require<A: Produce>(x: &A) {}
        fn concrete(y: &Token<Small>) { require<Token<Small>>(&y); }
        logic fn observe<A: Produce>(x: ModelOf<A>) -> ModelOf<A> { x }
        logic fn selected(y: ModelOf<Token<Small>>) -> ModelOf<Token<Small>> {
            observe<Token<Small>>(y)
        }
    "#;
    let valid = litmus::report(source);
    assert_eq!(valid.all().next().map(|e| &e.rendered), None);
    for (rhs, code) in [("Small", "P0200"), ("Wrapper<Small>", "P0312")] {
        let bad = format!(
            "{source} logic fn bad(x: ModelOf<Wrapper<Small>>, y: ModelOf<{rhs}>) -> @(x === y) {{ _ }}"
        );
        let report = litmus::report(&bad);
        let error = report
            .all()
            .next()
            .expect("unrelated snapshots compared equal");
        assert_eq!(error.code, code, "{}", error.rendered);
    }
}

/// The laws of `==` at a generic type's implementation (`logic.hole.laws`).
/// `List`'s relation is written for the slice `[T]`, whose model is the
/// plain list, though a slice's snapshot also bounds the list's length.
#[test]
fn search_reads_the_laws_of_a_generic_implementation() {
    let make = |bounds: &str, item: &str, given: &str, goal: &str| {
        format!(
            "use std::logical::{{List, Equiv, ExactEquiv}};
             logic fn f{bounds}(a: List<{item}>, b: List<{item}>, h: @({given})) -> @({goal}) {{ _ }}"
        )
    };
    for item in ["Nat", "List<Nat>", "(Nat, bool)"] {
        expect_accepted(&make("", item, "a == b", "a === b"));
    }
    // the type parameter as the item, and inside a tuple's type
    for item in ["T", "(T, Nat)"] {
        expect_accepted(&make("<T: Copy + ExactEquiv>", item, "a == b", "a === b"));
        expect_accepted(&make("<T: Copy + Equiv>", item, "a === b", "a == b"));
        // the element's relation may hold of different values
        expect_source_error(
            &make("<T: Copy + Equiv>", item, "a == b", "a === b"),
            "P0312",
        );
    }
}

/// `core.syntax.decls`: what a struct is given for its parameters is never
/// read as one of its fields, however the caller spells it.
#[test]
fn an_argument_spelled_as_a_field_is_not_the_field() {
    let program = |function: &str| {
        format!("pub struct Fixed<n: Nat> {{ a: Nat, p: @(a === n), v: u32 }}\n{function}")
    };
    // `a` is the caller's, whatever the field `a` is given
    for name in ["a", "c"] {
        let write = |given: &str| {
            program(&format!(
                "fn write<{name}: Nat>(r: &mut Fixed<{name}>) {{ r = Fixed {{ a: {given}, p: _, v: 1u32 }}; }}"
            ))
        };
        expect_source_error(&write("5"), "P0312");
        expect_accepted(&write(name));
        expect_accepted(&program(&format!(
            "fn open<{name}: Nat>(r: Fixed<{name}>) -> u32 {{ let Fixed {{ a: b, p, v }} = r; prove(b === {name}); v }}"
        )));
    }
}

/// A place an accessor yields may be lent to a call, and is held until the
/// call returns (`elab.accessor-extent`).
#[test]
fn a_place_an_accessor_yields_is_held_for_a_call() {
    let program = |body: &str| {
        format!(
            "struct Pair {{ a: u32, b: u32 }}
            fn left(p: &Pair) -> &u32 {{ p.a }}
            fn left_mut(p: &mut Pair) -> &mut u32 {{ p.a }}
            fn two(x: &mut u32, y: &mut u32) -> u32 {{ x = 1; y = 2; x }}
            fn mix(x: &u32, y: &mut u32) -> u32 {{ y = 2; x }}
            fn set(x: &mut u32) {{ x = 5; }}
            fn main() -> u32 {{ let mut p = Pair {{ a: 7, b: 9 }}; {body} }}"
        )
    };
    for body in [
        "set(&mut left_mut(&mut p)); p.a",
        "let mut z = 1u32; let y = mix(&left(&p), &mut z); p.a = 3; y",
    ] {
        if let Some(error) = litmus::report(&program(body)).all().next() {
            panic!("{body}: {}", error.rendered);
        }
    }
    for body in [
        "two(&mut left_mut(&mut p), &mut p.a)",
        "two(&mut left_mut(&mut p), &mut left_mut(&mut p))",
        "mix(&left(&p), &mut p.a)",
        "let x = &left(&p); p.a = 3; x",
    ] {
        let report = litmus::report(&program(body));
        let error = report
            .all()
            .next()
            .unwrap_or_else(|| panic!("accepted: {body}"));
        assert_eq!(error.code, "P0307", "{body}: {}", error.rendered);
    }
}

/// A logic function that leaves a proof to the search is admitted after
/// every definition it names, wherever the name stands: here only inside
/// the snapshot type of a type argument, as a struct's proof field, alone
/// or in a tuple. The order of the declarations does not matter.
#[test]
fn a_name_inside_a_type_argument_orders_the_definitions() {
    let make = |argument: &str| {
        let user = format!("logic fn a() -> @(f<{argument}>() === f<{argument}>()) {{ _ }}");
        let used = "logic fn z(n: Nat) -> bool { let h: @(n === n) = _; true }";
        let types = "struct S { x: u32, h: @(z(x) === true) } logic fn f<T>() -> bool { true }";
        [
            format!("{types} {user} {used}"),
            format!("{used} {types} {user}"),
        ]
    };
    for argument in ["S", "(u8, S)", "Option<S>", "(u8, (S, bool))"] {
        for source in make(argument) {
            expect_accepted(&source);
        }
    }
}

/// A self-reference in a tuple is allowed (`types.logical.recursive.nested`)
/// and not built yet: a match on one says so, and is not a program that
/// Core rejects.
#[test]
fn a_match_on_a_type_recursive_in_a_tuple_is_unsupported() {
    expect_source_error(
        "#[derive(Logical)] enum T { N, C((Nat, T)) } \
         logic fn g(t: T) -> Nat { match t { T::N => 0, T::C(_) => 1 } }",
        "P0300",
    );
}

/// The model of a struct that holds a pointer names a definition, so it is
/// admitted among the definitions. A tuple that holds the struct names its
/// model only inside the tuple's snapshot type.
#[test]
fn a_tuple_that_holds_a_struct_with_a_pointer_is_a_type_argument() {
    for argument in [
        "P",
        "(u8, P)",
        "(P, P)",
        "(u8, (P, bool))",
        "Option<(u8, P)>",
    ] {
        expect_accepted(&format!(
            "use std::mem::Ptr; struct P {{ a: Ptr<i64> }} \
             logic fn f<T>() -> bool {{ true }} \
             logic fn p() -> @(f<{argument}>() === f<{argument}>()) {{ _ }}"
        ));
    }
}

/// A pointer in a field names its target's model, whatever the target is
/// and whichever type parameter it is written with, in an enum as in a
/// struct. Logic and running code then see the value at one type.
#[test]
fn a_pointer_in_a_generic_type_names_its_target_s_model() {
    let types = "use std::mem::Ptr; \
                 struct S { a: u8, b: bool } \
                 struct At<T> { at: Ptr<T> } \
                 enum Maybe<T> { Missing, At(Ptr<T>) } \
                 enum Nested<T> { No, Yes(Maybe<T>, At<At<T>>) } \
                 enum Fixed { Missing, At(At<u8>) } \
                 struct Targets<T> { \
                     one: Ptr<S>, two: Ptr<(T, u8)>, three: At<S>, four: Ptr<Option<T>>, \
                     five: Ptr<Maybe<T>>, six: At<Option<Ptr<T>>>, \
                 }";
    for ty in [
        "Fixed",
        "Maybe<u8>",
        "Maybe<S>",
        "(u8, Maybe<Fixed>)",
        "Nested<bool>",
        "Targets<u8>",
        "Targets<(u8, S)>",
        "Option<Ptr<u8>>",
        "Ptr<Option<Ptr<u8>>>",
    ] {
        expect_accepted(&format!(
            "{types} logic fn f<T>() -> bool {{ true }} \
             logic fn p() -> @(f<{ty}>() === f<{ty}>()) {{ _ }} \
             fn same(x: {ty}) -> (r: {ty}) gives(@(snap!(r) === snap!(x))) {{ x }}"
        ));
    }
}

/// The model of a struct with its own model beside a pointer, which has
/// none: the pointer is seen by its snapshot.
#[test]
fn a_struct_s_own_model_beside_a_pointer() {
    let types = "use std::logical::{Model, Snap}; use std::mem::Ptr; \
                 struct Meter { cm: u32 } \
                 impl Model for Meter { \
                     type M = Snap<u32>; \
                     logic fn model(s: Snap<Self>) -> Snap<u32> { s.cm } \
                 } \
                 struct Pair<A, B> { a: A, b: B }";
    expect_accepted(&format!(
        "{types} fn f(p: &Pair<Meter, Ptr<u8>>) -> (r: bool, pf: @(p === p)) {{ (true, _) }}"
    ));
    expect_source_error(
        &format!(
            "{types} fn f(p: &Pair<Meter, Ptr<u8>>, q: &Pair<Meter, Ptr<u8>>) \
             -> (r: bool, pf: @(p === q)) {{ (true, _) }}"
        ),
        "P0312",
    );
}

/// A fact about every `T`, taken at a struct whose own model is not its
/// fields in order: the value the fact is about holds the struct in a tuple,
/// a tuple's tuple, a struct, and one in the other, and its model reads the
/// struct's own. At the fields in order the fact would prove `false`.
#[test]
fn a_generic_fact_at_a_struct_with_its_own_model_reads_that_model() {
    let types = "use std::logical::{Model, ModelOf, Snap}; \
                 #[derive(Logical, Copy)] pub struct Two { x: Nat, y: Nat } \
                 struct Flip { a: Nat, b: Nat } \
                 impl Model for Flip { \
                     type M = Two; \
                     logic fn model(s: Snap<Self>) -> Two { Two { x: s.b, y: s.a } } \
                 } \
                 struct Wrap<T> { v: T, n: u8 } \
                 struct Holds<T> { p: (T, u8), n: u8 }";
    // the type at `T`, where its value of `T` and its `u8`s are, and its model
    for (ty, value, [n, k], model) in [
        ("(T, u8)", ".0", [".1", ".1"], "(p, n)"),
        ("(u8, T)", ".1", [".0", ".0"], "(n, p)"),
        ("((T, u8), u8)", ".0 .0", [".0 .1", ".1"], "((p, n), k)"),
        ("Wrap<T>", ".v", [".n", ".n"], "Wrap { v: p, n: n }"),
        (
            "(Wrap<T>, u8)",
            ".0 .v",
            [".0 .n", ".1"],
            "(Wrap { v: p, n: n }, k)",
        ),
        (
            "Holds<T>",
            ".p.0",
            [".p.1", ".n"],
            "Holds { p: (p, n), n: k }",
        ),
    ] {
        let at = |x: &str, y: &str| {
            let concrete = ty.replace('T', "Flip");
            format!(
                "{types} fn made<T>(t: &{ty}, p: ModelOf<T>, n: Nat, k: Nat, \
                 h: @(t{value} === p), i: @(t{n} === n), j: @(t{k} === k)) \
                 -> @(t === {model}) {{ _ }} \
                 fn f(t: &{concrete}) {{ \
                     let e = made(&t, Two {{ x: t{value}.{x}, y: t{value}.{y} }}, t{n}, t{k}, _, _, _); \
                 }}"
            )
        };
        expect_accepted(&at("b", "a"));
        expect_source_error(&at("a", "b"), "P0312");
    }
}

/// A value whose type holds a proof has a model wherever the proof sits:
/// in an enum's payload, a list's element or a tuple's component, and
/// where the proof is about a field before it. A changed value is told
/// apart from the old one.
#[test]
fn a_proof_held_at_any_depth_does_not_hide_the_model() {
    let types = "struct S { x: u32, y: u32, h: @(x <= y) } \
                 struct Cell<k: Nat> { v: bool, at: @(k === k) } \
                 struct Indexed { m: Snap<Nat>, all: [Cell<m>; 2] }";
    for ty in [
        "Option<S>",
        "(u8, Option<S>)",
        "[S; 2]",
        "Option<[(bool, S); 2]>",
        "Indexed",
    ] {
        expect_accepted(&format!(
            "{types} fn f(o: &{ty}) -> (r: bool, pf: @(o === o)) {{ (true, _) }}"
        ));
        expect_source_error(
            &format!(
                "{types} fn f(o: &{ty}, p: &{ty}) -> (r: bool, pf: @(o === p)) {{ (true, _) }}"
            ),
            "P0312",
        );
    }
}

/// A loop over an iterator whose permission holds a struct of the library:
/// the implementation's associated types are read again once the structs
/// they name are declared.
#[test]
fn a_loop_over_an_iterator_that_needs_a_lifetime_and_its_source() {
    expect_accepted(
        "use std::lifetime::Lend; use std::iter::once; \
         fn f(x: &u32) -> u32 { \
             let mut total = 0u32; \
             using x.lend() as r { \
                 for n in once(r).copied() { total = total.wrapping_add(n); } \
             } \
             total \
         }",
    );
}

/// A `?` that leaves to a `try` block inside a scope leaves the scope
/// entered, so its place is still held (`ops.try.cleanup`).
#[test]
fn a_try_block_does_not_leave_the_scope_around_it() {
    expect_source_error(
        "use std::lifetime::LendMut;
         fn f(input: Option<()>) -> Option<u32> {
             let mut n = 1u32;
             using n.lend_mut() as mut r {
                 let got: Option<u32> = try { input?; r.deref_mut() };
                 n = 2u32;
                 got
             }
         }",
        "P0307",
    );
}

/// What a `using` block enters through `lend` or `lend_mut` reads the lent
/// place's value by one fact, which a hole finds at any type: nothing else
/// in a block joins two equations but arithmetic (`life.lend`).
#[test]
fn what_a_loan_reads_is_one_fact_at_any_type() {
    let uses = "use std::lifetime::{Lend, LendMut};";
    for program in [
        "fn f(x: &[u32]) { using x.lend() as r { prove!(model!(r) === model!(x)); } }",
        "fn f<T>(x: &T) { using x.lend() as r { prove!(model!(r) === model!(x)); } }",
        "fn f() { let mut t = true; using t.lend_mut() as mut r { prove!(model!(r) === true); } }",
        "struct P { a: u32, b: bool }
         fn f(p: &mut P) {
             p.b = true;
             using p.b.lend_mut() as mut r { prove!(model!(r) === true); }
             using p.lend() as r { prove!(model!(r) === model!(p)); }
         }",
        "fn f(x: &[u32], y: &[u32]) {
             using (x.lend(), y.lend()) as (r, s) {
                 prove!(model!(r) === model!(x));
                 prove!(model!(s) === model!(y));
             }
         }",
        "fn f(x: &u32) {
             using x.lend() as r {
                 let c = r;
                 using c.lend() as w { prove!(model!(w) === model!(c)); }
             }
         }",
        "fn f(x: &[(u32, u8); 3]) { using x.lend() as r { prove!(model!(r) === model!(x)); } }",
        "fn f<T>(x: &(T, u32)) { using x.lend() as r { prove!(model!(r) === model!(x)); } }",
    ] {
        expect_accepted(&format!("{uses} {program}"));
    }
    for program in [
        "fn f(x: &[u32], y: &[u32]) { using x.lend() as r { prove!(model!(r) === model!(y)); } }",
        "fn f() { let mut t = true; using t.lend_mut() as mut r { prove!(model!(r) === false); } }",
    ] {
        expect_source_error(&format!("{uses} {program}"), "P0312");
    }
}

/// Fields of one value are lent apart from each other, by `&` and by
/// `&mut`, and each block still knows what its own field holds
/// (`life.lend`).
#[test]
fn a_field_is_lent_while_another_is_lent_by_mut() {
    let uses = "use std::lifetime::{Lend, LendMut};";
    for program in [
        "fn f() -> u32 {
             let mut pair = (1u32, 42u32);
             let n = pair.1;
             let mut out = 0u32;
             using pair.0.lend_mut() as mut left {
                 using pair.1.lend() as right { out = right.get(); prove!(out === n); }
             }
             out
         }",
        "fn f() -> u32 {
             let mut pair = (1u32, 42u32);
             let mut out = 0u32;
             using (pair.0.lend_mut(), pair.1.lend()) as (mut left, right) { out = right.get(); }
             out
         }",
        "struct P<T> { a: T, b: T }
         fn f<T>(p: &mut P<T>) {
             using p.a.lend_mut() as mut x { using p.b.lend_mut() as mut y {} }
         }",
        "struct P { xs: [u32; 4], y: (u32, u32) }
         fn f(p: &mut P) {
             using p.xs[1].lend_mut() as mut x { using p.y.0.lend() as y {} }
         }",
    ] {
        expect_accepted(&format!("{uses} {program}"));
    }
    expect_source_error(
        &format!(
            "{uses} fn f() {{
                 let mut pair = (1u32, 42u32);
                 using pair.1.lend_mut() as mut x {{ using pair.1.lend() as y {{}} }}
             }}"
        ),
        "P0307",
    );
}

/// A type whose model the kernel does not have yet can still be lent: the
/// block then states nothing of what is inside.
#[test]
fn a_value_with_no_model_of_its_own_is_lent() {
    let uses = "use std::lifetime::{Lend, LendMut};";
    for program in [
        "fn f(x: &Option<(u32, bool)>) -> u32 { using x.lend() as _r { 1 } }",
        "struct P { t: (u32, u8) }
         fn f(x: &[P; 3]) -> u32 { using x.lend() as _r { 1 } }
         fn g() -> u32 {
             let mut p = P { t: (1, 2) };
             using p.lend_mut() as mut _r { 1 }
         }",
        "struct P { a: u32, b: u32, h: @(a <= b) }
         fn f(x: &P) -> u32 { using x.lend() as _r { 1 } }
         fn g(x: &Option<P>) -> u32 { using x.lend() as _r { 1 } }",
    ] {
        expect_accepted(&format!("{uses} {program}"));
    }
}

/// What a trait's logic cannot name of a supertrait yet is refused at the
/// trait, before anything uses it: the snapshot type of an associated type,
/// at any level.
#[test]
fn a_supertraits_snapshot_type_is_refused_at_the_trait() {
    let own = "trait Base { type Key; }
         trait Sub: Base { logic fn owns(k: Snap<<Self as Base>::Key>) -> Prop; }
         trait Last: Sub { }";
    let above = "trait Sub { type Key; logic fn owns(k: Snap<Self::Key>) -> Prop; }
         trait Last: Sub { logic fn has(k: Snap<<Self as Sub>::Key>, h: @(Self::owns(k))) -> @(Self::owns(k)); }";
    for program in [own, above] {
        let source = format!("use std::logical::Snap;\n{program}");
        let report = litmus::report(&source);
        let error = report.all().next().expect("accepted");
        assert_eq!(error.code, "P0300", "{}", error.rendered);
        assert!(
            error
                .rendered
                .contains("`Snap` of a supertrait's associated type"),
            "{}",
            error.rendered
        );
    }
}

/// A proof of one type parameter's fact is not one of another's, though
/// both have the supertrait's type.
#[test]
fn a_supertraits_type_keeps_type_parameters_apart() {
    let of = |s: &str| {
        format!(
            "use std::logical::ModelOf;
             trait Base {{ type Key; }}
             trait Sub: Base {{ logic fn owns(k: ModelOf<<Self as Base>::Key>) -> Prop; }}
             fn f<S: Sub + Base<Key = u32>, T: Sub + Base<Key = u32>>(k: u32)
             needs(h: @(S::owns(k))) gives(@({s}::owns(k))) {{ }}"
        )
    };
    expect_accepted(&of("S"));
    expect_source_error(&of("T"), "P0312");
}

/// An implementation may write its trait's contract out for an accessor that
/// yields two places, with type parameters of its own or without
/// (`gen.trait.contract.restate`).
#[test]
fn a_restated_accessor_may_yield_two_places() {
    let program = |generics: &str, of: &str, needs: &str, gives: &str| {
        format!(
            "pub trait Halves<T: ?Discard> {{
                type Part: ?Discard;
                logic fn ok(w: ModelOf<T>) -> Prop;
                logic fn kept(a: ModelOf<Self::Part>, b: ModelOf<Self::Part>) -> Prop;
                fn halves(self, whole: &mut T) -> (a: &mut Self::Part, b: &mut Self::Part)
                    needs(@(Self::ok(whole)))
                    gives(@(Self::kept(a, b)));
            }}
            pub struct Pair<T: ?Discard> {{ pub a: T, pub b: T }}
            #[derive(Copy)]
            pub struct Both {{}}
            impl{generics} Halves<Pair<{of}>> for Both {{
                type Part = {of};
                logic fn ok(w: ModelOf<Pair<{of}>>) -> Prop {{ w.a === w.a }}
                logic fn kept(a: ModelOf<{of}>, _b: ModelOf<{of}>) -> Prop {{ a === a }}
                fn halves(self, whole: &mut Pair<{of}>) -> (a: &mut {of}, b: &mut {of})
                    needs(@({needs}))
                    gives(@({gives}))
                {{ (whole.a, whole.b) }}
            }}
            fn main() -> u32 {{ 42 }}"
        )
    };
    for (generics, of) in [("", "u32"), ("<T: ?Discard>", "T")] {
        let source = program(generics, of, "whole.a === whole.a", "a === a");
        if let Some(error) = litmus::report(&format!("use std::logical::ModelOf;\n{source}"))
            .all()
            .next()
        {
            panic!("{of}: {}", error.rendered);
        }
        // Another proposition is not the trait's.
        let source = program(generics, of, "whole.a === whole.a", "b === b");
        let report = litmus::report(&format!("use std::logical::ModelOf;\n{source}"));
        assert!(report.all().next().is_some(), "accepted: {of}");
    }
}

/// A proof argument left out of a recursive call is found, as one of any
/// other call is: beside the proof the recursion is on, and beside a measure.
#[test]
fn a_recursive_call_finds_its_proof_arguments() {
    for (positive, call) in [("@(0 < k)", "k"), ("@(1 < k)", "(k - 1)")] {
        let on_a_proof = format!(
            "prop Reachable(from: Nat, to: Nat) {{
                 Same => {{ from === to }}
                 Via(middle: Nat) => {{ middle === from + 1 && Reachable(middle, to) }}
             }}
             logic fn le(a: Nat, b: Nat, k: Nat, h: {positive}, ab: @Reachable(a, b)) -> @(a <= b) {{
                 match ab {{
                     Reachable::Same @ eq => _,
                     Reachable::Via(m) @ (next, rest) => {{ let h = le(m, b, {call}, _, rest); _ }}
                 }}
             }}"
        );
        let on_a_measure = format!(
            "#[decreases(n)]
             logic fn sum(n: Nat, k: Nat, h: {positive}) -> Nat {{
                 if decide!(n == 0) {{ 0 }} else {{ k + sum(n - 1, {call}, _) }}
             }}"
        );
        for program in [on_a_proof, on_a_measure] {
            if call == "k" {
                expect_accepted(&program);
            } else {
                expect_source_error(&program, "P0312");
            }
        }
    }
}

/// In an arm of a `match` on the measured value, a call must be below the
/// measure at the arm's constructor (`logic.fn.total`): not at the value
/// itself, at a longer one, or at one nothing is known about.
#[test]
fn a_match_on_the_measured_value_does_not_loosen_the_measure() {
    for (nil, cons) in [
        ("_", "grows(xs)"),
        ("_", "grows(List::Cons(x, rest))"),
        ("_", "grows(List::Cons(x, List::Cons(x, rest)))"),
        ("grows(List::Cons(1, List::Nil))", "_"),
        // the inner `match` says nothing smaller of the outer value
        (
            "_",
            "match rest { List::Nil => grows(xs), List::Cons(y, more) => grows(List::Cons(y, rest)) }",
        ),
    ] {
        expect_source_error(
            &format!(
                "use std::logical::List;
                 logic fn size(xs: List<Nat>) -> Nat {{
                     match xs {{ List::Nil => 0, List::Cons(_x, rest) => 1 + size(rest) }}
                 }}
                 #[decreases(size(xs))]
                 logic fn grows(xs: List<Nat>) -> @(0 <= 1) {{
                     match xs {{ List::Nil => {nil}, List::Cons(x, rest) => {cons} }}
                 }}"
            ),
            "P0312",
        );
    }
}

/// A struct's own model replaces its structural one inside a tuple too
/// (`types.logical.model.replace`). `parts` is true of every `T`; read at
/// `Flip` with the tuple's first component taken field by field, it gave
/// `t.0.a === t.0.b`, and so `false`.
#[test]
fn a_tuple_does_not_read_a_struct_past_its_own_model() {
    let parts = "use std::logical::{Model, ModelOf, Snap};
         fn parts<T>(t: &(T, u8), p: ModelOf<T>, r: ModelOf<T>, n: Nat, h: @(t === (p, n)), k: @(t.0 === r)) -> @(p === r) { _ }";
    expect_accepted(&format!(
        "{parts} fn f(t: &(u16, u8)) {{ let _h = parts(&t, t.0, t.0, t.1, _, _); }}"
    ));
    expect_source_error(
        &format!(
            "{parts}
             #[derive(Logical, Copy)]
             pub struct Pair {{ x: Nat, y: Nat }}
             struct Flip {{ a: Nat, b: Nat }}
             impl Model for Flip {{
                 type M = Pair;
                 logic fn model(s: Snap<Self>) -> Pair {{ Pair {{ x: s.b, y: s.a }} }}
             }}
             logic fn first(p: Pair, q: Pair, h: @(p === q)) -> @(p.x === q.x) {{ _ }}
             fn equal(t: &(Flip, u8)) -> @(t.0.a === t.0.b) {{
                 let e = parts(&t, Pair {{ x: t.0.a, y: t.0.b }}, Pair {{ x: t.0.b, y: t.0.a }}, t.1, _, _);
                 first(Pair {{ x: t.0.a, y: t.0.b }}, Pair {{ x: t.0.b, y: t.0.a }}, e)
             }}
             fn absurd() -> @(false) {{
                 let t = (Flip {{ a: 1, b: 2 }}, 3u8);
                 let e = equal(&t);
                 _
             }}"
        ),
        "P0312",
    );
}

#[test]
fn a_law_over_two_models_uses_the_declared_evidence() {
    let source = r#"
use std::logical::{ModelOf, Equiv};
trait View<Q: ?Discard + Model>: Model {
    logic fn view(x: ModelOf<Self>) -> ModelOf<Q>;
}
trait Preserves<Q: ?Discard + Eq>: Eq + View<Q> where ModelOf<Self>: Equiv, ModelOf<Q>: Equiv {
    logic fn preserves(a: ModelOf<Self>, b: ModelOf<Self>, h: @(a == b)) -> @(
        Self::view(a) == Self::view(b)
    );
}
logic fn forward<Q: Eq, K: Preserves<Q>>(a: ModelOf<K>, b: ModelOf<K>, h: @(a == b))
    -> @(<K as View<Q>>::view(a) == <K as View<Q>>::view(b))
    where ModelOf<K>: Equiv, ModelOf<Q>: Equiv
{
    <K as Preserves<Q>>::preserves(a, b, h)
}
"#;
    if let Some(error) = litmus::report(source).all().next() {
        panic!("{}", error.rendered);
    }
    let implied = source
        .replace(" where ModelOf<Self>: Equiv, ModelOf<Q>: Equiv", "")
        .replace("where ModelOf<K>: Equiv, ModelOf<Q>: Equiv", "");
    assert_ne!(source, implied);
    if let Some(error) = litmus::report(&implied).all().next() {
        panic!("{}", error.rendered);
    }
    let converse = source.replace(
        "h: @(a == b))\n    -> @(<K as View<Q>>::view(a) == <K as View<Q>>::view(b))",
        "h: @(<K as View<Q>>::view(a) == <K as View<Q>>::view(b)))\n    -> @(a == b)",
    );
    assert_ne!(source, converse);
    assert!(litmus::report(&converse).all().any(|e| e.code == "P0312"));
    let absent = source.replace("K: Preserves<Q>", "K: Eq + View<Q>");
    assert_ne!(source, absent);
    assert!(litmus::report(&absent).all().any(|e| e.code == "P0203"));
}

#[test]
fn sequence_methods_keep_their_receiver_and_const_arguments() {
    let source = r#"
use std::logical::ModelOf;
trait View<Q: ?Sized + ?Discard + Model>: ?Sized + Model {
    logic fn as_list(x: ModelOf<Self>) -> ModelOf<Q>;
    fn read(&self) -> (r: &Q) gives(@(r === Self::as_list(self)));
}
trait ViewMut<Q: ?Sized + ?Discard + Model>: ?Sized + View<Q> {
    fn edit(&mut self) -> (r: &mut Q)
        gives(@(r === Self::as_list(self)), @(final!(r) === Self::as_list(final!(self))));
}
impl<T: ?Discard> View<[T]> for [T] {
    logic fn as_list(x: ModelOf<Self>) -> ModelOf<[T]> { x }
    fn read(&self) -> (r: &[T]) gives(@(r === unfold!(Self::as_list(self)))) { &self }
}
impl<T: ?Discard> ViewMut<[T]> for [T] {
    fn edit(&mut self) -> (r: &mut [T])
        gives(@(r === unfold!(Self::as_list(self))),
              @(final!(r) === unfold!(Self::as_list(final!(self)))))
    { &mut self }
}
impl<T: ?Discard, const N: usize> View<[T]> for [T; N] {
    logic fn as_list(x: ModelOf<Self>) -> ModelOf<[T]> { x }
    fn read(&self) -> (r: &[T]) gives(@(r === unfold!(Self::as_list(self)))) { self.as_slice() }
}
fn empty() -> usize { let a: [u32; 0] = []; let s = &a.read(); s.len() }
"#;
    if let Some(error) = litmus::report(source).all().next() {
        panic!("{}", error.rendered);
    }
}

#[test]
fn mutable_slice_extent_belongs_to_the_returned_range() {
    let source = r#"
fn lend(s: &mut [u32]) -> (r: &mut [u32])
    gives(@(r.len() === s.len()), @(final!(r).len() === r.len()))
{
    &mut s
}

fn change(s: &mut [u32]) {
    s.reverse();
}

fn caller(a: &mut [u32; 4]) -> (n: usize) gives(@(n === 2)) {
    let part = &mut lend(&mut a[1..3]);
    change(&mut part);
    part.len()
}
"#;
    if let Some(error) = litmus::report(source).all().next() {
        panic!("{}", error.rendered);
    }
    for wrong in [
        source.replace("final!(r).len() === r.len()", "final!(r).len() === 0"),
        source.replace("n === 2", "n === 4"),
    ] {
        assert_ne!(source, wrong);
        assert!(litmus::report(&wrong).all().any(|e| e.code == "P0312"));
    }
}

#[test]
fn slice_trait_arguments_do_not_authorize_whole_value_swaps() {
    let client = r#"
use std::borrow::BorrowMut;
use std::mem::swap;
fn edit<B: BorrowMut<[u32]>>(b: &mut B) {
    let s = &mut b.borrow_mut();
    s.reverse();
}
fn arrays(a: &mut [u32; 2], b: &mut [u32; 2]) {
    edit(&mut a);
    swap(&mut a, &mut b);
}
"#;
    if let Some(error) = litmus::report(client).all().next() {
        panic!("{}", error.rendered);
    }
    let source =
        "use std::mem::swap; fn bad(a: &mut [u32], b: &mut [u32]) { swap(&mut a, &mut b); }";
    let report = litmus::report(source);
    let error = report.all().next().expect("swapped unsized places");
    assert_eq!(error.code, "P0263", "{}", error.rendered);
    assert!(error.rendered.contains("requires a sized type"));
}

#[test]
fn unsized_places_cannot_be_swapped_through_defaults_or_handles() {
    // The default used to exchange slice descriptors. Its postcondition and
    // the fixed extent of the caller's loan then proved 0 === 1.
    let contradiction = r#"
use std::logical::{congr, length, snapshots};
trait Trade: Model {
    fn trade(&mut self, o: &mut Self) gives(@(snap!(final!(self)) === snap!(o))) {
        let old = self; self = o; o = old;
    }
}
impl Trade for [u32] {}

logic fn len_eq(a: Snap<[u32]>, b: Snap<[u32]>, h: @(a === b))
    -> @(length(snapshots<u32>(a)) === length(snapshots<u32>(b)))
{ congr(h, |x: Snap<[u32]>| length(snapshots<u32>(x))) }

fn bad(s: &mut [u32], t: &mut [u32]) gives(@(t.len() === s.len())) {
    let a: Snap<[u32]> = snap!(t);
    s.trade(&mut t);
    let p = len_eq(snap!(s), a, _);
}
fn boom(s: &mut [u32], t: &mut [u32])
    needs(@(s.len() === 2), @(t.len() === 1)) gives(@(0 === 1))
{ bad(&mut s, &mut t); }

"#;
    for source in [
        contradiction,
        "struct Storage<T: ?Sized + ?Discard> { value: T }",
        "fn consumes<T: ?Sized>(value: T) {}",
        "struct W<T> { t: T } struct S<Q: ?Sized> { w: W<Q> }",
        "struct W<T> { t: T } fn bad<Q: ?Sized>(w: &W<Q>) {}",
        "struct W<T: ?Discard> { t: T } fn bad(w: &W<[u32]>) {}",
        "enum Payload<T: ?Sized> { One(T), Empty }",
        &contradiction.replace("Trade: Model", "Trade: ?Sized + Model"),
        r#"
use std::borrow::BorrowMut;
fn trade<Q: ?Discard + Model, A: BorrowMut<Q>, B: BorrowMut<Q>>(a: &mut A, b: &mut B) {
    let x = &mut a.borrow_mut();
    let y = &mut b.borrow_mut();
    let tmp = x; x = y; y = tmp;
}
fn bad(a: &mut [u32; 2], b: &mut [u32; 1]) {
    trade<[u32], [u32; 2], [u32; 1]>(&mut a, &mut b);
}"#,
        r#"
use std::lifetime::{Lifetime, RefMut};
fn hidden<k: Lifetime, Q: ?Discard>(a: &mut RefMut<k, Q>) {}
fn bad<k: Lifetime>(a: &mut RefMut<k, [u32]>) {
    hidden<k, [u32]>(&mut a);
}"#,
        r#"
trait View { type Out: ?Sized + ?Discard; }
fn trade<V: View>(x: &mut V::Out, y: &mut V::Out) {
    let tmp = x; x = y; y = tmp;
}"#,
        r#"
trait View { type Out: ?Discard; }
struct S {}
impl View for S { type Out = [u32]; }
"#,
        r#"
fn inner<T: ?Discard>(a: &mut T, b: &mut T) { let t = a; a = b; b = t; }
fn outer<T: ?Sized + ?Discard>(a: &mut T, b: &mut T) { inner(&mut a, &mut b); }
"#,
    ] {
        let report = litmus::report(source);
        let error = report
            .all()
            .next()
            .unwrap_or_else(|| panic!("accepted {source}"));
        assert_eq!(error.code, "P0263", "{source}\n{}", error.rendered);
    }
}

#[test]
fn maybe_unsized_allows_reads_and_keeps_sized_defaults() {
    let source = r#"
trait Count: ?Sized {
    fn count(&self) -> usize;
    fn twice(&self) -> bool { self.count() == 2 }
}
impl Count for [u32] { fn count(&self) -> usize { self.len() } }
fn count<T: ?Sized + ?Discard + Count>(x: &T) -> bool { x.twice() }
fn reads(s: &[u32]) -> bool { count(&s) }

trait View { type Out: ?Sized + ?Discard; }
struct S {}
impl View for S { type Out = [u32]; }
fn see<V: View>(x: &V::Out) {}
fn through_projection(x: &[u32]) { see<S>(&x); }

trait Trade {
    fn trade(&mut self, o: &mut Self) { let old = self; self = o; o = old; }
}
impl Trade for [u32; 2] {}
fn arrays(a: &mut [u32; 2], b: &mut [u32; 2]) { a.trade(&mut b); }
"#;
    if let Some(error) = litmus::report(source).all().next() {
        panic!("{}", error.rendered);
    }
}

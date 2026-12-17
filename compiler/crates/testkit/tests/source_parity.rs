//! Frozen legacy outcomes survive removal of the old compiler. Compare by
//! input identity so a new failure cannot cancel out a recovered program.
use proverb_testkit::litmus;

#[test]
fn source_parity() {
    let inputs = include_str!("parity/inputs.jsonl")
        .lines()
        .map(|line| serde_json::from_str::<(String, String, String, String)>(line).unwrap())
        .collect::<Vec<_>>();
    assert_eq!(inputs.len(), 1459);
    assert!(inputs.windows(2).all(|pair| pair[0].0 < pair[1].0));
    assert_eq!(inputs.iter().filter(|x| x.1 == "ok").count(), 616);
    // Programs confirmed executable on the old path after the freeze.
    // Keep the original 616/426 denominators reproducible. A rejection
    // here is still a migration gap, even if the frozen stages agree.
    let additional = ["f9834fdf1d24c7b50d8a"]; // nested shared references, M1-82
    for id in additional {
        assert!(inputs.iter().any(|i| i.0 == id && i.1 != "ok"));
    }
    let expected = include_str!("parity/differences.txt");
    let banned = litmus::banned_words(include_str!("../../../../diagnostics/banned-words.txt"))
        .expect("diagnostics/banned-words.txt");
    let diagnostics = std::sync::Mutex::new((0..inputs.len()).map(|_| None).collect::<Vec<_>>());
    let results = proverb_resolve::in_parallel(inputs.len(), 4, |i| {
        let (id, stage, cases, source) = &inputs[i];
        let report = litmus::report(source);
        *diagnostics.lock().unwrap().get_mut(i).unwrap() =
            Some(diagnostic_quality(&report, &banned));
        let result = report.all().next().map(|error| error.rendered.as_str());
        let extra = additional.contains(&id.as_str());
        let difference = match (stage == "ok" || extra, &result) {
            (true, Some(_)) if extra => Some(format!("{id} additional_positive_gap")),
            (true, Some(_)) => Some(format!("{id} legacy_only")),
            (false, None) => Some(format!("{id} chapter13_only")),
            _ => None,
        };
        if let Some(line) = &difference
            && !expected.lines().any(|entry| entry == line)
        {
            eprintln!("{line} {cases} {result:?}");
        }
        let blocker = (stage == "ok" || extra)
            .then(|| {
                report
                    .all()
                    .next()
                    .map(|e| (e.code.clone(), e.message.clone()))
            })
            .flatten();
        (difference, blocker)
    });
    // Each variant contributes only its first diagnostic. A primary
    // test can have several blockers. The groups are for investigation,
    // never grounds for changing a recorded outcome.
    let mut groups = std::collections::BTreeMap::new();
    for ((id, _, origins, _), (_, blocker)) in inputs.iter().zip(&results) {
        if let Some(key) = blocker {
            let (owners, ids) = groups
                .entry(key)
                .or_insert_with(|| (std::collections::BTreeSet::new(), Vec::new()));
            owners.insert(origins.split(" | ").next().unwrap());
            ids.push(id.as_str());
        }
    }
    for ((code, message), (owners, ids)) in groups {
        eprintln!(
            "first diagnostic {code} {message:?} ({} tests, {} inputs) {}",
            owners.len(),
            ids.len(),
            ids.join(" ")
        );
    }
    // One source may appear in several old tests. Assign it to its
    // first recorded origin so shared fixtures and generated variants
    // cannot inflate the number of passing tests.
    let mut by_test = std::collections::BTreeMap::new();
    for ((_, stage, origins, _), (difference, _)) in inputs.iter().zip(&results) {
        if stage == "ok" {
            let primary = origins.split(" | ").next().unwrap();
            *by_test.entry(primary).or_insert(true) &= difference.is_none();
        }
    }
    assert_eq!(by_test.len(), 426);
    for suite in [
        "logical",
        "generic_execution",
        "generics",
        "charter",
        "litmus",
    ] {
        let tests = by_test
            .iter()
            .filter(|(name, _)| name.split([':', '/']).next() == Some(suite));
        let total = tests.clone().count();
        let passed = tests.filter(|(_, ok)| **ok).count();
        eprintln!("{suite} — {passed}/{total} primary tests accepted unchanged");
    }
    let passed = by_test.values().filter(|ok| **ok).count();
    eprintln!("{passed}/426 primary tests accepted unchanged");
    let recovered = inputs
        .iter()
        .zip(&results)
        .filter(|((id, ..), (difference, _))| {
            additional.contains(&id.as_str()) && difference.is_none()
        })
        .count();
    eprintln!(
        "{recovered}/{} additional executable sources accepted",
        additional.len()
    );
    check_diagnostics(&inputs, diagnostics.into_inner().unwrap());
    let observed = results
        .into_iter()
        .filter_map(|(difference, _)| difference)
        .collect::<Vec<_>>();
    let mut changed = false;
    for line in expected.lines() {
        if !observed.iter().any(|entry| entry == line) {
            eprintln!("No longer differs: {line}");
            changed = true;
        }
    }
    assert!(
        !changed && observed.join("\n") == expected.trim_end(),
        "review source parity differences"
    );
}

/// What one input's diagnostics show: the first one's code and line, and
/// every problem with any of them against `design/diagnostics.md`.
struct Quality {
    first: Option<(String, Option<usize>)>,
    problems: Vec<String>,
}

/// A source diagnostic uses only the program's words, never the code
/// reserved for invalid serialized Core, and is located in the program.
/// A compiler bug (P0907) names the broken rule for the report.
fn diagnostic_quality(report: &litmus::Report, banned: &[litmus::Banned]) -> Quality {
    let mut problems = vec![];
    for e in report.all() {
        if e.code == "P0900" {
            problems.push(format!(
                "uses the code of invalid serialized Core: {}",
                e.message
            ));
        }
        if e.code != "P0907" {
            for b in litmus::leaks(&e.prose, banned) {
                problems.push(format!("uses {b:?}: {}", e.message));
            }
        }
    }
    Quality {
        first: report.all().next().map(|e| (e.code.clone(), e.line)),
        problems,
    }
}

/// Every first diagnostic's code and line are recorded, so that a change
/// of either is reviewed (`BLESS=1` re-records `parity/diagnostics.txt`).
/// Expected rejections stopped by an unsupported construct (P0300) or a
/// compiler bug (P0907) have not reached the rule they test.
fn check_diagnostics(inputs: &[(String, String, String, String)], quality: Vec<Option<Quality>>) {
    let mut recorded = String::new();
    let mut problems = vec![];
    let mut kinds = std::collections::BTreeMap::<&str, usize>::new();
    for ((id, stage, ..), q) in inputs.iter().zip(quality) {
        let q = q.unwrap();
        problems.extend(q.problems.iter().map(|p| format!("{id} {p}")));
        if let Some((code, line)) = q.first {
            let line = line.map_or("-".to_owned(), |l| l.to_string());
            recorded.push_str(&format!("{id} {code} {line}\n"));
            if stage != "ok" {
                let kind = match code.as_str() {
                    "P0300" => "unsupported",
                    "P0907" => "compiler bug",
                    _ => "a source diagnostic",
                };
                *kinds.entry(kind).or_default() += 1;
            }
        }
    }
    for (kind, n) in &kinds {
        eprintln!("expected rejections stopped by {kind}: {n}");
    }
    assert!(
        problems.is_empty(),
        "diagnostics below the bar:\n{}",
        problems.join("\n")
    );
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/parity/diagnostics.txt");
    if std::env::var_os("BLESS").is_some() {
        std::fs::write(path, &recorded).unwrap();
        return;
    }
    let expected = std::fs::read_to_string(path).unwrap_or_default();
    if expected != recorded {
        let old: std::collections::BTreeSet<_> = expected.lines().collect();
        let new: std::collections::BTreeSet<_> = recorded.lines().collect();
        for line in old.difference(&new) {
            eprintln!("- {line}");
        }
        for line in new.difference(&old) {
            eprintln!("+ {line}");
        }
        panic!("first diagnostics changed (BLESS=1 re-records parity/diagnostics.txt)");
    }
}

#[test]
fn the_diagnostic_bar_notices_internal_words_and_codes() {
    let banned =
        litmus::banned_words(include_str!("../../../../diagnostics/banned-words.txt")).unwrap();
    let error = |code: &str, message: &str| litmus::Error {
        code: code.into(),
        line: Some(1),
        message: message.into(),
        prose: message.into(),
        rendered: String::new(),
    };
    let report = |e| litmus::Report {
        elaboration: vec![e],
        ..litmus::Report::default()
    };
    let quality = |e| diagnostic_quality(&report(e), &banned).problems.len();
    assert_eq!(
        quality(error(
            "P0300",
            "the compiler does not support this type yet"
        )),
        0
    );
    assert_eq!(quality(error("P0900", "the input is not valid")), 1);
    assert_eq!(quality(error("P0312", "the kernel cannot prove this")), 1);
    assert_eq!(quality(error("P0312", "cannot prove `$fact5`")), 1);
    // a compiler bug names the broken rule for the report
    assert_eq!(
        quality(error("P0907", "rule `core.check.move` did not hold")),
        0
    );
}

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
    for line in include_str!("parity/inputs.jsonl").lines() {
        let (_, _, case, source) =
            serde_json::from_str::<(String, String, String, String)>(line).unwrap();
        let dead = match case.as_str() {
            "logical::proofs_after_zero_code_declarations_and_returns_are_not_omitted" => {
                source.contains("return x;")
            }
            "logical::unreachable_logical_member_calls_are_never_silently_erased" => true,
            "logical::conditional_proof_values_check_every_arm_and_export_only_the_result" => {
                source.contains("return n; prove(false)")
            }
            _ => false,
        };
        if !dead {
            continue;
        }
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
    let inputs = include_str!("parity/inputs.jsonl")
        .lines()
        .map(|line| serde_json::from_str::<(String, String, String, String)>(line).unwrap());
    let mut reviewed = 0;
    for (id, stage, _, source) in inputs {
        let changes = match id.as_str() {
            "7f242ccf78dfd63531f9" => [
                ("let h = prove!(relation(n) === unfold!(relation(n))); ", ""),
                ("n === n", "n === 0"),
                ("@(relation(n))", "@(relation(0))"),
            ],
            "e0536199c2539709439d" => [
                (
                    "rewrite first(n) => (n) using prove!(first(n) === unfold!(first(n))); ",
                    "",
                ),
                (
                    "rewrite second(n) => (first(n)) using prove!(second(n) === unfold!(second(n))); ",
                    "",
                ),
                ("@(second(n) === n)", "@(second(n) === 0)"),
            ],
            _ => continue,
        };
        assert_eq!(stage, "elab");
        let explicit = if id.starts_with("7f242") {
            source.replace("; _", "; rewrite relation(n) => (n === n) using h; _")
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
logic fn choose(n: Nat) -> Nat { if decide!(n === 0) { 42 } else { n } }
logic fn zero() -> @(choose(0) === 42) {
    rewrite choose(0) => (if decide!(0 === 0) { 42 } else { 0 }) using prove!(choose(0) === unfold!(choose(0)));
    _
}
logic fn nonzero() -> @(choose(3) === 3) {
    rewrite choose(3) => (if decide!(3 === 0) { 42 } else { 3 }) using prove!(choose(3) === unfold!(choose(3)));
    _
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
fn an_unsupported_supertrait_cannot_be_dropped() {
    for extra in ["", "struct R { x: u32 } impl RequiresCopy for R {}"] {
        let source = format!("trait RequiresCopy: Copy {{}} {extra}");
        let report = litmus::report(&source);
        assert_eq!(report.front_end.len(), 1, "{source}");
        assert_eq!(report.front_end[0].code, "P0225");
        assert!(
            report.front_end[0]
                .message
                .contains("supertrait prerequisite")
        );
    }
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
        let errors: Vec<_> = report.all().collect();
        assert_eq!(errors.len(), 1, "{original}");
        assert_eq!(errors[0].code, "P0225", "{}", errors[0].rendered);
        assert!(
            errors[0].message.contains("logical signature"),
            "{original}"
        );
    }
    let source = r#"
use std::logical::ModelOf;
logic fn f<T>(x: ModelOf<T>) -> ModelOf<T> { x }
logic fn g(x: u32) -> @(f<u32>(x) === x) {
    rewrite f<u32>(x) => x using prove!(f<u32>(x) === unfold!(f<u32>(x)));
    _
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
    // Logical parameters, borrows and receivers stay as written.
    for accepted in [
        "logic fn f<T: Logical + Copy>(x: T) -> T { x }",
        "logic fn f<T>(_x: &T) -> Nat { 0 }",
        "trait Tr { logic fn f(&self) -> Nat; logic fn g(self) -> Nat; }",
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

/// af1aec used a logical default. A partial explicit argument list must
/// use the default and the declaration must check its class.
#[test]
fn a_logical_default_is_checked_and_can_be_selected() {
    let source = r#"
logic fn keep<A: Logical + Copy, B: Logical + Copy = Nat>(value: B) -> B { value }
logic fn chosen(x: Nat) -> Nat { keep<Nat>(x) }
"#;
    if let Some(error) = litmus::report(source).all().next() {
        panic!("{}", error.rendered);
    }
    for (replacement, code) in [("", "P0201"), (" = bool", "P0225")] {
        let wrong = source.replace(" = Nat", replacement);
        let report = litmus::report(&wrong);
        assert!(report.front_end.iter().any(|e| e.code == code), "{wrong}");
    }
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
        assert!(
            report
                .all()
                .any(|e| e.message.contains("recursive") || e.message.contains("cycle")),
            "{receiver}"
        );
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
        ("(asset, 7, deed, _)", "(asset, 8, deed, _)", "P0312"),
    ] {
        let stale = source.replace(original, replacement);
        assert_ne!(stale, source);
        let report = litmus::report(&stale);
        let error = report.all().next().expect("stale result accepted");
        assert_eq!(error.code, code, "{}", error.rendered);
    }
}

#[test]
fn equality_chains_require_arithmetic_or_an_explicit_proof() {
    for second in ["b === c", "c === b"] {
        let source = format!(
            "logic fn chain<A: Logical + Copy>(a: A, b: A, c: A, ab: @(a === b), bc: @({second})) -> @(a === c) {{ _ }}"
        );
        let report = litmus::report(&source);
        let error = report.all().next().expect("inferred abstract transitivity");
        assert_eq!(error.code, "P0312", "{}", error.rendered);
        let arithmetic = source
            .replace("<A: Logical + Copy>", "")
            .replace(": A", ": Nat");
        if let Some(error) = litmus::report(&arithmetic).all().next() {
            panic!("{}", error.rendered);
        }
    }
}

#[test]
fn an_opaque_application_is_not_a_match_pattern() {
    for (left, right, goal) in [
        ("a === opaque(b)", "opaque(b) === c", "a === c"),
        ("b === opaque(a)", "c === b", "c === opaque(a)"),
    ] {
        let source = format!(
            "logic fn opaque<A: Logical + Copy>(x: A) -> A {{ x }}
             logic fn chain<A: Logical + Copy>(a: A, b: A, c: A, ab: @({left}), bc: @({right})) -> @({goal}) {{ _ }}"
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
        use std::perm::{Asset, Charter, Deed};
        fn relay<R: ?Discard + Charter, key: Asset<R>, other: Asset<R>, stake: R, different: R>(data: u32) -> u32
            needs(held: Deed<R>(key, stake))
            gives(Deed<R>(key, stake))
        { data }
    "#;
    if let Some(error) = litmus::report(source).all().next() {
        panic!("{}", error.rendered);
    }
    for wrong in ["other, stake", "key, different"] {
        let changed = source.replace(
            "gives(Deed<R>(key, stake))",
            &format!("gives(Deed<R>({wrong}))"),
        );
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
        use std::perm::{Asset, Charter, Deed};
        fn relay<R: ?Discard + Charter, key: Asset<R>, stake: R>(data: u32) -> u32
            needs(held: Deed<R>(key, stake))
            gives(Deed<R>(key, stake))
        { data }

        fn forward<C: ?Discard + Charter, chosen: Asset<C>, other: Asset<C>, part: C, different: C>(data: u32) -> u32
            needs(first: Deed<C>(chosen, part), second: Deed<C>(other, part))
            gives(Deed<C>(chosen, part), Deed<C>(other, part))
        {
            let result # saved = relay<C, chosen, part>(data) # (first);
            let valid = Deed<C>::validate(&saved);
            result
        }
    "#;
    for valid in [source.to_string(), source.replace(" # (first)", "")] {
        if let Some(error) = litmus::report(&valid).all().next() {
            panic!("{}", error.rendered);
        }
    }
    for wrong in [
        source.replace("relay<C, chosen, part>", "relay<C, other, part>"),
        source.replace("relay<C, chosen, part>", "relay<C, chosen, different>"),
        source.replace("# (first)", "# (second)"),
    ] {
        assert_ne!(wrong, source);
        let report = litmus::report(&wrong);
        let error = report
            .all()
            .next()
            .unwrap_or_else(|| panic!("accepted {wrong}"));
        assert_eq!(error.code, "P0224", "{}", error.rendered);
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
        .expect("borrowed an immutable deed exclusively");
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
            "let value = relay<R, k>(data) # (held);",
            &format!("let value = {{ let {binding} = relay<R, k>(data) # (held); inner }};"),
        );
        assert_ne!(nested, source);
        let report = litmus::report(&nested);
        let error = report.all().next().expect("returned an out-of-scope deed");
        assert_eq!(error.code, "P0224", "{}", error.rendered);
    }
}

#[test]
fn written_deeds_determine_the_same_asset_across_slots() {
    let source = frozen_source("8e9ce8acd9c21b5142e1");
    if let Some(error) = litmus::report(&source).all().next() {
        panic!("{}", error.rendered);
    }
    let omitted = source.replace("retain(data) # {take: newer}", "retain(data)");
    assert_ne!(omitted, source);
    let report = litmus::report(&omitted);
    let error = report
        .all()
        .next()
        .expect("guessed an index from ambient permissions");
    assert_eq!(error.code, "P0224", "{}", error.rendered);
    assert!(
        error.message.contains("does not determine"),
        "{}",
        error.rendered
    );
    let wrong = source.replace(
        "let result # {second: kept} = pair(value) # {right: older, left: returned};",
        "let (other_key, other) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());
         let result # {second: kept} = pair(value) # {right: other, left: returned};",
    );
    assert_ne!(wrong, source);
    let report = litmus::report(&wrong);
    let error = report
        .all()
        .next()
        .expect("inferred two distinct assets as one");
    assert_eq!(error.code, "P0224", "{}", error.rendered);
}

#[test]
fn ordinary_permission_arguments_respect_order_indices_and_ownership() {
    let source = r#"
        use std::lifetime::{Alive, Lifetime};
        fn inspect<k: Lifetime>(permission: &Alive(k)) -> u32 { 42 }
        fn carry<k: Lifetime>(data: u32, permission: Alive(k)) -> u32 gives(Alive(k)) { data }
        fn relay<k: Lifetime>() -> u32 needs(own: Alive(k)) gives(Alive(k)) {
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
    let duplicate = source
        .replace(
            "data: u32, permission:",
            "data: u32, second: Alive(k), permission:",
        )
        .replace(call, "carry(42, own, own)");
    let after_move = source.replace(call, "let out = carry(42, own); inspect(&own)");
    let reversed = source
        .replace(
            "data: u32, permission: Alive(k)",
            "permission: Alive(k), data: u32",
        )
        .replace(call, "carry(own, inspect(&own))");
    for (bad, code) in [
        (wrong_key, "P0200"),
        (duplicate, "P0224"),
        (after_move, "P0224"),
        (reversed, "P0300"),
    ] {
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
        struct Holder<k: Lifetime> { alive: Alive(k) }
    "#;
    for (body, code) in [
        ("fn lose<k: Lifetime>(own: Alive(k)) -> u32 { 42 }", "P0311"),
        (
            "fn leak<k: Lifetime>(own: &Alive(k)) -> u32 gives(Alive(k)) { 42 }",
            "P0224",
        ),
        (
            "fn pack<k: Lifetime>(alive: Alive(k)) -> Holder<k> gives(Alive(k)) { Holder { alive } }",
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
    let erased = runtime
        .replace("fn send<", "logic fn send<")
        .replace("v: &mut u32, ", "")
        .replace("v = 42;", "")
        .replace("&mut answer, ", "");
    for source in [runtime, erased] {
        let annotated = source.replace(
            "let next =",
            "let (other, extra) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());
    let next: Deed<Piece>(key, Piece::empty()) =",
        );
        assert_ne!(annotated, source);
        if let Some(error) = litmus::report(&annotated).all().next() {
            panic!("{}", error.rendered);
        }
        for bad in [
            annotated.replace("next: Deed<Piece>(key,", "next: Deed<Piece>(other,"),
            source.replace("validate(&next)", "validate(&own)"),
        ] {
            let report = litmus::report(&bad);
            let error = report
                .all()
                .next()
                .unwrap_or_else(|| panic!("accepted {bad}"));
            assert_eq!(error.code, "P0224", "{}", error.rendered);
        }
    }
}

#[test]
fn an_owned_permission_result_moves_the_named_token() {
    let header = "use std::lifetime::{Alive, Lifetime};";
    let choose = "fn choose<k: Lifetime>(flag: bool, token: Alive(k)) -> Alive(k) {
        if flag { return token; }
        token
    }";
    if let Some(error) = litmus::report(&format!("{header}{choose}")).all().next() {
        panic!("{}", error.rendered);
    }
    let paired =
        "fn paired<k: Lifetime>(token: Alive(k), other: Alive(k)) -> Alive(k) gives(Alive(k)) {
        let next = choose(true, token);
        next
    }";
    let valid = format!("{header}{choose}{paired}");
    if let Some(error) = litmus::report(&valid).all().next() {
        panic!("{}", error.rendered);
    }
    // The two remaining tokens have the right type. Neither may
    // silently replace the moved token named by the return expression.
    let stale = paired.replace("        next", "        token");
    assert_ne!(paired, stale);
    for (body, code) in [
        (stale.as_str(), "P0224"),
        (
            "fn leak<k: Lifetime>(token: &Alive(k)) -> Alive(k) { token }",
            "P0224",
        ),
        (
            "fn swap<k: Lifetime, j: Lifetime>(token: Alive(k)) -> Alive(j) { token }",
            "P0200",
        ),
        (
            "fn duplicate<k: Lifetime>(token: Alive(k)) -> Alive(k) {
            let first = choose(true, token);
            let second = choose(false, token);
            second
        }",
            "P0224",
        ),
        (
            "fn lose<k: Lifetime>(token: Alive(k)) -> u32 {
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
    include_str!("parity/inputs.jsonl")
        .lines()
        .map(|line| serde_json::from_str::<[String; 4]>(line).unwrap())
        .find(|input| input[0] == id)
        .unwrap_or_else(|| panic!("missing parity source {id}"))[3]
        .clone()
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
fn a_returned_deed_retains_its_asset_and_moves_once() {
    let source = frozen_source("456a10720f7dcc0f5c5d");
    let annotated = source.replace(
        "let (answer, carried) =",
        "let (other, extra) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());
         let (answer, carried): (u32, Deed<Piece>(place, Piece::empty())) =",
    );
    assert_ne!(source, annotated);
    if let Some(error) = litmus::report(&annotated).all().next() {
        panic!("{}", error.rendered);
    }
    for bad in [
        annotated.replace("Deed<Piece>(place,", "Deed<Piece>(other,"),
        annotated.replace("observe<place>(carried)", "observe<other>(carried)"),
        source.replace("observe<place>(carried)", "observe<place>(original)"),
        source.replace(
            "observe<place>(carried);",
            "observe<place>(carried); let again = observe<place>(carried);",
        ),
    ] {
        expect_source_error(&bad, "P0224");
    }
}

#[test]
fn deed_fields_use_the_enclosing_records_charter_bound() {
    let source = frozen_source("cff0bebefb777738499b");
    let (decl, _) = source.split_once("fn make_wrapped").unwrap();
    // A field's formal parameter is independent of the parameter of
    // the function opening the record. Also open a concrete instance.
    let (_, record) = decl.split_once("struct Wrapped").unwrap();
    let renamed = source.replacen(
        record,
        &record
            .replace("<R:", "<T:")
            .replace("<R>", "<T>")
            .replace("R::", "T::"),
        1,
    );
    let (_, rest) = source.split_once("fn unpack").unwrap();
    let (unpack, _) = rest.split_once("fn main").unwrap();
    let specialized = unpack
        .replace("<R: ?Discard + Charter>", "_piece")
        .replace("<R>", "<Piece>")
        .replace("R::", "Piece::");
    let concrete = source
        .replace("fn main", &format!("fn unpack{specialized}fn main"))
        .replace("unpack<Piece>(wrapped)", "unpack_piece(wrapped)");
    assert!(renamed.contains("struct Wrapped<T:"));
    assert!(concrete.contains("unpack_piece(wrapped)"));
    for good in [decl, &renamed, &concrete] {
        if let Some(error) = litmus::report(good).all().next() {
            panic!("{}", error.rendered);
        }
    }
    expect_source_error(
        &source.replace(
            "let wrapped = Wrapped { asset, owned, value };",
            "let (other, extra) = Deed<R>::create(R::empty(), R::valid_empty());
         let wrapped = Wrapped { asset: other, owned, value };",
        ),
        "P0312",
    );
    for (bad, code) in [
        (
            decl.replace(
                "struct Wrapped<R: ?Discard + Charter>",
                "struct Wrapped<R: ?Discard>",
            ),
            "P0203",
        ),
        (
            decl.replace("asset: Asset<R>,", "asset: Asset<R>, other: Asset<Piece>,")
                .replace("Deed<R>(asset,", "Deed<R>(other,"),
            "P0200",
        ),
    ] {
        assert_ne!(bad, decl);
        let report = litmus::report(&bad);
        let error = report
            .all()
            .next()
            .unwrap_or_else(|| panic!("accepted {bad}"));
        assert_eq!(error.code, code, "{}", error.rendered);
    }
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
logic fn same<R: ?Discard + Charter, k: Asset<R>>(
    first: &Deed<R>(k, R::empty()), second: &Deed<R>(k, R::empty())
) -> @(R::valid(R::empty())) {{
    Deed<R>::validate(&first)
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
            paired.replace("let held = &record.owned;", "let held = record.owned;"),
            "P0224",
        ),
        (
            paired.replace("let held = &record.owned;", "let held = &mut record.owned;"),
            "P0210",
        ),
        (
            paired.replace(
                "let held = &record.owned;",
                "let (other_key, extra) = Deed<R>::create(R::empty(), R::valid_empty());
             let held: Deed<R>(other_key, R::empty()) = &record.owned;",
            ),
            "P0224",
        ),
        (
            source
                .replace(
                    "let extracted = inspect_across_regions",
                    "let loan = &wrapped.owned; let extracted = inspect_across_regions",
                )
                .replace(
                    "if observed == extracted",
                    "let proof = Deed<Piece>::validate(&loan); if observed == extracted",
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
        logic fn relay<k: Lifetime>(own: Alive(k)) -> Alive(k) { own }
        fn terminal<k: Lifetime>(own: Alive(k), flag: bool) -> Alive(k) {
            return match flag {
                true => relay(own),
                false => relay(own)
            };
        }";
    let paired = source
        .replace(
            "own: Alive(k), flag",
            "own: Alive(k), other: Alive(k), flag",
        )
        .replace(
            "flag: bool) -> Alive(k) {",
            "flag: bool) -> Alive(k) gives(Alive(k)) {",
        );
    for good in [source, &paired] {
        if let Some(error) = litmus::report(good).all().next() {
            panic!("{}", error.rendered);
        }
    }
    for bad in [
        source.replace("own: Alive(k), flag", "own: &Alive(k), flag"),
        source.replace(
            "return match flag",
            "let first = relay(own); return match flag",
        ),
        paired.replace(
            "return match flag",
            "let first = relay(own); return match flag",
        ),
    ] {
        expect_source_error(&bad, "P0224");
    }
    expect_source_error(
        &source
            .replace(
                "terminal<k: Lifetime>",
                "terminal<k: Lifetime, j: Lifetime>",
            )
            .replace("flag: bool) -> Alive(k)", "flag: bool) -> Alive(j)"),
        "P0200",
    );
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
        logic fn inspect<k: Lifetime>(own: &Alive(k)) {}";
    let tail = "fn inspect_again<k: Lifetime>(own: &Alive(k)) { inspect(&own) }";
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

#[test]
fn erased_steps_require_evidence_at_each_call_and_return() {
    for (id, before, after, code) in [
        (
            "afd8a6a0018e6e731811",
            "confirm<key, 42>()",
            "confirm<key, 41>()",
            "P0200",
        ),
        (
            "afd8a6a0018e6e731811",
            "confirm<key, 42>() # {held: &deed, evidence: answer()}",
            "confirm<key, 41>() # {held: &deed}",
            "P0312",
        ),
        (
            "ad01358b197693196665",
            "gives(valid: @(Piece::valid(Piece::empty()))",
            "gives(valid: @(0 === 1)",
            "P0312",
        ),
        (
            "da23a25a24c4de5a1837",
            "inspect<key>(&deed);",
            "{ inspect<key>(&deed); }",
            "P0312",
        ),
    ] {
        let source = frozen_source(id);
        assert_eq!(source.matches(before).count(), 1);
        expect_source_error(&source.replace(before, after), code);
    }
}

#[test]
fn step_proof_bindings_follow_the_written_contract() {
    let source = frozen_source("6f914a0a597b233f8196");
    for variant in [
        source.replace("{valid: certified, returned: owned}", "(certified, owned)"),
        source.replace(
            "valid: @(Piece::valid(Piece::empty())), returned: Deed<Piece>(k, Piece::empty())",
            "returned: Deed<Piece>(k, Piece::empty()), valid: @(Piece::valid(Piece::empty()))",
        ),
    ] {
        assert_ne!(variant, source);
        if let Some(error) = litmus::report(&variant).all().next() {
            panic!("{}", error.rendered);
        }
    }
    // The correct proof is available. Search must not replace a written argument.
    let wrong = source
        .replace(
            "logic fn carry",
            "logic fn wrong() -> @(42 === 42) { _ }\nlogic fn carry",
        )
        .replace(
            "held: &owned, valid: certified",
            "held: &owned, valid: wrong()",
        );
    expect_source_error(&wrong, "P0200");
}

#[test]
fn a_logical_deed_wrapper_cannot_be_copied_or_forgotten() {
    let source = frozen_source("a4bb3f83ea8c8ccc3b08");
    let duplicate = source.replace("observe(right)", "let _ = observe(right); observe(right)");
    expect_source_error(&duplicate, "P0310");
    expect_source_error(&source.replace("observe(right)", "data"), "P0311");
}

#[test]
fn packed_proofs_follow_sibling_values_and_pattern_names() {
    let source = frozen_source("57052df55688d9bc976e");
    let renamed = source
        .replace(
            "key, count, check, deed",
            "key, count: n, check: proof, deed",
        )
        .replace(
            "let still_valid",
            "prove(n === 42) by proof; let still_valid",
        );
    let reordered = renamed.replace(
        "key, count: 42, check: count_is_42(), deed",
        "check: count_is_42(), count: 42, key, deed",
    );
    assert_ne!(renamed, reordered);
    for program in [&renamed, &reordered] {
        if let Some(error) = litmus::report(program).all().next() {
            panic!("{}", error.rendered);
        }
        expect_source_error(&program.replace("count: 42,", "count: 41,"), "P0200");
        expect_source_error(
            &program.replace("prove(n === 42)", "prove(n === 43)"),
            "P0200",
        );
    }
}

#[test]
fn indexed_records_require_the_declared_arguments_even_when_unpacked_immediately() {
    let source = frozen_source("658c009df9826864ab95");
    let direct = source
        .replace("let right = forward<k>(right);", "")
        .replace("observe<k>(right)", "let Right { owned } = right; 42");
    for (annotation, code) in [
        ("", "P0201"),
        (": Right", "P0201"),
        (": Right()", "P0201"),
        (": Right(k, k)", "P0201"),
        (": Right(7)", "P0200"),
    ] {
        let bad = direct.replace("let right: Right(k)", &format!("let right{annotation}"));
        expect_source_error(&bad, code);
    }
    let second = source
        .replace(
            "forward<k: Asset<Piece>>",
            "forward<j: Asset<Piece>, k: Asset<Piece>>",
        )
        .replace(
            "let right: Right(k)",
            "let (j, other) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());
             let right: Right(k)",
        )
        .replace("forward<k>(right)", "forward<j, k>(right)");
    if let Some(error) = litmus::report(&second).all().next() {
        panic!("{}", error.rendered);
    }
    expect_source_error(
        &second.replace("observe<k>(right)", "observe<j>(right)"),
        "P0200",
    );
    expect_source_error(
        &second.replace("Right { owned };", "Right { owned: other };"),
        "P0312",
    );
}

#[test]
fn independent_record_indices_survive_moves_and_borrows() {
    let source = frozen_source("ec876f072b76b17504f4");
    // The index does not occur in a field, so omitting it cannot be
    // detected by checking the deed against its siblings.
    let (start, _) = source.split_once("let right = forward<7>").unwrap();
    let missing = start.replace("let right: Right(7)", "let right");
    expect_source_error(
        &format!("{missing}let Right {{ asset, owned }} = right; 42 }}"),
        "P0201",
    );
    // Keep the call well formed so the failure is at the return.
    let wrong_return = source
        .replace("forward<k: Nat>", "forward<k: Nat, j: Nat>")
        .replace("-> Right(k)", "-> Right(j)")
        .replace("forward<7>", "forward<7, 7>");
    expect_source_error(&wrong_return, "P0200");
    // A typed `let` moves a record only to indices proved equal to its
    // own (`perm.index-eq`), and `7 === 8` has no proof.
    let bad = source.replace(
        "let right = forward<7>(right)",
        "let right: Right(8) = right",
    );
    assert_ne!(source, bad);
    expect_source_error(&bad, "P0312");
    let bad = source.replace("let right = forward<7>", "let right: Right(8) = forward<7>");
    assert_ne!(source, bad);
    expect_source_error(&bad, "P0200");
    for member in ["forward", "observe", "check_borrow"] {
        let bad = source.replace(&format!("{member}<7>"), &format!("{member}<8>"));
        assert_ne!(source, bad);
        expect_source_error(&bad, "P0200");
    }
}

#[test]
fn generic_record_packing_checks_both_deed_indices() {
    let source = frozen_source("00c632e62fd81aadd095");
    // The concrete empty stake and the generic dictionary projection
    // agree. The opaque join has no such definitional equality.
    if let Some(error) = litmus::report(&source).all().next() {
        panic!("{}", error.rendered);
    }
    for (index, bad) in [
        (
            "stake",
            source.replace(
                "Deed<R>(k, R::empty())",
                "Deed<R>(k, R::join(R::empty(), R::empty()))",
            ),
        ),
        (
            "asset",
            source.replace(
                "let right: Right<Piece>(k)",
                "let (j, other) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());
             let right: Right<Piece>(j)",
            ),
        ),
    ] {
        let report = litmus::report(&bad);
        let error = report.all().next().expect("accepted the wrong deed");
        assert_eq!(error.code, "P0312", "{}", error.rendered);
        assert!(
            error.rendered.contains(&format!("the {index} of `owned`")),
            "{}",
            error.rendered
        );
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

/// Owner decision 6 finds only facts that are the same on every arrival,
/// and `&&`/`||` reach a loop's exit by separate paths that share none, so
/// a compound `while` condition exports nothing; the owner chose to
/// migrate these programs to a written `gives` with explicit exits
/// (M1-502). The frozen originals keep their legacy-only difference.
#[test]
fn compound_loop_conditions_migrate_to_written_exits() {
    for id in [
        "530d4047aed87cc709cc",
        "f07260c59448f46c5f49",
        "8e7c2137325fbf95c3b8",
        "c732149d9e749d46d09c",
        "8d3fcfea84bcccd2ab18",
        "2beed351135dd251c495",
    ] {
        expect_source_error(&frozen_source(id), "P0312");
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
    let decl = "logic fn same(a: Nat, b: Nat) -> Prop { a === b }\n";
    let accepted = [
        "fn f(x: u32) -> u32 { prove(x === x) by { _ }; x }",
        "fn f(x: u32) -> u32 { prove(same(x, x)) by { rewrite same(x, x) => (x === x) using prove!(same(x, x) === unfold!(same(x, x))); _ }; x }",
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
        "logic fn flip() -> @(forall |x: Nat, y: Nat| x === y ==> y === x) { |x, y, h| { rewrite x => y using h; _ } }",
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
    let old = "{ rewrite (a<=b) => p using e; _ }";
    let new = "{ let w: @(a <= b) = _; rewrite (a<=b) => p using e; _ }";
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
        let unrewritten = migrated.replace("rewrite (a<=b) => p using e; ", "");
        expect_source_error(&unrewritten, "P0312");
    }
}

/// `match p {}` on a proof of `False` is `unreachable` wherever a value or
/// proof is due, a logic fn's result included; on a proof of any other
/// proposition it leaves that proposition's proofs unmatched (M1-609).
#[test]
fn an_empty_match_needs_a_proof_of_false() {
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
        "{decl}fn f(x: Maybe, o: u32) -> u32 {{ rewrite get(x, o) => (match x {{ Maybe::Nothing => o, Maybe::Value(n) => n }}) using prove!(get(x, o) === unfold!(get(x, o))); o }}"
    );
    if let Some(error) = litmus::report(&accepted).all().next() {
        panic!("{accepted}\n{}", error.rendered);
    }
    // another match than the body
    expect_source_error(
        &format!(
            "{decl}fn f(x: Maybe, o: u32) -> u32 {{ rewrite get(x, o) => (match x {{ Maybe::Nothing => o, Maybe::Value(n) => o }}) using prove!(get(x, o) === unfold!(get(x, o))); o }}"
        ),
        "P0200",
    );
}

/// A proof bound from a block whose result is an `if` is the proof each
/// branch gives, as for `let h = if ..` (`logic.kept`, M1-610).
#[test]
fn a_proof_block_ending_in_an_if_takes_each_branch() {
    let decl = "logic fn model(n: Nat) -> Nat { n }\n\
        fn learn(n: u32) -> u32 gives(@(model(n) === n)) { rewrite model(n) => n using prove!(model(n) === unfold!(model(n))); n }\n";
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
            include_str!("parity/migrated/356c8dbef6047852c983.prvb"),
            "P0224",
        ),
        (
            "fe97e0d42ebceae928bb",
            include_str!("parity/migrated/fe97e0d42ebceae928bb.prvb"),
            "P0224",
        ),
        (
            "41bf80f591483603fdfa",
            include_str!("parity/migrated/41bf80f591483603fdfa.prvb"),
            "P0312",
        ),
        (
            "71227dc1f15532e6fe16",
            include_str!("parity/migrated/71227dc1f15532e6fe16.prvb"),
            "P0312",
        ),
        (
            "f001403e3e3ba7fb2168",
            include_str!("parity/migrated/f001403e3e3ba7fb2168.prvb"),
            "P0312",
        ),
        (
            "ef3cde39fb41a72eafdc",
            include_str!("parity/migrated/ef3cde39fb41a72eafdc.prvb"),
            "P0300",
        ),
        (
            "a123ebf148e8d2671a69",
            include_str!("parity/migrated/a123ebf148e8d2671a69.prvb"),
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
    let law = include_str!("parity/migrated/41bf80f591483603fdfa.prvb");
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
    let learn = "logic fn model(n: Nat) -> Nat { n } fn learn(n: u32) -> u32 gives(@(model(n) === n)) { rewrite model(n) => n using prove!(model(n) === unfold!(model(n))); n }";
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
             rewrite same(n, n) => (n === n) using prove!(same(n, n) === unfold!(same(n, n))); take({arg}, h) }}"
        )
    };
    expect_accepted(&law("n"));
    expect_source_error(&law("n + 1"), "P0312");
    expect_accepted(
        "logic fn id(n: Nat) -> Nat { n } logic fn refl(n: Nat) -> @(n === n) { _ } \
         logic fn law(n: Nat) -> @(n === n) { rewrite id(n) => (n) using prove!(id(n) === unfold!(id(n))); refl(id(n)) }",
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
             logic fn refl(a: ModelOf<Self>) -> @(Self::same(a, a)) {{ rewrite Self::same(a, a) => (a === a) using prove!(Self::same(a, a) === unfold!(Self::same(a, a))); _ }} \
             logic fn keep(a: ModelOf<Self>, h: @(Self::same(a, a))) -> @(Self::same(a, a)) {{ h }} \
             logic fn same(a: ModelOf<Self>, b: ModelOf<Self>) -> Prop {{ a === b }} \
             fn identity(x: u32) -> (r: u32) gives(@(Self::same(x, r) && {second})) {{ \
             rewrite Self::same(x, x) => (x === x) using prove!(Self::same(x, x) === unfold!(Self::same(x, x))); x }} }}"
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
             let alias = {value}; rewrite identity(alias) => (alias) using prove!(identity(alias) === unfold!(identity(alias))); _ }}"
        )
    };
    expect_accepted(&alias("n"));
    expect_source_error(&alias("n + 1"), "P0312");
    expect_accepted(
        "logic fn identity(n: Nat) -> Nat { n } logic fn law() -> @(identity(1) === 1) { \
         rewrite identity(0 + 1) => 1 using prove!(identity(0 + 1) === unfold!(identity(0 + 1))); _ }",
    );
}

/// `prove(P);` as a statement adds the fact `P`, which a later rewrite
/// moves as it moves a named proof (`logic.rewrite.compare`).
#[test]
fn an_unnamed_proved_fact_is_moved_along_a_rewrite() {
    let law = |fact: &str| {
        format!(
            "logic fn t(a: Nat, b: Nat, p: Prop, h: @(a < b), e: @((a <= b) === p)) -> @p {{ \
             prove({fact}); rewrite (a <= b) => p using e; _ }}"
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

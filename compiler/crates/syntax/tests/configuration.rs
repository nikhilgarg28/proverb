use proverb_syntax::configuration::{Atom, Configuration, select};
use proverb_syntax::{Kind, parse, parse_module};

fn configuration(enabled: &[Atom]) -> Configuration {
    Configuration {
        declared: [
            Atom::Flag("test".into()),
            Atom::Value("mode".into(), "fast".into()),
        ]
        .into(),
        enabled: enabled.iter().cloned().collect(),
    }
}

#[test]
fn selection_retains_spans_and_checks_excluded_predicates() {
    let text = r###"
#[cfg_attr(true, cfg(false))]
fn absent() { #[cfg(any(true, typo))] missing(); }
#[cfg(mode = r##"fast"##)]
fn f(a: u32) -> bool {
    #[cfg(false)] missing();
    g(a, #[cfg(false)] Missing, a);
    cfg!(not(test,),)
}
"###;
    let parsed = select(
        parse_module(text),
        text,
        &configuration(&[Atom::Value("mode".into(), "fast".into())]),
    );
    assert_eq!(parsed.diags.len(), 1, "{:?}", parsed.diags);
    assert!(parsed.diags[0].message.contains("typo"));
    let tree = parsed.tree.dump(text);
    assert!(!tree.contains("absent") && !tree.contains("missing") && !tree.contains("Missing"));
    assert!(parsed.tree.tokens().any(|token| token.kind == Kind::True));
    assert_eq!(
        parsed
            .tree
            .tokens()
            .filter(|token| token.kind == Kind::Comma)
            .count(),
        1
    );
}

#[test]
fn a_test_marker_selects_only_test_builds() {
    let text = "#[test]\nfn hidden() {}\nfn ordinary() {}";
    for test in [false, true] {
        let enabled = if test {
            vec![Atom::Flag("test".into())]
        } else {
            vec![]
        };
        let parsed = select(parse(text), text, &configuration(&enabled));
        assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
        let tree = parsed.tree.dump(text);
        assert!(tree.contains("ordinary"));
        assert_eq!(tree.contains("hidden"), test);
    }
}

/// `cfg.placement` (RFC 0050 C1′): a gate inside a signature is an error in
/// every configuration, written or supplied; the contents of a body and an
/// impl's members may be gated.
#[test]
fn a_gate_inside_a_signature_is_an_error() {
    let rejected = [
        ("fn f(x: u32, #[cfg(test)] y: u32) {}", "a parameter"),
        ("fn f<#[cfg(test)] T>() {}", "a generic parameter"),
        ("struct S { a: u32, #[cfg(test)] b: u32 }", "a field"),
        ("struct S(u32, #[cfg(test)] u8);", "a field"),
        ("enum E { A, #[cfg(test)] B }", "a variant"),
        (
            "trait T { #[cfg(test)] fn m(&self); }",
            "a member of a trait",
        ),
        ("type T = (u32, #[cfg(test)] u8);", "an element of a type"),
        (
            "struct S { #[cfg_attr(test, cfg(not(test)))] a: u32 }",
            "a field",
        ),
        (
            "fn outer() { fn inner(#[cfg(test)] x: u32) {} }",
            "a parameter",
        ),
    ];
    for (text, part) in rejected {
        for test in [false, true] {
            let enabled = if test {
                vec![Atom::Flag("test".into())]
            } else {
                vec![]
            };
            let parsed = select(parse_module(text), text, &configuration(&enabled));
            assert!(
                parsed.diags.len() == 1
                    && parsed.diags[0].code == proverb_syntax::codes::SIGNATURE_GATE
                    && parsed.diags[0].primary.text == format!("gates {part}"),
                "{text}: {:?}",
                parsed.diags
            );
        }
    }
    let accepted = [
        "fn f() { #[cfg(test)] g(); let t: (u32, #[cfg(test)] u8) = (1u32, #[cfg(test)] 2u8); }",
        "impl S { #[cfg(test)] fn m(&self) {} }",
        "fn f() -> S { S { a: 0u32, #[cfg(test)] b: 1u32 } }",
        "fn f() { let c = |#[cfg(test)] x: u32| 0u32; }",
        "#[cfg(test)] fn f(x: u32) {}",
    ];
    for text in accepted {
        let parsed = select(parse_module(text), text, &configuration(&[]));
        assert!(
            !parsed
                .diags
                .iter()
                .any(|d| d.code == proverb_syntax::codes::SIGNATURE_GATE),
            "{text}: {:?}",
            parsed.diags
        );
    }
}

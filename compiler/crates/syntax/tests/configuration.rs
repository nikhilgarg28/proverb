use proverb_syntax::configuration::{Atom, Configuration, select};
use proverb_syntax::{Kind, parse};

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
fn f(a: u32, #[cfg(false)] b: Missing, c: u32) -> bool {
    #[cfg(false)] missing();
    cfg!(not(test,),)
}
"###;
    let parsed = select(
        parse(text),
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

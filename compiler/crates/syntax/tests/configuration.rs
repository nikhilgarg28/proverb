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

#[test]
fn ordinary_subtrees_keep_their_spans_and_rebase_after_selection() {
    let prefix = "#[cfg(false)] fn removed() {} ";
    let ordinary = "fn keep(n: u32) -> u32 { let m = n; m } struct S { x: u32 }";
    let plain = format!("{}{ordinary}", " ".repeat(prefix.len()));
    let mixed = format!("{prefix}{ordinary}");
    let expected = parse_module(&plain);
    let shape = |tree: &proverb_syntax::tree::Tree| {
        tree.all()
            .skip(1)
            .map(|n| (n.kind(), n.span(), n.end_index()))
            .collect::<Vec<_>>()
    };
    let before = shape(&expected.tree);
    assert!(!before.is_empty());
    for source in [&plain, &mixed] {
        let got = select(parse_module(source), source, &configuration(&[]));
        assert!(got.diags.is_empty(), "{:?}", got.diags);
        assert_eq!(shape(&got.tree), before);
    }
}

#[test]
fn an_ordinary_neighbor_does_not_hide_a_nested_configuration() {
    let text = "fn first() {} fn flag() -> bool { cfg!(test) } fn last() {}";
    for (enabled, kind) in [
        (vec![], Kind::False),
        (vec![Atom::Flag("test".into())], Kind::True),
    ] {
        let got = select(parse_module(text), text, &configuration(&enabled));
        assert!(got.diags.is_empty());
        assert_eq!(got.tree.tokens().filter(|t| t.kind == kind).count(), 1);
        assert_eq!(
            got.tree
                .root()
                .children()
                .filter(|n| n.kind() == Kind::FnItem)
                .count(),
            3
        );
    }
}

#[test]
fn raw_parse_cache_cannot_drop_a_selected_declarations_ordinal() {
    let text = "#[cfg(false)] fn same() {} fn same() {}";
    let bytes = parse_module(text).encode_clean().unwrap();
    let raw = proverb_syntax::Parsed::decode_clean(text, &bytes).unwrap();
    let selected = select(raw, text, &configuration(&[]));
    assert!(selected.diags.is_empty());
    let start = selected
        .tree
        .root()
        .child(Kind::FnItem)
        .unwrap()
        .span()
        .start;
    assert_eq!(
        proverb_syntax::identity::ordinal(selected.ordinals.as_ref().unwrap(), start),
        1
    );
    assert!(selected.encode_clean().is_none());
}

/// The tree of a body after selection. `cfg!(test)` is false.
fn body(text: &str) -> (String, Vec<proverb_syntax::Diagnostic>) {
    let text = format!("fn f() {{ {text} }}");
    let parsed = select(parse_module(&text), &text, &configuration(&[]));
    (parsed.tree.dump(&text), parsed.diags)
}

#[test]
fn an_if_on_cfg_keeps_one_branch() {
    // each names the branches that stay
    for (text, kept) in [
        ("if cfg!(test) { a() } else { b() }", "b"),
        ("if cfg!(true) { a() } else { b() }", "a"),
        ("if !cfg!(test) { a() } else { b() }", "a"),
        ("if !(cfg!(true)) { a() } else { b() }", "b"),
        ("if (cfg!(true) && !cfg!(test)) { a() } else { b() }", "a"),
        ("if cfg!(test) { a() }", ""),
        (
            "if cfg!(true) && cfg!(test) && on { a() } else { b() }",
            "b",
        ),
        (
            "if cfg!(true) && (cfg!(test) && on) { a() } else { b() }",
            "b",
        ),
        ("if cfg!(test) { a() } else if cfg!(true) { b() }", "b"),
        ("if cfg!(test) { a() } else if cfg!(test) { b() }", ""),
        (
            "if cfg!(test) { a() } else if cfg!(true) { b() } else { c() }",
            "b",
        ),
        (
            "if cfg!(true) && on { a() } else if cfg!(true) { b() }",
            "ab",
        ),
        (
            "if cfg!(test) { a() } else if on { b() } else { c() }",
            "bc",
        ),
        // the `if` stays, so both are checked
        ("if cfg!(true) { a() }", "a"),
        ("if cfg!(true) && on { a() } else { b() }", "ab"),
        ("if on && cfg!(test) { a() } else { b() }", "ab"),
        ("if cfg!(test) || on { a() } else { b() }", "ab"),
        ("if h: cfg!(test) { a() } else { b() }", "ab"),
        ("if on { a() } else if cfg!(true) { b() }", "ab"),
        ("while cfg!(test) { a() }", "a"),
    ] {
        let (tree, diags) = body(text);
        assert!(diags.is_empty(), "{text}: {diags:?}");
        let calls: String = ["a", "b", "c"]
            .into_iter()
            .filter(|f| {
                tree.contains(&format!("Ident \"{f}\"")) || tree.contains(&format!("Ident {f}"))
            })
            .collect();
        assert_eq!(calls, kept, "{text}: {tree}");
    }
}

#[test]
fn predicates_that_are_left_out_are_checked() {
    let text = "if cfg!(test) { cfg!(typo); } else if cfg!(true) { a() } else { cfg!(slip); }";
    let (_, diags) = body(text);
    let found: Vec<_> = diags.iter().map(|d| d.message.as_str()).collect();
    assert_eq!(found.len(), 2, "{found:?}");
    assert!(found[0].contains("typo") && found[1].contains("slip"));
    // and those of the test itself once, with both branches kept
    let (tree, diags) = body("if cfg!(typo) { a() } else { b() }");
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert!(tree.contains("IfExpr"));
}

#[test]
fn a_signature_has_no_cfg() {
    for text in [
        "fn f(a: u32) -> (r: u32) gives(@(cfg!(test) ==> r === a)) { a }",
        "fn f(a: u32) -> (r: u32) gives(@(if cfg!(test) { r === a } else { true })) { a }",
        "fn f() needs(@({ cfg!(test) })) {}",
        "struct Row { cells: u32, few: @(cfg!(test) ==> cells === 4) }",
        "fn f() { fn g() needs(@(cfg!(test))) {} }",
        "const SIZE: [u8; if cfg!(test) { 1 } else { 2 }] = x;",
        "prop P(n: Nat) { A => { cfg!(test) } }",
    ] {
        let parsed = select(parse_module(text), text, &configuration(&[]));
        assert_eq!(parsed.diags.len(), 1, "{text}: {:?}", parsed.diags);
        let gate = proverb_syntax::codes::SIGNATURE_GATE;
        assert_eq!(parsed.diags[0].code, gate, "{text}");
    }
    // the value of a constant may ask, and has no `if` that is selected
    let text = "const SIZE: u32 = if cfg!(test) { 1 } else { 2 };";
    let parsed = select(parse_module(text), text, &configuration(&[]));
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
    assert!(parsed.tree.dump(text).contains("IfExpr"));
}

#[test]
fn fixed_layouts_are_checked_on_the_declaration() {
    let text = "#[repr(C)] union U { Byte(u8), Word(u32) }
        #[repr(transparent)] struct Id { value: u32 }
        #[repr(C, align(A))] struct Row<const A: usize> { key: Id }";
    let parsed = select(parse(text), text, &configuration(&[]));
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
    assert!(parsed.tree.dump(text).contains("ReprAlign"));
    for bad in [
        "#[repr(C)] #[repr(transparent)] struct Row { key: u32 }",
        "#[repr(align(4))] #[repr(C)] struct Row { key: u32 }",
        "#[repr(transparent)] union U { Word(u32) }",
        "#[repr(C, align(4))] union U { Word(u32) }",
        "#[repr(C)] enum Tag { A, B }",
        "#[repr(C, packed)] struct Row { key: u32 }",
    ] {
        let parsed = select(parse(bad), bad, &configuration(&[]));
        assert_eq!(parsed.diags.len(), 1, "{bad}: {:?}", parsed.diags);
        assert_eq!(parsed.diags[0].code, proverb_syntax::codes::REPR);
    }
}

#[test]
fn proof_field_checks_survive_selection_as_expressions() {
    let src = "struct Span { lo: u32, hi: u32, #[check(lo <= hi)] ordered: @(lo <= hi) }";
    let selected = select(parse(src), src, &configuration(&[]));
    assert!(selected.diags.is_empty(), "{:?}", selected.diags);
    let field = selected
        .tree
        .root()
        .child(Kind::StructItem)
        .unwrap()
        .child(Kind::FieldList)
        .unwrap()
        .children()
        .filter(|f| f.kind() == Kind::Field)
        .nth(2)
        .unwrap();
    let attr = field.child(Kind::Attr).unwrap();
    assert!(proverb_syntax::decreases_measure(attr).is_none());
    assert!(
        attr.child(Kind::FieldCheck)
            .unwrap()
            .child(Kind::BinExpr)
            .is_some()
    );

    for malformed in ["#[check()]", "#[check(a) extra]", "#[check(a, b)]"] {
        let source = format!("struct Bad {{ a: bool, {malformed} h: @(a) }}");
        assert!(!parse(&source).diags.is_empty(), "{source}");
    }
    for (source, reason) in [
        ("#[check(true)] fn f() {}", "this is not a proof field"),
        (
            "struct Bad { #[check(false)] n: u8 }",
            "this is not a proof field",
        ),
        (
            "struct Bad { #[check(true)] #[check(true)] h: @(1 === 1) }",
            "a second `#[check]` here",
        ),
    ] {
        let selected = select(parse(source), source, &configuration(&[]));
        assert_eq!(selected.diags.len(), 1, "{source}: {:?}", selected.diags);
        let d = &selected.diags[0];
        assert_eq!(d.code, proverb_syntax::codes::BYTE_DERIVE);
        assert_eq!(d.primary.text, reason);
    }
}

#[test]
fn the_selected_statements_stand_in_asm_code() {
    let shape = |text: &str| {
        let text = format!("asm x86_64 {{ {text} rax.get() }}");
        let (tree, diags) = body(&text);
        assert!(diags.is_empty(), "{text}: {diags:?}");
        let words = ["one", "two", "three", "IfExpr", "BranchOpen", "BranchClose"];
        let lines = tree.lines().filter(|l| !l.contains("LeftOut"));
        let found = lines.filter_map(|l| words.into_iter().find(|w| l.contains(w)));
        found.collect::<Vec<_>>().join(" ")
    };
    for (text, expected) in [
        (
            "if cfg!(true) { one(); two(); } three();",
            "BranchOpen one two BranchClose three",
        ),
        ("if cfg!(test) { one(); } three();", "three"),
        (
            "if cfg!(test) { one(); } else { two(); } three();",
            "BranchOpen two BranchClose three",
        ),
        (
            "if cfg!(test) { one(); } else if !cfg!(test) { two(); } three();",
            "BranchOpen two BranchClose three",
        ),
        (
            "if cfg!(true) { one(); if cfg!(true) { two(); } }",
            "BranchOpen one BranchOpen two BranchClose BranchClose",
        ),
        // no `if` that stays may stand in asm code, which is reported later
        ("if on { one(); }", "IfExpr one"),
        ("if cfg!(true) && on { one(); }", "IfExpr one"),
    ] {
        assert_eq!(shape(text), expected, "{text}");
    }
}

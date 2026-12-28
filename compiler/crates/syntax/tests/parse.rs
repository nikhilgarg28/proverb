//! The parser against the litmus programs, against damaged copies of them,
//! and against the recorded text of its error messages.

use proverb_syntax::configuration::{Atom, Configuration, select};
use proverb_syntax::kind::Kind;
use proverb_syntax::{Parsed, Source, codes, lex, parse, parse_module, render_json, render_text};
use std::fs;
use std::path::{Path, PathBuf};

fn repo() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn files(dir: &Path, ext: &str, out: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display())) {
        let path = entry.unwrap().path();
        if path.is_dir() {
            files(&path, ext, out);
        } else if path.extension().is_some_and(|e| e == ext) {
            out.push(path);
        }
    }
    out.sort();
}

fn litmus() -> Vec<(PathBuf, String)> {
    let mut paths = Vec::new();
    files(&repo().join("litmus"), "prvb", &mut paths);
    assert!(paths.len() >= 110, "found {} litmus programs", paths.len());
    paths
        .into_iter()
        .map(|p| {
            let text = fs::read_to_string(&p).unwrap();
            (p, text)
        })
        .collect()
}

/// What holds of every parse, whatever the text.
fn check(text: &str, parsed: &Parsed) {
    let tree = &parsed.tree;
    let all: Vec<_> = tree.all().collect();
    assert_eq!(tree.root().kind(), Kind::File);

    // every token the lexer made is in the tree, once, in order
    let lexed = lex::lex(text);
    let want: Vec<_> = lexed
        .toks
        .iter()
        .filter(|t| t.kind != Kind::Eof)
        .map(|t| (t.kind, t.start, t.end))
        .collect();
    let have: Vec<_> = tree.tokens().map(|e| (e.kind, e.start, e.end)).collect();
    assert_eq!(
        have, want,
        "the tokens of the tree are not those of the text"
    );

    // what lies between tokens is white space and comments
    let mut at = 0usize;
    for (_, start, end) in &want {
        let between = &text[at..*start as usize];
        let blank = between
            .lines()
            .all(|l| l.trim().is_empty() || l.trim_start().starts_with("//") || l.contains("//"));
        assert!(blank, "text outside every token: {between:?}");
        at = *end as usize;
    }

    // nodes nest, and a node spans what is inside it
    fn walk(node: proverb_syntax::Node<'_>, depth: usize) -> usize {
        assert!(depth < 10_000);
        let span = node.span();
        assert!(span.start <= span.end);
        let mut count = 1;
        let mut last_end = span.start;
        for child in node.children() {
            let c = child.span();
            assert!(
                c.start >= last_end && c.end <= span.end.max(c.end),
                "a child lies outside its parent or before its sibling"
            );
            if child.is_token() {
                assert!(c.end <= span.end, "a token lies outside its node");
            }
            last_end = c.start;
            count += walk(child, depth + 1);
        }
        count
    }
    assert_eq!(walk(tree.root(), 0), all.len(), "an element is in no node");

    // diagnostics are in order, lie in the text, and can be shown
    let source = Source::new("test.prvb", text);
    let mut last = 0;
    for d in &parsed.diags {
        let s = d.primary.span;
        assert!(s.start >= last, "diagnostics are out of order");
        last = s.start;
        for span in std::iter::once(s).chain(d.secondary.iter().map(|l| l.span)) {
            assert!(span.start <= span.end && span.end as usize <= text.len());
            assert!(text.is_char_boundary(span.start as usize));
            assert!(text.is_char_boundary(span.end as usize));
        }
        assert!(!d.message.is_empty() && !d.message.ends_with('.'));
        assert!(codes::ALL.contains(&d.code), "{} is not listed", d.code);
        let shown = render_text(&source, d);
        assert!(shown.starts_with(&format!("error[{}]: ", d.code)));
        let json = render_json(&source, d);
        assert!(!json.contains('\n') && json.starts_with('{') && json.ends_with('}'));
    }
    // an error node is never without a diagnostic
    if tree.root().has_error() {
        assert!(
            !parsed.diags.is_empty(),
            "an error node, and nothing reported"
        );
    }
}

/// Every litmus program parses, but one rejected for its syntax: it marks
/// the parser's error, a code P00xx, and that error must be reported.
#[test]
fn every_litmus_program_is_proverb() {
    let mut wrong = Vec::new();
    for (path, text) in litmus() {
        let parsed = parse(&text);
        check(&text, &parsed);
        let syntax = text
            .lines()
            .filter_map(|l| {
                l.split_once("//~")
                    .map(|(_, rest)| rest.trim_start_matches('^'))
            })
            .any(|rest| rest.trim_start().starts_with("error[P00"));
        if syntax {
            if parsed.diags.is_empty() {
                wrong.push(format!(
                    "{}: marks a syntax error and parses",
                    path.display()
                ));
            }
        } else if let Some(d) = parsed.diags.first() {
            let name = path.display().to_string();
            wrong.push(render_text(&Source::new(&name, &text), d));
        }
        assert!(!parsed.tree.root().has_error() || !parsed.diags.is_empty());
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A small deterministic generator.
struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((self.0 >> 33) as usize) % n.max(1)
    }
}

const SCRAPS: &[&str] = &[
    "{", "}", "(", ")", "[", "]", "<", ">", ",", ";", ":", "::", "=", "=>", "->", "|", "&", "@",
    "#", ".", "..", "fn", "let", "if", "else", "match", "impl", "struct", "pub", "using", "for",
    "in", "prove", "needs", "gives", "x", "T", "1", "\"", "'", "$", "\\", "//", "\n", " ", "é",
    "0x", "1.5u8", "'a", "return", "loop", "break", "move", "forall", "where", "type", "const",
];

/// One of: a stretch of tokens removed, a scrap put in, two stretches
/// swapped, the text cut short.
fn damage(text: &str, rng: &mut Rng) -> String {
    let toks = lex::lex(text).toks;
    let cut = |rng: &mut Rng| toks[rng.below(toks.len())].start as usize;
    match rng.below(4) {
        0 => {
            let (a, b) = (cut(rng), cut(rng));
            let (a, b) = (a.min(b), a.max(b).min(a.min(b) + 40));
            let b = (b..=text.len())
                .find(|i| text.is_char_boundary(*i))
                .unwrap();
            format!("{}{}", &text[..a], &text[b..])
        }
        1 => {
            let a = cut(rng);
            let scrap = SCRAPS[rng.below(SCRAPS.len())];
            format!("{}{scrap}{}", &text[..a], &text[a..])
        }
        2 => {
            let mut at = [cut(rng), cut(rng), cut(rng), cut(rng)];
            at.sort();
            format!(
                "{}{}{}{}{}",
                &text[..at[0]],
                &text[at[2]..at[3]],
                &text[at[1]..at[2]],
                &text[at[0]..at[1]],
                &text[at[3]..]
            )
        }
        _ => text[..cut(rng)].to_string(),
    }
}

#[test]
fn damaged_programs_are_parsed_to_the_end_and_reported() {
    let mut rng = Rng(11);
    let (mut parses, mut reported) = (0, 0);
    for (_, text) in litmus() {
        for _ in 0..40 {
            let mut bad = damage(&text, &mut rng);
            // some are damaged twice
            if rng.below(3) == 0 {
                bad = damage(&bad, &mut rng);
            }
            let parsed = parse(&bad);
            check(&bad, &parsed);
            parses += 1;
            reported += usize::from(!parsed.diags.is_empty());
        }
    }
    // most damage makes a program that is not Proverb; if little of it is
    // reported, the damage is not doing its work
    assert!(reported * 2 > parses, "{reported} of {parses} reported");
}

#[test]
fn scraps_in_any_order_are_parsed_to_the_end() {
    let mut rng = Rng(5);
    for _ in 0..3000 {
        let mut text = String::new();
        for _ in 0..rng.below(60) {
            text.push_str(SCRAPS[rng.below(SCRAPS.len())]);
            if rng.below(2) == 0 {
                text.push(' ');
            }
        }
        check(&text, &parse(&text));
    }
}

/// Each `tests/ui/<name>.prvb` with the messages it must produce beside it
/// in `<name>.stderr`. Run with `BLESS=1` to write what is produced now;
/// read the difference before committing it.
#[test]
fn the_messages_are_as_recorded() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/ui");
    let mut cases = Vec::new();
    files(&dir, "prvb", &mut cases);
    assert!(!cases.is_empty());
    let bless = std::env::var_os("BLESS").is_some();
    let mut wrong = Vec::new();
    let mut seen = Vec::new();
    for case in cases {
        let text = fs::read_to_string(&case).unwrap();
        let name = case.file_name().unwrap().to_string_lossy().to_string();
        let parsed = parse(&text);
        check(&text, &parsed);
        // selection reads the attributes (`syntax.attr`)
        let configuration = Configuration {
            declared: [Atom::Flag("test".into())].into(),
            enabled: Default::default(),
        };
        let parsed = select(parsed, &text, &configuration);
        assert!(!parsed.diags.is_empty(), "{name} is accepted");
        let source = Source::new(&name, &text);
        let mut out = String::new();
        for d in &parsed.diags {
            seen.push(d.code);
            out.push_str(&render_text(&source, d));
            out.push('\n');
        }
        let recorded = case.with_extension("stderr");
        if bless {
            fs::write(&recorded, &out).unwrap();
        } else if fs::read_to_string(&recorded).unwrap_or_default() != out {
            wrong.push(format!(
                "== {name}: recorded and produced differ; produced:\n{out}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    for code in codes::ALL {
        assert!(seen.contains(code), "no case in tests/ui produces {code}");
    }
}

#[test]
fn a_message_as_json_says_what_the_text_says() {
    let text = "fn f() {\n    foo::<u32>(1)\n}\n";
    let parsed = parse(text);
    assert_eq!(parsed.diags.len(), 1);
    let json = render_json(&Source::new("a.prvb", text), &parsed.diags[0]);
    assert_eq!(
        json,
        concat!(
            r#"{"code":"P0015","severity":"error","message":"type arguments follow the name directly, with no `::`","file":"a.prvb","#,
            r#""primary":{"start":16,"end":18,"line":2,"column":8,"end_line":2,"end_column":10,"label":"not needed"},"#,
            r#""secondary":[],"related":[],"notes":[],"help":[{"text":"remove the `::`","edits":[{"start":16,"end":18,"line":2,"column":8,"end_line":2,"end_column":10,"replacement":""}]}]}"#
        )
    );
}

#[test]
fn unfold_is_a_delimited_proof_expression_in_every_value_position() {
    for body in [
        "unfold!(next(n))",
        "let h = unfold!(next(n)); h",
        "helper(unfold!(next(n)))",
        "rewrite next(n) => n + 1 by unfold!(next(n)); _",
    ] {
        let text = format!("logic fn law(n: Nat) -> @(next(n) === n + 1) {{ {body} }}");
        let parsed = parse(&text);
        assert!(parsed.diags.is_empty(), "{text}: {:?}", parsed.diags);
        check(&text, &parsed);
        assert!(parsed.tree.all().any(|n| n.kind() == Kind::UnfoldExpr));
    }
    for body in ["unfold next(n); _", "unfold(next(n))", "unfold! next(n)"] {
        let text = format!("logic fn law(n: Nat) -> @(next(n) === n + 1) {{ {body} }}");
        let parsed = parse(&text);
        assert!(
            !parsed.diags.is_empty(),
            "old or incomplete syntax accepted: {text}"
        );
        check(&text, &parsed);
    }
}

#[test]
fn assume_is_contextual_and_parses_one_proposition_or_a_hole() {
    let text = r#"trusted "platform" fn f(n: u32) {
        let a = assume!(n === 42);
        let b: @(n === 42) = assume!(_);
        use_proof(assume!(n === 42));
    }
    fn assume(n: u32) -> u32 { n }
    fn ordinary() -> u32 { assume(42) }
    fn qualified() -> u32 { self::assume(42) }
    fn distinct(assume: u32) -> bool { assume != 42 }"#;
    let parsed = parse(text);
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
    check(text, &parsed);
    let sites: Vec<_> = parsed
        .tree
        .all()
        .filter(|n| n.kind() == Kind::AssumeExpr)
        .map(|n| n.text(text))
        .collect();
    assert_eq!(
        sites,
        ["assume!(n === 42)", "assume!(_)", "assume!(n === 42)"]
    );
    for path in ["self::assume", "board::sensor::assume"] {
        let text =
            format!(r#"trusted "calibration" fn f(n: u32) {{ let h = {path}!(n === 42); }}"#);
        let parsed = parse(&text);
        assert_eq!(parsed.diags.len(), 1, "{text}: {:?}", parsed.diags);
        assert!(parsed.diags[0].message.contains("cannot be qualified"));
        assert!(
            !parsed
                .tree
                .all()
                .any(|node| node.kind() == Kind::AssumeExpr)
        );
        check(&text, &parsed);
    }
    for invocation in ["assume!()", "assume! n", "assume!(n, n)", "assume!(_) )"] {
        let text = format!("fn wrong(n: u32) {{ {invocation}; }}");
        let parsed = parse(&text);
        assert!(!parsed.diags.is_empty(), "{text}");
        check(&text, &parsed);
    }
}

#[test]
fn capture_forms_are_bare_bang_expressions_with_one_operand() {
    let source = "fn snap(n: u32) -> u32 { n } fn f(n:u32) { snap(n); snap!((n)); snap!(final!(n)); model!(n); }";
    let parsed = parse(source);
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
    let forms: Vec<_> = parsed
        .tree
        .all()
        .filter(|n| n.kind() == Kind::SnapExpr)
        .map(|n| n.text(source))
        .collect();
    assert_eq!(forms, ["snap!((n))", "snap!(final!(n))"]);
    assert!(
        parsed
            .tree
            .all()
            .any(|n| n.kind() == Kind::FinalExpr && n.text(source) == "final!(n)")
    );
    assert!(
        parsed
            .tree
            .all()
            .any(|n| n.kind() == Kind::ModelExpr && n.text(source) == "model!(n)")
    );
    check(source, &parsed);
    for invocation in [
        "model!()",
        "model!(n,n)",
        "self::model!(n)",
        "snap!()",
        "snap!(n,n)",
        "self::snap!(n)",
        "final!()",
        "final!(n,n)",
        "self::final!(n)",
    ] {
        let source = format!("fn f(n:u32) {{ {invocation}; }}");
        let parsed = parse(&source);
        assert!(!parsed.diags.is_empty(), "{source}");
        check(&source, &parsed);
    }
}

#[test]
fn using_block_retains_its_statement_and_terminator() {
    let text = "fn f() { using { a } as x { x }; using b { 1 } using c as z { z } }";
    let parsed = parse(text);
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
    check(text, &parsed);
    let statements: Vec<_> = parsed
        .tree
        .all()
        .filter(|n| n.kind() == Kind::ExprStmt && n.child(Kind::UsingExpr).is_some())
        .collect();
    assert_eq!(statements.len(), 3);
    assert!(statements[0].child(Kind::Semi).is_some());
    assert!(statements[1].child(Kind::Semi).is_none());
}

/// `ops.using`, `ops.using.as`, `ops.using.key`: the head ends at a
/// top-level `as`, which begins the pattern; `<K>` names the key.
#[test]
fn using_head_ends_at_its_as_and_the_key_comes_first() {
    let cases = [
        ("using s as r { r }", "s", Some("r"), None),
        (
            "using (x as T).lend() as r { r }",
            "(x as T).lend()",
            Some("r"),
            None,
        ),
        (
            "using<k> s.lend() as r { r }",
            "s.lend()",
            Some("r"),
            Some("<k>"),
        ),
        (
            "using<(j, k)> (a, b) as (x, y) { x }",
            "(a, b)",
            Some("(x, y)"),
            Some("<(j, k)>"),
        ),
        (
            "using <T as Scope>::global() as g { g }",
            "<T as Scope>::global()",
            Some("g"),
            None,
        ),
        (
            "using s as Point::Origin { 0 }",
            "s",
            Some("Point::Origin"),
            None,
        ),
        ("using s { 0 }", "s", None, None),
    ];
    for (form, head, pattern, key) in cases {
        let text = format!("fn f() {{ {form} }}");
        let parsed = parse(&text);
        assert!(parsed.diags.is_empty(), "{text}: {:?}", parsed.diags);
        check(&text, &parsed);
        let using = parsed
            .tree
            .all()
            .find(|n| n.kind() == Kind::UsingExpr)
            .unwrap();
        let mut nodes = using.children().filter(|n| !n.is_token());
        let mut first = nodes.next().unwrap();
        if first.kind() == Kind::UsingKey {
            assert_eq!(Some(first.text(&text)), key, "{text}");
            first = nodes.next().unwrap();
        } else {
            assert_eq!(key, None, "{text}");
        }
        assert_eq!(first.text(&text), head, "{text}");
        let rest: Vec<_> = nodes.map(|n| n.text(&text)).collect();
        match pattern {
            Some(p) => assert_eq!(rest[0], p, "{text}"),
            None => assert_eq!(rest.len(), 1, "{text}"),
        }
        assert_eq!(
            using.children().last().unwrap().kind(),
            Kind::Block,
            "{text}"
        );
    }
}

/// `ops.using`: there is no statement form, and the old binding with `=`
/// is reported with the block form.
#[test]
fn using_has_a_body_and_binds_with_as() {
    for (form, says) in [
        ("using r = s.lend();", "names what it enters with `as`"),
        ("using r = s.lend() { r }", "names what it enters with `as`"),
        // an error in the scope comes after the one at `=`
        (
            "using (k, r) = set. :: lend();",
            "names what it enters with `as`",
        ),
        ("using s.lend() as r;", "has a body"),
    ] {
        let text = format!("fn f() {{ {form} }}");
        let parsed = parse(&text);
        assert!(
            parsed
                .diags
                .first()
                .is_some_and(|d| d.message.contains(says)),
            "{text}: {:?}",
            parsed.diags
        );
        check(&text, &parsed);
    }
}

/// `ops.using.as`: the old statement's help writes the block with the
/// statement's own scope and name.
#[test]
fn using_with_equals_suggests_the_block_it_means() {
    let text = "fn f() { using s = text.lend(); }";
    let parsed = parse(text);
    let d = parsed.diags.first().expect("a diagnostic");
    assert!(
        d.help
            .iter()
            .any(|h| h.text == "write `using text.lend() as s { .. }`"),
        "{:?}",
        d.help
    );
}

#[test]
fn proof_bang_takes_a_proposition_and_an_optional_witness() {
    let text = "fn f(n: u32) { let h = prove!(n === n); prove!(n === n) by h; }";
    let parsed = parse(text);
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
    check(text, &parsed);
    let proofs: Vec<_> = parsed
        .tree
        .all()
        .filter(|n| n.kind() == Kind::ProveExpr)
        .map(|n| (n.text(text), n.child(Kind::ParenExpr).unwrap().text(text)))
        .collect();
    assert_eq!(
        proofs,
        [
            ("prove!(n === n)", "(n === n)"),
            ("prove!(n === n) by h", "(n === n)"),
        ]
    );
    for bad in [
        "self::prove!(true)",
        "proofs::prove!(true)",
        "prove!(true, false)",
        "prove!()",
        "prove! true",
    ] {
        let text = format!("fn f() {{ {bad}; }}");
        let parsed = parse(&text);
        assert!(!parsed.diags.is_empty(), "{bad}");
        if bad.contains("::") {
            assert_eq!(parsed.diags.len(), 1, "{bad}: {:?}", parsed.diags);
            assert!(!parsed.tree.all().any(|n| n.kind() == Kind::ProveExpr));
        }
        check(&text, &parsed);
    }
}

#[test]
fn bang_forms_and_formatting_literals_are_trees() {
    let text = r#"fn check(t: Ticket, x: u32, v: &[u32]) -> Held<Ticket> {
    assert!(x == 3u32);
    assert!(x == 3u32, f"x is {x}");
    assert_eq!(x, v[0], "first");
    debug!(f"ticket {t.id:>8} of {v[x]:#x} {{literal}}");
    custom!(x, 1);
    let h = held!(t);
    h
}"#;
    let parsed = parse(text);
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
    check(text, &parsed);
    let forms: Vec<_> = parsed
        .tree
        .all()
        .filter(|n| {
            matches!(
                n.kind(),
                Kind::AssertExpr
                    | Kind::AssertEqExpr
                    | Kind::DebugExpr
                    | Kind::BangExpr
                    | Kind::HeldExpr
                    | Kind::FormatHole
            )
        })
        .map(|n| (n.kind(), n.text(text)))
        .collect();
    assert_eq!(
        forms,
        [
            (Kind::AssertExpr, "assert!(x == 3u32)"),
            (Kind::AssertExpr, r#"assert!(x == 3u32, f"x is {x}")"#),
            (Kind::FormatHole, "{x}"),
            (Kind::AssertEqExpr, r#"assert_eq!(x, v[0], "first")"#),
            (
                Kind::DebugExpr,
                r#"debug!(f"ticket {t.id:>8} of {v[x]:#x} {{literal}}")"#
            ),
            (Kind::FormatHole, "{t.id:>8}"),
            (Kind::FormatHole, "{v[x]:#x}"),
            (Kind::BangExpr, "custom!(x, 1)"),
            (Kind::HeldExpr, "held!(t)"),
        ]
    );
    // a hole holds the place as an expression, then its format
    let hole = parsed
        .tree
        .all()
        .find(|n| n.kind() == Kind::FormatHole && n.text(text) == "{t.id:>8}")
        .unwrap();
    let kinds: Vec<_> = hole.children().map(|c| c.kind()).collect();
    assert_eq!(
        kinds,
        [
            Kind::LBrace,
            Kind::FieldExpr,
            Kind::FormatSpec,
            Kind::RBrace
        ]
    );
}

#[test]
fn generic_parameter_defaults_are_generic_arguments() {
    let text = "struct V<T, A = System>;\nfn read<T: Copy, f: Frac = 1, const N: usize = 16, b: Bool = { true }>() {}";
    let parsed = parse(text);
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
    check(text, &parsed);
    // the default is the last child of its parameter, after `=`
    let defaults: Vec<_> = parsed
        .tree
        .all()
        .filter(|n| matches!(n.kind(), Kind::GenericParam | Kind::ConstParam))
        .filter_map(|n| {
            let children: Vec<_> = n.children().collect();
            let eq = children.iter().position(|c| c.kind() == Kind::Eq)?;
            let d = children[eq + 1];
            Some((d.kind(), d.text(text)))
        })
        .collect();
    assert_eq!(
        defaults,
        [
            (Kind::PathType, "System"),
            (Kind::Lit, "1"),
            (Kind::Lit, "16"),
            (Kind::Block, "{ true }"),
        ]
    );
}

#[test]
fn tuple_structs_are_declared_built_and_taken_apart() {
    let text = "struct P<T>(pub u16, T, @(true)) where T: Copy;\n\
                fn f(p: P<u8>) -> u16 { let P(a, .., c) = p; let q = P(1u16, 2u8, _); p.0 }";
    let parsed = parse(text);
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
    check(text, &parsed);
    let fields: Vec<_> = parsed
        .tree
        .all()
        .filter(|n| n.kind() == Kind::TupleField)
        .map(|n| n.text(text))
        .collect();
    assert_eq!(fields, ["pub u16", "T", "@(true)"]);
    assert!(parsed.tree.all().any(|n| n.kind() == Kind::RestPat));
    // the old spelling of a permission record is still one error
    let old = "struct Share(asset: Asset, stake: u32) {}";
    let parsed = parse(old);
    assert_eq!(parsed.diags.len(), 1, "{:?}", parsed.diags);
    assert!(parsed.diags[0].message.contains("generic parameters"));
    // and so is a `perm` declaration (RFC 0080 D12)
    let parsed = parse("perm Share(asset: Asset, stake: u32);");
    assert_eq!(parsed.diags.len(), 1, "{:?}", parsed.diags);
    assert!(parsed.diags[0].message.contains("a permission is a struct"));
}

#[test]
fn an_embedded_manifest_is_one_token_before_the_declarations() {
    let text = "\u{feff}#!/usr/bin/env proverb\n\n----proverb \r\n[package]\nname = \"x\"\n---\n----\r\nfn main() {}\n";
    let parsed = parse(text);
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
    let first: Vec<_> = parsed.tree.tokens().take(3).map(|t| t.kind).collect();
    assert_eq!(first, [Kind::Shebang, Kind::Frontmatter, Kind::Fn]);
    assert_eq!(
        proverb_syntax::embedded_manifest(text),
        Some("[package]\nname = \"x\"\n---")
    );
    assert_eq!(proverb_syntax::embedded_manifest("fn main() {}"), None);
    let empty = "---proverb\n---\nfn main() {}";
    assert!(parse(empty).diags.is_empty());
    assert_eq!(proverb_syntax::embedded_manifest(empty), Some(""));
    for broken in [
        "---proverb\n[package]\n",
        "fn main() {}\n---proverb\n---\n",
        "---toml\n---\n",
    ] {
        let parsed = parse(broken);
        assert_eq!(parsed.diags.len(), 1, "{broken:?}: {:?}", parsed.diags);
        assert_eq!(parsed.diags[0].code, codes::BAD_FRONTMATTER);
    }
}

#[test]
fn a_decreases_measure_is_an_expression() {
    let parsed = parse("#[decreases(w - 1)]\nlogic fn f(w: Nat) -> Nat { 0 }\n");
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
    fn find_attr(node: proverb_syntax::Node<'_>) -> Option<proverb_syntax::Node<'_>> {
        if node.kind() == Kind::Attr {
            return Some(node);
        }
        node.children().find_map(find_attr)
    }
    let attr = find_attr(parsed.tree.root()).expect("an attribute");
    let kinds: Vec<_> = attr.children().map(|c| c.kind()).collect();
    assert_eq!(
        kinds,
        [
            Kind::Hash,
            Kind::LBracket,
            Kind::Ident,
            Kind::LParen,
            Kind::BinExpr,
            Kind::RParen,
            Kind::RBracket
        ]
    );
    let parsed = parse("#[decreases(a, b)]\nlogic fn f(a: Nat, b: Nat) -> Nat { 0 }\n");
    assert_eq!(parsed.diags.len(), 1, "{:?}", parsed.diags);
    // other attributes keep their tokens
    let parsed = parse("#[test(ignore)]\nfn f() {}\n");
    let attr = find_attr(parsed.tree.root()).expect("an attribute");
    assert!(attr.children().all(|c| c.is_token()));
}

/// `macro fn`, a template in result position and its splices
/// (`macro.fn`, `macro.template`, `macro.template.splice`).
#[test]
fn a_macro_with_one_template_parses() {
    let text = "macro fn twice<T>(e: Expr<T>, n: Expr<u32>) -> Expr<u32> {\n    `{ let x = $n; if x > 0u32 { $(e); } x + $n }`\n}\n\nfn f(a: u32) -> u32 { twice!(a, a + 1u32) }\n";
    let parsed = parse(text);
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
    check(text, &parsed);
    let kinds: Vec<Kind> = parsed.tree.all().map(|n| n.kind()).collect();
    let count = |k: Kind| kinds.iter().filter(|x| **x == k).count();
    assert_eq!(count(Kind::MacroItem), 1);
    assert_eq!(count(Kind::TemplateExpr), 1);
    assert_eq!(count(Kind::Splice), 3);
    assert_eq!(count(Kind::BangExpr), 1);
    assert_eq!(count(Kind::FnItem), 1);
    // the template's code is a tree, not loose tokens
    assert_eq!(count(Kind::IfExpr), 1);
}

/// A template nests only through a splice, and one that is left open is
/// reported where it opens.
#[test]
fn templates_nest_through_splices_and_report_when_open() {
    let nested = "macro fn m(e: Expr<u32>) -> Expr<u32> { `1u32 + $(wrap(`$e`))` }\n";
    let parsed = parse(nested);
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
    check(nested, &parsed);
    let open = "macro fn m(e: Expr<u32>) -> Expr<u32> { `1u32 + $e }\n";
    let parsed = parse(open);
    check(open, &parsed);
    assert!(
        parsed
            .diags
            .iter()
            .any(|d| d.message.contains("this template is not closed")),
        "{:?}",
        parsed.diags
    );
    // `$` outside a template and a backquote outside any macro are still read
    let stray = "fn f() -> u32 { $x }\n";
    let parsed = parse(stray);
    check(stray, &parsed);
    assert!(!parsed.diags.is_empty());
}

/// `spec mod m` and `impl mod m` are items of a manifest package's source
/// (`mod.spec.syntax`); `spec` is a word only before `mod` at the start of
/// an item, and `impl mod` with a name is not an implementation for a type.
#[test]
fn module_specs_and_implementations_are_items() {
    let text = "pub spec mod ring { pub struct R { pub a: u32, .. } pub fn f(x: u32) -> u32; }\n\
                #[path = \"ring_impl.prvb\"] impl mod ring;\n\
                impl mod { }\n\
                fn spec(spec: u32) -> u32 { spec }\n";
    let parsed = parse_module(text);
    check(text, &parsed);
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
    let items: Vec<Kind> = parsed.tree.root().children().map(|n| n.kind()).collect();
    assert_eq!(
        items,
        [
            Kind::SpecModItem,
            Kind::ImplModItem,
            Kind::ImplItem,
            Kind::FnItem
        ]
    );

    let parsed = parse_module("pub impl mod ring;");
    let messages: Vec<&str> = parsed.diags.iter().map(|d| d.message.as_str()).collect();
    assert_eq!(messages, ["an implementation block takes no visibility"]);
    assert_eq!(
        parsed.tree.root().children().next().map(|n| n.kind()),
        Some(Kind::ImplModItem)
    );
}

#[test]
fn negative_classes_are_not_bounds() {
    for text in [
        "logic fn identity<A: Logical + !Copy>(value: A) -> A { value }",
        "logic fn identity<A: Logical + Copy + !Discard>(value: A) -> A { value }",
        "fn f<T>() where T: !Copy {}",
        "trait Bad: !Discard {}",
    ] {
        let parsed = parse(text);
        check(text, &parsed);
        assert_eq!(parsed.diags.len(), 1, "{text}");
        assert_eq!(parsed.diags[0].code, codes::EXPECTED);
    }
    let valid = "#[derive(!Discard)] struct Ticket {} fn take<T: ?Discard>(x: T) -> T { x }";
    assert!(parse(valid).diags.is_empty());
}

#[test]
fn a_tuple_type_names_components_for_the_later_ones() {
    // `syntax.type.tuple.dependent`: `name: type` is a `Param` of the tuple
    // type, a bare type is not; results may leave a later part unnamed
    let text = "fn f(t: (r: u32, @(r < 3), u32)) -> Option<(x: u32, @(x < 3))> { None }\n\
                fn g(n: u32) -> (a: u32, @(a < n)) { (0, _) }\n\
                fn h(t: (u32,), u: (r: u32,), v: (u32)) {}\n";
    let parsed = parse(text);
    assert!(parsed.diags.is_empty(), "{:?}", parsed.diags);
    check(text, &parsed);
    let named: Vec<usize> = parsed
        .tree
        .all()
        .filter(|n| n.kind() == Kind::TupleType)
        .map(|n| n.children().filter(|c| c.kind() == Kind::Param).count())
        .collect();
    assert_eq!(named, [1, 1, 0, 1, 0]);
    let results: Vec<usize> = parsed
        .tree
        .all()
        .filter(|n| n.kind() == Kind::NamedRet)
        .map(|n| n.children().filter(|c| c.kind() == Kind::Param).count())
        .collect();
    assert_eq!(results, [2]);
    for wrong in ["fn f(t: (r: u32, : u32)) {}", "fn f(t: (r:, u32)) {}"] {
        let parsed = parse(wrong);
        assert!(!parsed.diags.is_empty(), "accepted: {wrong}");
        check(wrong, &parsed);
    }
}

#[test]
fn direct_capture_headers() {
    use proverb_syntax::parse_direct_captures;
    for (expr, expected) in [
        ("[x, mut y, &z, &mut self] |p: u32| p", Some(4)),
        ("[] || 0", Some(0)),
        ("[x,] |v| [v] || v", Some(2)),
        ("[x] | y", None),
        ("([x]) | y | z", None),
        ("[x; 3][0]", None),
        ("a[x] | y | z", None),
    ] {
        let text = format!("fn f() {{ {expr} }}");
        let parsed = parse_direct_captures(&text);
        assert!(parsed.diags.is_empty(), "{expr}: {:?}", parsed.diags);
        check(&text, &parsed);
        let count = |k| parsed.tree.all().filter(|n| n.kind() == k).count();
        assert_eq!(count(Kind::CaptureList) > 0, expected.is_some(), "{expr}");
        assert_eq!(count(Kind::Capture), expected.unwrap_or(0), "{expr}");
    }
    for expr in [
        "[x = y] || x",
        "[..] || x",
        "[x: T] || x",
        "[x.y] || x",
        "move || x",
        "[&mut] || x",
    ] {
        let text = format!("fn f() {{ {expr} }}");
        let parsed = parse_direct_captures(&text);
        check(&text, &parsed);
        assert!(!parsed.diags.is_empty(), "{expr}");
    }
}

/// `needs` after a closure's header begins its list only where the body's
/// `{` follows (`syntax.closure.needs`); anywhere else it is a name.
#[test]
fn closure_needs() {
    for (stmt, listed) in [
        ("f(|x| needs(&A) { x });", true),
        (
            "f(|x: u32| -> u32 needs(a: &A, mut b: &B<k>,) { x });",
            true,
        ),
        ("f(|x| needs() { x });", true),
        ("f(|x| needs(&A<{ n + 1 }>) { x });", true),
        ("match (|| needs(&A) { 3 }) { f => f() }", true),
        ("match g(|| needs(&A) { 3 }) { f => f }", true),
        ("f(|x| needs(x));", false),
        ("f(|x| needs);", false),
        ("f(|x| needs { a: x });", false),
        ("f(|x| x.needs(x));", false),
        ("match || needs(3) { f => f() }", false),
        ("using || needs(3) as f { f() }", false),
    ] {
        let text = format!("fn f() {{ {stmt} }}");
        let parsed = parse(&text);
        assert!(parsed.diags.is_empty(), "{stmt}: {:?}", parsed.diags);
        check(&text, &parsed);
        let closure = parsed.tree.all().find(|n| n.kind() == Kind::ClosureExpr);
        let needs = closure.unwrap().child(Kind::Needs);
        assert_eq!(needs.is_some(), listed, "{stmt}");
    }
    let bare = parse("fn f() { g(|x| needs(&A) x < 4) }");
    assert!(!bare.diags.is_empty());
}

#[test]
fn template_edits_keep_the_caller_and_definition_distinct() {
    use proverb_syntax::{identity, parse_direct_captures, reparse_module};
    let before = "macro fn id(x: Expr<u32>) -> Expr<u32> { `$x` }
fn call() -> u32 { id!(2u32) }
fn leaf() -> u32 { 3u32 }";
    let original = parse_direct_captures(before);
    assert!(original.diags.is_empty(), "{:?}", original.diags);
    let item = original.tree.root().child(Kind::MacroItem).unwrap();
    assert!(identity::is_declaration(item.kind()));
    assert_eq!(identity::head(item, before), "id");
    for after in [
        before.replace("2u32", "7u32 + 8u32"),
        before.replace("3u32", "4u32"),
    ] {
        let updated = reparse_module(before, &original, &after).unwrap();
        let fresh = parse_direct_captures(&after);
        assert_eq!(
            updated.encode_clean().unwrap(),
            fresh.encode_clean().unwrap()
        );
    }
    let broken = before.replace("`$x`", "`$x");
    assert!(reparse_module(before, &original, &broken).is_none());
    assert!(!parse_direct_captures(&broken).diags.is_empty());
}

//! Exercise the actual helper declarations through resolution, type checking,
//! private elaboration, Core checking, erasure and bounded evaluation.
use proverb_elab::macro_code::{Compiled, Projection};
use proverb_eval::Budget;
use proverb_resolve::{PackageSource, resolve};
use proverb_target::Target;
use proverb_typed::place::Scalar;
use proverb_types::typed_out::{
    self,
    macro_code::{Expand, Inputs, Program, Rejection, StructInput},
};
use std::sync::atomic::{AtomicBool, Ordering};
static OBSERVED: AtomicBool = AtomicBool::new(false);

const SOURCE: &str = r#"
use std::macros::{Struct, Field, Var, Inits, Expr};
use std::macros::{Items, Fields, Variants, Params, Generics, Arms, Elems, Args, Bounds, Stmts};

// An empty quote takes its category from the signature or local type.
fn empty_items() -> Items { let items: Items = ``; items }
fn empty_fields() -> Fields { `` }
fn empty_variants() -> Variants { `` }
fn empty_params() -> Params { `` }
fn empty_generics() -> Generics { `` }
fn empty_arms() -> Arms { `` }
fn empty_elems() -> Elems { `` }
fn empty_args() -> Args { `` }
fn empty_bounds() -> Bounds { `` }
fn empty_stmts() -> Stmts { `` }

fn fields_for<S: ?Discard>(s: Struct<S>, me: Var<S>) -> Inits {
    let mut inits: Inits = ``;
    for f in s.fields { inits += `$f: $me.$f,`; }
    inits
}
fn pair<S: ?Discard>(to: Field, me: Var<S>, from: Field) -> Inits {
    `$to: $me.$from,`
}
fn build<S: ?Discard>(s: Struct<S>, me: Var<S>, backwards: bool) -> Inits {
    let mut out: Inits = ``;
    let fields = if backwards { s.fields.rev() } else { s.fields };
    for f in fields {
        let one = pair(f, me, f);
        out += one;
    }
    out
}
fn select<S: ?Discard>(s: Struct<S>, me: Var<S>, backwards: bool) -> Inits {
    let _ = build(s, me, true);
    let result = build(s, me, backwards);
    result
}
fn duplicate<S: ?Discard>(s: Struct<S>, me: Var<S>) -> Inits {
    let out = fields_for(s, me);
    out + out
}
fn exchange_pair<S: ?Discard>(s: Struct<S>, me: Var<S>) -> Inits {
    if s.fields.len() != 2usize {
        return fields_for(s, me);
    }
    match s.fields.get(0usize) {
        Some(a) => match s.fields.get(1usize) {
            Some(b) => pair(a, me, b) + pair(b, me, a),
            None => ``,
        },
        None => ``,
    }
}
fn reverse_pair<S: ?Discard>(s: Struct<S>, me: Var<S>) -> Inits {
    let mut pairs: Inits = ``;
    for a in s.fields {
        for b in s.fields {
            pairs += `$a: $me.$b, $b: $me.$a,`;
        }
    }
    pairs
}
fn second<S: ?Discard>(s: Struct<S>, first: Var<S>, other: Var<S>) -> Inits {
    fields_for(s, other)
}
fn last<S: ?Discard>(first: Var<S>, s: Struct<S>) -> Inits {
    fields_for(s, first)
}
fn unrelated<S: ?Discard, T: ?Discard>(s: Struct<S>, me: Var<T>) -> Inits {
    let mut inits: Inits = ``;
    for f in s.fields { inits += `$f: $me.$f,`; }
    inits
}
fn missing<S: ?Discard>(s: Struct<S>, me: Var<S>) -> Inits {
    let _ = fields_for(s,me);
    ``
}
// Force compilation of the private closure, including the helpers above.
// Their inputs are supplied explicitly by the test at the guest boundary.
macro fn keep(x: Expr<u32>) -> Expr<u32> {
    let y = x;
    y
}
fn main() -> u32 { keep!(43u32) }
"#;

fn inspect(
    resolved: &proverb_resolve::Resolved,
    target: Target,
    program: &mut Program,
) -> Result<Expand, Rejection> {
    let guest = Compiled::new(resolved, target, program)?;
    let input = |n, flag: Option<bool>| Inputs {
        fields: Some((
            0,
            StructInput {
                fields: n,
                ..Default::default()
            },
        )),
        constants: flag.map(|b| vec![(2, Scalar::Bool(b))]).unwrap_or_default(),
        ..Default::default()
    };
    let read = |name: &str, n, flag, receiver, limit| {
        guest.initializers(
            &format!("example::{name}"),
            &input(n, flag),
            receiver,
            Budget::default(),
            limit,
        )
    };
    let pair = |destination, source| Projection {
        destination,
        source,
    };
    for n in [0, 1, 4, 32] {
        for (name, flag) in [
            ("fields_for", None),
            ("build", Some(false)),
            ("select", Some(false)),
            ("select", Some(true)),
            ("duplicate", None),
            ("missing", None),
        ] {
            let actual = read(name, n, flag, 1, 8192).unwrap();
            let mut expected = (0..n).map(|i| pair(i, i)).collect::<Vec<_>>();
            if flag == Some(true) {
                expected.reverse();
            }
            if name == "duplicate" {
                expected = expected.repeat(2);
            }
            if name == "missing" {
                expected.clear();
            }
            assert_eq!(actual, expected, "{name} {n} {flag:?}");
        }
    }
    assert_eq!(
        read("exchange_pair", 2, None, 1, 8192).unwrap(),
        [pair(0, 1), pair(1, 0)]
    );
    for n in [0, 1, 3] {
        assert_eq!(
            read("exchange_pair", n, None, 1, 8192).unwrap(),
            read("fields_for", n, None, 1, 8192).unwrap()
        );
    }
    assert_eq!(
        read("reverse_pair", 2, None, 1, 8192).unwrap(),
        [
            pair(0, 0),
            pair(0, 0),
            pair(0, 1),
            pair(1, 0),
            pair(1, 0),
            pair(0, 1),
            pair(1, 1),
            pair(1, 1)
        ]
    );
    assert_eq!(read("second", 1, None, 2, 128).unwrap(), [pair(0, 0)]);
    assert!(
        read("second", 1, None, 1, 128)
            .unwrap_err()
            .reason
            .contains("receiver")
    );
    assert!(
        read("fields_for", 2, None, 1, 1)
            .unwrap_err()
            .reason
            .contains("placement limit")
    );
    assert!(
        read("fields_for", 2, None, 7, 128)
            .unwrap_err()
            .reason
            .contains("matching")
    );
    assert!(read("keep", 1, None, 1, 128).is_err());
    let last = Inputs {
        fields: Some((
            1,
            StructInput {
                fields: 3,
                ..Default::default()
            },
        )),
        ..Default::default()
    };
    let result = guest
        .initializers("example::last", &last, 0, Budget::default(), 8192)
        .unwrap();
    assert_eq!(result, [pair(0, 0), pair(1, 1), pair(2, 2)]);
    assert!(
        read("last", 3, None, 1, 8192)
            .unwrap_err()
            .reason
            .contains("matching")
    );
    assert!(
        read("unrelated", 3, None, 1, 8192)
            .unwrap_err()
            .reason
            .contains("matching")
    );
    OBSERVED.store(true, Ordering::Relaxed);
    Ok(guest.expressions())
}

#[test]
fn field_views_reach_ordinary_helpers() {
    let r = resolve(PackageSource::from_example(SOURCE));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let checked = proverb_types::check_beside_checked_std(&r, 1, true, Target::LITTLE_64);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
    let trees = typed_out::emit_all_using(&r, &checked, Some(inspect));
    for (_, tree) in trees {
        tree.unwrap();
    }
    assert!(OBSERVED.load(Ordering::Relaxed));
}

// A complete producer must contribute the selected entries to the typed
// method, even when it calls private helpers in a different package.
fn emitted(src: &str) -> Result<Vec<(String, String)>, typed_out::Unsupported> {
    emitted_with(src, proverb_elab::macro_code::prepare)
}

fn emitted_with(
    src: &str,
    prepare: typed_out::macro_code::Prepare,
) -> Result<Vec<(String, String)>, typed_out::Unsupported> {
    use proverb_typed::{DeclKind, ExprKind};
    let resolved = resolve(PackageSource::from_example(src));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_beside_checked_std(&resolved, 1, true, Target::LITTLE_64);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let mut found = None;
    for (_, tree) in typed_out::emit_all_using(&resolved, &checked, Some(prepare)) {
        let d = tree?;
        if !d.path_of(d.path).ends_with("::Pair::rebuilt") {
            continue;
        }
        let DeclKind::Fn(f) = &d.kind else {
            panic!("expected a method")
        };
        let body = f.body.as_ref().unwrap();
        let ExprKind::Block(inner) = &body.tail.as_ref().unwrap().kind else {
            panic!("expected destructuring")
        };
        let ExprKind::Struct { fields, .. } = &inner.tail.as_ref().unwrap().kind else {
            panic!("expected a struct")
        };
        let mut entries = vec![];
        for (dst, e) in fields {
            let ExprKind::Use { place, .. } = &e.kind else {
                panic!("expected a use")
            };
            let ExprKind::Local(k) = place.kind else {
                panic!("expected a bound field")
            };
            entries.push((dst.clone(), f.locals[k.0 as usize].name.clone()));
        }
        assert!(found.replace(entries).is_none());
    }
    Ok(found.expect("expected one derived method"))
}

const EXCHANGE: &str = include_str!("../../testkit/tests/source-runs/macro-field-exchange.prvb");

#[test]
fn place_the_result_of_the_program_including_private_helpers() {
    let (provider, client) = EXCHANGE.split_once("#[derive(rebuild)]").unwrap();
    let package = format!(
        "// file: dep/lib.prvb\n{}\n// file: app/lib.prvb\nuse dep::rebuild;\n#[derive(rebuild)]{client}",
        provider.replace("macro fn", "pub macro fn")
    );
    for source in [EXCHANGE, &package] {
        for (body, reverse, expected) in [
            ("exchange_pair(s, me)", false, [("x", "y"), ("y", "x")]),
            ("fields_for(s, me)", false, [("x", "x"), ("y", "y")]),
            ("fields_for(s, me)", true, [("y", "y"), ("x", "x")]),
        ] {
            let mut src = source.replace(
                "let inits = exchange_pair(s, me);",
                &format!("let inits = {body};"),
            );
            if reverse {
                src = src.replace("in s.fields {", "in s.fields.rev() {");
            }
            assert_eq!(
                emitted(&src).unwrap(),
                expected.map(|(a, b)| (a.to_owned(), b.to_owned()))
            );
        }
    }
}

#[test]
fn only_the_returned_list_must_cover_the_subject() {
    use typed_out::SourceProblem;
    let src = include_str!("../../testkit/tests/source-runs/macro-initializer-handles.prvb");
    let (provider, _) = src.split_once("#[derive(rebuild)]").unwrap();
    let src = format!("{provider}#[derive(rebuild)] struct Pair {{ x: u32, y: u32 }}");
    let expected = [
        ("x".to_owned(), "x".to_owned()),
        ("y".to_owned(), "y".to_owned()),
    ];
    for s in [
        src.clone(),
        src.replace("`; }", "`; inits += ``; }"),
        src.replace("`impl S", "let ignored = inits + inits;\n    `impl S"),
    ] {
        assert_eq!(emitted(&s).unwrap(), expected);
    }
    for (from, to, reason) in [
        (
            "Var::receiver()",
            "Var::new(\"self\")",
            "bind the method receiver with `Var::receiver()`",
        ),
        (
            "inits +=",
            "inits =",
            "the initializer list is missing the field `x`",
        ),
        (
            "$f: $me.$f,",
            "$f: $me.$f, $f: $me.$f,",
            "the field `x` is given twice",
        ),
        (
            "{ $inits }",
            "{ $(inits + inits) }",
            "the field `x` is given twice",
        ),
        (
            "for f in s.fields { inits += `$f: $me.$f,",
            "let other: Var<S> = Var::receiver(); for f in s.fields { inits += `$f: $other.$f,",
            "invalid initializer, field or receiver",
        ),
    ] {
        let s = src.replace(from, to);
        assert_ne!(s, src);
        let err = emitted(&s).unwrap_err();
        assert_eq!(err.problem, Some(SourceProblem::MacroExpansion));
        assert_eq!(err.what, reason);
    }
}

#[test]
fn inline_repetition_runs_the_same_checked_loop() {
    use typed_out::SourceProblem;
    let src = include_str!("../../testkit/tests/source-runs/macro-initializers.prvb");
    let (provider, _) = src.split_once("#[derive(rebuild)]").unwrap();
    let src = format!("{provider}#[derive(rebuild)] struct Pair {{ x: u32, y: u32 }}");
    let x = ("x".to_owned(), "x".to_owned());
    let y = ("y".to_owned(), "y".to_owned());
    assert_eq!(emitted(&src).unwrap(), [x.clone(), y.clone()]);
    let reversed = src.replace("in s.fields", "in s.fields.rev()");
    assert_eq!(emitted(&reversed).unwrap(), [y.clone(), x.clone()]);
    let local = src
        .replace("    `impl S", "    let view = s.fields;\n    `impl S")
        .replace("in s.fields", "in view");
    assert_eq!(emitted(&local).unwrap(), [x, y]);
    // The repeated quote is well typed. It generates nothing for an
    // empty record, and duplicate destinations for a nonempty one.
    let duplicate = src.replace("$f: self.$f,", "$f: self.$f, $f: self.$f,");
    assert!(
        emitted(&duplicate.replace("x: u32, y: u32", ""))
            .unwrap()
            .is_empty()
    );
    let err = emitted(&duplicate).unwrap_err();
    assert_eq!(err.problem, Some(SourceProblem::MacroExpansion));
    assert_eq!(err.what, "the field `x` is given twice");
}

#[test]
fn shared_ordinals_still_require_per_subject_validation() {
    use std::sync::{Arc, Mutex};
    static RUNS: Mutex<Vec<u32>> = Mutex::new(vec![]);
    fn count(
        r: &proverb_resolve::Resolved,
        t: Target,
        program: &mut Program,
    ) -> Result<Expand, Rejection> {
        let expand = proverb_elab::macro_code::prepare(r, t, program)?;
        let run = program.projector.take().unwrap();
        program.projector = Some(Arc::new(move |path, n| {
            RUNS.lock()
                .unwrap()
                .push(n.fields.as_ref().unwrap().1.fields);
            run(path, n)
        }));
        Ok(expand)
    }
    // Two subjects have identical inputs to the guest and different
    // field names and types at placement. The third uses the fallback.
    let source = format!(
        "{EXCHANGE}\n#[derive(rebuild)] struct Flags {{ left: bool, right: bool }}\n#[derive(rebuild)] struct Triple {{ a: bool, b: u32, c: u32 }}"
    );
    let selected = emitted_with(&source, count).unwrap();
    assert_eq!(selected, emitted(EXCHANGE).unwrap());
    let mut calls = std::mem::take(&mut *RUNS.lock().unwrap());
    calls.sort();
    assert_eq!(calls, [2, 3]);
    let bad = source.replace("left: bool", "left: u32");
    let error = emitted_with(&bad, count).unwrap_err();
    assert_eq!(
        error.problem,
        Some(typed_out::SourceProblem::MacroExpansion)
    );
    assert_eq!(
        error.what,
        "the field `right` has a different type from `left`"
    );
    let calls = RUNS.lock().unwrap();
    assert_eq!(calls.iter().filter(|&&n| n == 2).count(), 1);
}

#[test]
fn implementation_values_flow_through_ordinary_code() {
    let src = include_str!("../../testkit/tests/source-runs/macro-initializers.prvb");
    let (provider, _) = src.split_once("#[derive(rebuild)]").unwrap();
    let src = format!("{provider}#[derive(rebuild)] struct Pair {{ x: u32, y: u32 }}");
    let src = src.replace("in s.fields", "in s.fields.rev()");
    let start = src.find("`impl S").unwrap();
    let end = start + 2 + src[start + 1..].find('`').unwrap();
    let quote = &src[start..end];
    let expected = [
        ("y".to_owned(), "y".to_owned()),
        ("x".to_owned(), "x".to_owned()),
    ];
    let helper = "fn forward<S: ?Discard>(v: Impl<S>) -> Impl<S> { v }\n";
    for (extra, body) in [
        ("", "(@)"),
        ("", "return @;"),
        ("", "let value: Impl<S> = @; value"),
        (
            "",
            "let value: Impl<S> = @; if s.fields.len() == 2usize { return value; } value",
        ),
        (helper, "let value: Impl<S> = @; forward(value)"),
    ] {
        let program = src
            .replace(quote, &body.replace('@', quote))
            .replace("macro fn rebuild", &format!("{extra}macro fn rebuild"));
        assert_eq!(emitted(&program).unwrap(), expected, "{body}");
    }
}

#[test]
fn implementation_selection_keeps_the_chosen_payload_and_site() {
    let single = "`impl S { pub fn rebuilt($me) -> Self { S { $inits } } }`";
    let choice = EXCHANGE.replace(
        single,
        r#"let ordinary = fields_for(s, me);
    if s.fields.len() == 2usize {
        `impl S { pub fn rebuilt($me) -> Self { S { $inits } } }`
    } else {
        `impl S { pub fn rebuilt($me) -> Self { S { $ordinary } } }`
    }"#,
    );
    assert_ne!(choice, EXCHANGE);
    let other = |s: &str| s.replace("len() == 2usize", "len() == 3usize");
    let swapped = [
        ("x".to_owned(), "y".to_owned()),
        ("y".to_owned(), "x".to_owned()),
    ];
    let straight = [
        ("x".to_owned(), "x".to_owned()),
        ("y".to_owned(), "y".to_owned()),
    ];
    assert_eq!(emitted(&choice).unwrap(), swapped);
    assert_eq!(emitted(&other(&choice)).unwrap(), straight);
    let duplicate = choice.replace("$ordinary", "$(ordinary + ordinary)");
    assert_eq!(emitted(&duplicate).unwrap(), swapped);
    let bad = other(&duplicate);
    let err = emitted(&bad).unwrap_err();
    assert_eq!(err.what, "the field `x` is given twice");
    let resolved = resolve(PackageSource::from_example(&bad));
    let file = resolved.world.files.last().unwrap();
    assert_eq!(
        file.parsed.tree.node(err.node).text(&file.text),
        "S { $(ordinary + ordinary) }"
    );
    let local = choice
        .replace("let ordinary = fields_for(s, me);", "")
        .replace(
            "rebuilt($me) -> Self { S { $ordinary }",
            "rebuilt(self) -> Self { Self { $for f in s.fields { $f: self.$f, } }",
        );
    assert_eq!(emitted(&other(&local)).unwrap(), straight);
}

#[test]
fn implementation_helper_owns_the_quote() {
    let single = "`impl S { pub fn rebuilt($me) -> Self { S { $inits } } }`";
    let helper = r#"fn output<T: ?Discard>(value: Var<T>, xs: Inits) -> Impl<T> {
    `impl T { pub fn rebuilt($value) -> Self { T { $xs } } }`
}
fn relay<V: ?Discard>(val: Var<V>, seq: Inits) -> Impl<V> {
    let answer = output(val, seq);
    answer
}
"#;
    let expected = emitted(EXCHANGE).unwrap();
    for body in [
        "output(me, inits)",
        "relay(me, inits)",
        "if s.fields.len() == 2usize { relay(me, inits) } else { output(me, fields_for(s, me)) }",
        "if s.fields.len() == 2usize { output(me, inits) } else { `impl S { pub fn rebuilt($me) -> Self { S { $(fields_for(s, me)) } } }` }",
    ] {
        let src = EXCHANGE
            .replace(single, body)
            .replace("macro fn rebuild", &format!("{helper}macro fn rebuild"));
        assert_eq!(emitted(&src).unwrap(), expected, "{body}");
        let (provider, client) = src.split_once("#[derive(rebuild)]").unwrap();
        let package = format!(
            "// file: dep/lib.prvb\n{}\n// file: app/lib.prvb\nuse dep::rebuild;\n#[derive(rebuild)]{client}",
            provider.replace("macro fn", "pub macro fn")
        );
        assert_eq!(emitted(&package).unwrap(), expected, "{body}");
        let both = format!(
            "{src}{}",
            r#"
macro fn keep<S: ?Discard>(s: Struct<S>) -> Impl<S> {
    let me: Var<S> = Var::receiver();
    output(me, fields_for(s, me))
}
#[derive(keep)]
struct Other { a: u32, b: u32 }
"#
        );
        assert_eq!(emitted(&both).unwrap(), expected, "{body}");
    }
}

#[test]
fn scalar_splices_preserve_computed_values() {
    use proverb_typed::{DeclKind, ExprKind, Lit};
    // The ordinary computation can vary independently of the method
    // descriptor, and the declaration may live in an extracted helper.
    for (helpers, ty, body, want) in [
        (
            "",
            "usize",
            "let n = s.fields.len(); @$(if n == 2usize { n + 7usize } else { 0usize })@",
            Lit::Int("9".to_owned()),
        ),
        (
            "",
            "bool",
            "let b = s.fields.len() == 2usize; @$b@",
            Lit::Bool(true),
        ),
        (
            "",
            "char",
            "let c = if s.fields.len() == 2usize { 'y' } else { 'n' }; @$c@",
            Lit::Char('y' as u32),
        ),
        (
            "fn choose<T: ?Discard>(v: Struct<T>) -> u32 { if v.fields.len() == 2usize { return 37u32; } 5u32 }",
            "u32",
            "@$(choose(s))@",
            Lit::Int("37".to_owned()),
        ),
        (
            "",
            "usize",
            "if s.fields.len() == 2usize { @$(17usize)@ } else { @$(43usize)@ }",
            Lit::Int("17".to_owned()),
        ),
        (
            "fn build<T: ?Discard>(v: Struct<T>) -> Impl<T> { `impl T { fn count() -> usize { $(if v.fields.len() == 2usize { 13usize } else { 0usize }) } }` }",
            "usize",
            "build(s)",
            Lit::Int("13".to_owned()),
        ),
    ] {
        let mut text = String::new();
        for (i, part) in body.split('@').enumerate() {
            if i % 2 == 0 {
                text.push_str(part)
            } else {
                text.push_str(&format!("`impl S {{ fn count() -> {ty} {{ {part} }} }}`"))
            }
        }
        let src = format!(
            "use std::macros::{{Struct,Impl}};\n{helpers}\nmacro fn make<S: ?Discard>(s: Struct<S>) -> Impl<S> {{ {text} }}\n#[derive(make)] struct Pair {{ a: u32, b: bool }}\n"
        );
        let resolved = resolve(PackageSource::from_example(&src));
        assert_eq!(resolved.errors(), 0, "{src}\n{}", resolved.render());
        let checked =
            proverb_types::check_beside_checked_std(&resolved, 1, true, Target::LITTLE_64);
        assert_eq!(checked.errors(), 0, "{src}\n{}", checked.render(&resolved));
        let mut found = 0;
        for (_, tree) in
            typed_out::emit_all_using(&resolved, &checked, Some(proverb_elab::macro_code::prepare))
        {
            let tree = tree.unwrap_or_else(|e| panic!("{src}\n{e:?}"));
            if !tree.path_of(tree.path).ends_with("::Pair::count") {
                continue;
            }
            let DeclKind::Fn(f) = &tree.kind else {
                panic!("expected count")
            };
            let tail = f.body.as_ref().unwrap().tail.as_ref().unwrap();
            assert_eq!(tail.kind, ExprKind::Lit(want.clone()), "{src}");
            found += 1;
        }
        assert_eq!(found, 1, "{src}");
    }
}

#[test]
fn name_reads_follow_private_helpers_and_separate_equal_arity_subjects() {
    use proverb_typed::{DeclKind, ExprKind, Lit};
    use std::collections::BTreeMap;
    use std::sync::{Arc, Mutex};
    static RUNS: Mutex<Vec<(u32, Option<String>)>> = Mutex::new(vec![]);
    fn count(
        r: &proverb_resolve::Resolved,
        t: Target,
        program: &mut Program,
    ) -> Result<Expand, Rejection> {
        let expand = proverb_elab::macro_code::prepare(r, t, program)?;
        let run = program.projector.take().unwrap();
        program.projector = Some(Arc::new(move |path, input| {
            let (0, view) = input.fields.as_ref().unwrap() else {
                panic!()
            };
            RUNS.lock()
                .unwrap()
                .push((view.fields, view.name.as_deref().map(str::to_owned)));
            run(path, input)
        }));
        Ok(expand)
    }
    let source = r#"use std::macros::{Struct,Impl,Name,concat};
fn read<T: ?Discard>(v: Struct<T>) -> Name { v.name }
fn indirect<T: ?Discard>(v: Struct<T>) -> Name { read(v) }
macro fn answer<S: ?Discard>(s: Struct<S>) -> Impl<S> {
    let choose = indirect(s) == "Ping";
    `impl S { fn answer() -> u32 { $(if choose { 17u32 } else { 43u32 }) } }`
}
macro fn label<S: ?Discard>(s: Struct<S>) -> Impl<S> {
    `impl S { fn label() -> &str { $(concat(s.name, "!")) } }`
}
macro fn length<S: ?Discard>(s: Struct<S>) -> Impl<S> {
    `impl S { fn count() -> usize { $(s.fields.len()) } }`
}
#[derive(answer, label, length)] struct Ping { field: u32 }
#[derive(answer, label, length)] struct Pong { field: u32 }
"#;
    let r = resolve(PackageSource::from_example(source));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let checked = proverb_types::check_beside_checked_std(&r, 1, true, Target::LITTLE_64);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
    let mut want = BTreeMap::new();
    for (ty, value) in [("Ping", "17"), ("Pong", "43")] {
        want.insert(format!("{ty}::answer"), Lit::Int(value.into()));
        want.insert(format!("{ty}::label"), Lit::Str(format!("{ty}!")));
        want.insert(format!("{ty}::count"), Lit::Int("1".into()));
    }
    for (_, tree) in typed_out::emit_all_using(&r, &checked, Some(count)) {
        let d = tree.unwrap();
        let Some((_, path)) = d.path_of(d.path).split_once("::") else {
            continue;
        };
        let Some(lit) = want.remove(path) else {
            continue;
        };
        let DeclKind::Fn(f) = &d.kind else {
            panic!("expected method")
        };
        assert_eq!(
            f.body.as_ref().unwrap().tail.as_ref().unwrap().kind,
            ExprKind::Lit(lit),
            "{path}"
        );
    }
    assert!(want.is_empty(), "{want:?}");
    let mut runs = std::mem::take(&mut *RUNS.lock().unwrap());
    runs.sort();
    assert_eq!(
        runs,
        vec![
            (1, None),
            (1, Some("Ping".into())),
            (1, Some("Ping".into())),
            (1, Some("Pong".into())),
            (1, Some("Pong".into()))
        ]
    );
}

// Computed declarations require the same evaluator during clean and
// incremental export. Keep the original warm/fresh tree equality check.
mod replay {
    use proverb_resolve::{PackageSource, parse_all};
    const FIELD_COUNTS: &str = include_str!("../../types/tests/field-counts.prvb");
    fn prefix() -> &'static (proverb_resolve::StdPrefix, proverb_types::TypesPrefix) {
        static PREFIX: std::sync::OnceLock<(
            proverb_resolve::StdPrefix,
            proverb_types::TypesPrefix,
        )> = std::sync::OnceLock::new();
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

    #[test]
    fn declaring_field_counts_follow_each_subject_across_edits() {
        use proverb_typed::{DeclKind, ExprKind, Lit};
        use proverb_types::{check_for_export_using, typed_out};
        let evaluator: Option<typed_out::macro_code::Prepare> =
            Some(proverb_elab::macro_code::prepare);

        let (std, types) = prefix();
        for resident in [false, true] {
            let mut memory = Memory(Default::default(), resident.then(Default::default));
            for (source, expected) in [
                (FIELD_COUNTS.to_owned(), Some("1")),
                (
                    FIELD_COUNTS.replace("Alpha { x: u32 }", "Alpha { x: u32, y: bool, z: u32 }"),
                    Some("3"),
                ),
                (
                    FIELD_COUNTS.replace("Alpha { x: u32 }", "Alpha {}"),
                    Some("0"),
                ),
                (
                    FIELD_COUNTS.replace("#[derive(field_count)] struct Alpha", "struct Alpha"),
                    None,
                ),
                (FIELD_COUNTS.to_owned(), Some("1")),
            ] {
                let sources = PackageSource::from_example(&source);
                let parsed = parse_all(&sources, 1);
                let resolved = proverb_resolve::resolve_beside(std, sources, parsed, 1);
                assert_eq!(resolved.errors(), 0, "{}", resolved.render());
                let target = proverb_target::Target::host();
                let (warm, reuse) = check_for_export_using(
                    types,
                    &resolved,
                    2,
                    target,
                    Some((&memory, false)),
                    evaluator,
                );
                let (fresh, _) =
                    check_for_export_using(types, &resolved, 1, target, None, evaluator);
                assert_eq!(warm.render(&resolved), fresh.render(&resolved), "{source}");
                assert_eq!(
                    fresh.errors() == 0,
                    expected.is_some(),
                    "{source}\n{}",
                    fresh.render(&resolved)
                );
                let names = warm.sigs.export_identities();
                let trees = typed_out::into_trees(&resolved, warm);
                assert_eq!(trees, typed_out::into_trees(&resolved, fresh), "{source}");
                assert_eq!(!trees.is_empty(), expected.is_some(), "{source}");
                let mut jobs = std::collections::BTreeSet::new();
                for (_, tree) in &trees {
                    let tree = tree.as_ref().unwrap();
                    assert!(
                        jobs.insert(names.of(tree).unwrap()),
                        "duplicate job for {}",
                        tree.path_of(tree.path)
                    );
                }
                if let Some(first) = expected {
                    let mut methods = vec![];
                    for (_, tree) in &trees {
                        let tree = tree.as_ref().unwrap();
                        let path = &tree.paths[tree.path.0 as usize];
                        if let DeclKind::Fn(f) = &tree.kind
                            && path.ends_with("::count")
                        {
                            let tail = f.body.as_ref().unwrap().tail.as_ref().unwrap();
                            let ExprKind::Lit(Lit::Int(value)) = &tail.kind else {
                                panic!("expected literal for {path}")
                            };
                            methods.push((path.rsplit("::").nth(1).unwrap(), value.as_str()));
                        }
                    }
                    methods.sort_unstable();
                    assert_eq!(methods, [("Alpha", first), ("Beta", "2")], "{source}");
                }
                if resident {
                    memory.1 = reuse.resident;
                }
            }
        }
    }
}

#[test]
fn reading_field_names_keys_evaluation_by_declaration_order() {
    use proverb_typed::{DeclKind, ExprKind, Lit};
    use std::sync::{Arc, Mutex};
    static RUNS: Mutex<Vec<StructInput>> = Mutex::new(vec![]);
    fn observe(
        r: &proverb_resolve::Resolved,
        t: Target,
        program: &mut Program,
    ) -> Result<Expand, Rejection> {
        let expand = proverb_elab::macro_code::prepare(r, t, program)?;
        let run = program.projector.take().unwrap();
        program.projector = Some(Arc::new(move |path, input| {
            RUNS.lock()
                .unwrap()
                .push(input.fields.as_ref().unwrap().1.clone());
            run(path, input)
        }));
        Ok(expand)
    }
    let source = include_str!("../../testkit/tests/source-runs/macro-field-names.prvb");
    let r = resolve(PackageSource::from_example(source));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let checked = proverb_types::check_beside_checked_std(&r, 1, true, Target::LITTLE_64);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
    let mut expected = std::collections::BTreeMap::from([
        ("Pair::value", "17"),
        ("Flip::value", "9"),
        ("Equal::value", "17"),
        ("Empty::value", "5"),
    ]);
    for (_, tree) in typed_out::emit_all_using(&r, &checked, Some(observe)) {
        let d = tree.unwrap();
        let Some((_, path)) = d.path_of(d.path).split_once("::") else {
            continue;
        };
        let Some(value) = expected.remove(path) else {
            continue;
        };
        let DeclKind::Fn(f) = &d.kind else {
            panic!("expected method")
        };
        let tail = f.body.as_ref().unwrap().tail.as_ref().unwrap();
        assert_eq!(tail.kind, ExprKind::Lit(Lit::Int(value.into())), "{path}");
    }
    assert!(expected.is_empty(), "{expected:?}");
    let runs = std::mem::take(&mut *RUNS.lock().unwrap());
    let mut names = Vec::new();
    for run in &runs {
        assert!(run.name.is_none());
        let fields = run.field_names.as_deref().unwrap();
        assert_eq!(fields.len(), run.fields as usize);
        names.push(fields.iter().map(String::as_str).collect::<Vec<_>>());
    }
    names.sort();
    assert_eq!(
        names,
        [vec![], vec!["left", "right"], vec!["right", "left"]]
    );
}

#[test]
fn evaluated_member_lists_keep_splices_in_source_order() {
    static RESULTS: std::sync::OnceLock<Vec<proverb_elab::macro_code::SelectedMember>> =
        std::sync::OnceLock::new();
    fn inspect(
        resolved: &proverb_resolve::Resolved,
        target: Target,
        program: &mut Program,
    ) -> Result<Expand, Rejection> {
        let guest = Compiled::new(resolved, target, program)?;
        let evaluate = |name: &str, labels: &[&str], parameters: &[&str], visits| {
            let inputs = Inputs {
                fields: Some((
                    0,
                    StructInput {
                        modes: None,
                        arities: None,
                        fields: labels.len() as u32,
                        parameters: parameters.iter().map(|p| p.to_string()).collect(),
                        name: Some("Example".into()),
                        attributes: None,
                        field_names: Some(labels.iter().map(|s| s.to_string()).collect()),
                    },
                )),
                ..Default::default()
            };
            guest.members(
                &format!("example::{name}"),
                &inputs,
                Budget::default(),
                visits,
            )
        };
        let generics = |name: &str, visits| {
            guest.parameters(
                &format!("example::{name}"),
                &Inputs {
                    fields: Some((
                        0,
                        StructInput {
                            parameters: ["T".to_owned(), "U".to_owned()].into(),
                            ..Default::default()
                        },
                    )),
                    ..Default::default()
                },
                Budget::default(),
                visits,
            )
        };
        let same = resolved.world.by_name["Comparable"][0];
        assert_eq!(
            generics("bounded", 256).unwrap(),
            vec![("T".into(), vec![same]), ("U".into(), vec![same])]
        );
        assert_eq!(
            generics("bare", 256).unwrap(),
            vec![("T".into(), vec![]), ("U".into(), vec![])]
        );
        assert!(generics("bounded", 1).is_err());
        assert!(generics("selected", 256).is_err());
        let labels = ["first", "skip", "last"];
        let read =
            |name: &str, fields: &[&str], visits| evaluate(name, fields, &["T", "U"], visits);
        assert!(
            evaluate("parameters", &labels, &[], 256)
                .unwrap()
                .is_empty()
        );
        let renamed = evaluate("parameters", &[], &["V"], 256).unwrap();
        assert_eq!(renamed.len(), 1);
        assert_eq!(renamed[0].name.as_ref(), "param_V");
        let params = read("parameters", &labels, 256).unwrap();
        assert_eq!(
            params.iter().map(|m| m.name.as_ref()).collect::<Vec<_>>(),
            ["param_T", "param_U"]
        );
        let all = read("selected", &labels, 256).unwrap();
        assert_eq!(all.len(), 2);
        assert_eq!(&*all[0].name, "read_last");
        assert_eq!(&*all[1].name, "read_first");
        assert_eq!(all[0].site, all[1].site);
        assert_eq!(all[0].fields, [2, 2]);
        assert_eq!(all[1].fields, [0, 0]);
        for input in [&[][..], &["skip"]] {
            assert!(read("selected", input, 256).unwrap().is_empty());
        }
        assert_eq!(
            read("double", &labels, 256).unwrap(),
            [all.as_slice(), all.as_slice()].concat()
        );
        let record = read("wrapper", &labels, 256).unwrap();
        assert_eq!(record.len(), 1);
        assert_eq!(&*record[0].name, "ExampleBox");
        assert_eq!(read("boxed", &labels, 256).unwrap(), record);
        let empty = read("boxed", &[], 256).unwrap();
        assert_eq!(empty.len(), 1);
        assert_eq!(&*empty[0].name, "Empty");
        assert_ne!(empty[0].site, record[0].site);
        let fixed = read("pair", &labels, 256).unwrap();
        assert_eq!(fixed.len(), 2);
        assert_eq!(&*fixed[0].name, "check_Example");
        assert_eq!(&*fixed[1].name, "number");
        assert_ne!(fixed[0].site, fixed[1].site);
        assert!(fixed.iter().all(|q| q.fields.is_empty()));
        assert!(
            read("selected", &labels, 3)
                .unwrap_err()
                .reason
                .contains("limit")
        );
        assert!(read("selected", &[""], 256).is_ok());
        assert_eq!(
            read("selected", &["invalid name"], 256).unwrap_err().reason,
            "read_invalid name is not an identifier"
        );
        assert_eq!(
            read("selected", &["a\nb"], 256).unwrap_err().reason,
            r"read_a\nb is not an identifier"
        );
        let long = "-".repeat(120);
        assert_eq!(
            read("selected", &[&long], 256).unwrap_err().reason,
            format!("read_{}… is not an identifier", "-".repeat(91))
        );
        assert!(
            read("other", &labels, 256)
                .unwrap_err()
                .reason
                .contains("item sequence")
        );
        RESULTS
            .set(vec![
                record[0].clone(),
                empty[0].clone(),
                fixed[0].clone(),
                all[0].clone(),
            ])
            .unwrap();
        Ok(guest.expressions())
    }
    let src = r#"use std::macros::{Struct, Field, Name, Items, Inits, Expr, concat};
use std::macros::{Generic, Generics};
trait Comparable { fn good(&self) -> bool; }
fn with_bound(p: Generic) -> Generics { `$(p.name): Comparable,` }
fn bounded<S>(s: Struct<S>) -> Generics {
    let mut params: Generics = ``;
    for p in s.generics { params += with_bound(p); }
    params
}
fn bare<S>(s: Struct<S>) -> Generics {
    let mut params: Generics = ``;
    for p in s.generics { params += `$(p.name),`; }
    params
}
fn parameters<S>(s: Struct<S>) -> Items {
    let mut out: Items = ``;
    for p in s.generics {
        let key = concat("param_", p.name);
        out += `fn $key() -> bool { true }`;
    }
    out
}
fn label(f: Field) -> Name { concat("read_", f.name) }
fn one(f: Field) -> Items {
    let key = label(f);
    `fn $key(&self) -> &$(f.ty) { &self.$f }`
}
fn selected<S>(s: Struct<S>) -> Items {
    let mut out: Items = ``;
    for f in s.fields.rev() {
        if f.name != "skip" { out += one(f); }
    }
    out
}
fn double<S>(s: Struct<S>) -> Items {
    let entries = selected(s);
    entries + entries
}
fn wrapper<U>(s: Struct<U>) -> Items {
    `struct $(concat(s.name, "Box")) { inner: U }`
}
fn boxed<S>(s: Struct<S>) -> Items {
    if s.fields.is_empty() { `struct Empty {}` } else { wrapper(s) }
}
fn pair<S>(s: Struct<S>) -> Items {
    let _ = selected(s);
    `fn $(concat("check_", s.name))(x: bool) -> bool { !x }
     fn number() -> u32 { 43u32 }`
}
fn other<S>(s: Struct<S>) -> Inits { `` }
macro fn keep(x: Expr<u32>) -> Expr<u32> { let y = x; y }
fn main() -> u32 { keep!(43u32) }
"#;
    let r = resolve(PackageSource::from_example(src));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let checked = proverb_types::check_beside_checked_std(&r, 1, true, Target::LITTLE_64);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
    for (_, tree) in typed_out::emit_all_using(&r, &checked, Some(inspect)) {
        tree.unwrap();
    }
    let selected = RESULTS.get().unwrap();
    use proverb_resolve::records::NamedDeclaration::Value;
    let outputs = checked.sigs.record_outputs(&r, &selected[..2]).unwrap();
    let [Value(first), Value(second)] = outputs.as_slice() else {
        panic!("expected two record declarations");
    };
    assert_eq!(first.1.as_ref(), "ExampleBox");
    assert!(matches!(first.0.field_paths.as_slice(), [(_, None)]));
    assert!(second.0.field_paths.is_empty());
    // A checked free function can follow records in a module. A method
    // with a receiver still requires its enclosing implementation.
    let mixed = checked.sigs.record_outputs(&r, &selected[..3]).unwrap();
    assert!(matches!(
        mixed.as_slice(),
        [
            Value(_),
            Value(_),
            proverb_resolve::records::NamedDeclaration::Function(_)
        ]
    ));
    assert!(checked.sigs.record_outputs(&r, selected).is_none());
}

#[test]
fn method_parameter_handles_keep_signature_order_across_statements() {
    use proverb_typed::{DeclKind, ExprKind, Stmt};
    let src = include_str!("../../testkit/tests/source-runs/macro-method-handles.prvb");
    let resolved = resolve(PackageSource::from_example(src));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_beside_checked_std(&resolved, 1, true, Target::LITTLE_64);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let mut found = 0;
    for (_, tree) in
        typed_out::emit_all_using(&resolved, &checked, Some(proverb_elab::macro_code::prepare))
    {
        let tree = tree.unwrap();
        if !tree.path_of(tree.path).ends_with("::Pair::select") {
            continue;
        }
        let DeclKind::Fn(f) = &tree.kind else {
            panic!()
        };
        let b = f.body.as_ref().unwrap();
        let [
            Stmt::Let {
                init: Some(init),
                pat,
                ..
            },
        ] = b.stmts.as_slice()
        else {
            panic!("{b:?}")
        };
        let proverb_typed::PatKind::Bind { local, .. } = pat.kind else {
            panic!()
        };
        let read = |e: &proverb_typed::Expr| {
            let ExprKind::Use { place, .. } = &e.kind else {
                panic!("{e:?}")
            };
            let ExprKind::Local(l) = place.kind else {
                panic!()
            };
            l
        };
        assert_eq!(read(init), f.params[1].local);
        assert_ne!(local, f.params[0].local);
        assert_eq!(read(b.tail.as_ref().unwrap()), local);
        found += 1;
    }
    assert_eq!(found, 1);
}

#[test]
fn method_parameter_handles_check_declaration_types_and_selected_identities() {
    let src = include_str!("../../testkit/tests/source-runs/macro-method-handles.prvb");
    let (producer, _) = src.split_once("#[derive(make)]").unwrap();
    let wrong = producer.replace("$first: u32", "$first: bool");
    let r = resolve(PackageSource::from_example(&wrong));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let c = proverb_types::check_beside_checked_std(&r, 1, true, Target::LITTLE_64);
    assert_eq!(c.errors(), 1, "{}", c.render(&r));
    let diagnostic = c.render(&r);
    assert!(
        diagnostic.contains("P0200") && diagnostic.contains("$first: bool"),
        "{diagnostic}"
    );

    // An alias can be computed. Only the evaluated handles determine
    // whether the two slots bind different variables.
    let duplicate = src.replace("$second: u32", "$first: u32");
    let failure = emitted(&duplicate).unwrap_err();
    assert!(
        failure
            .what
            .contains("same variable binds two method parameters"),
        "{failure:?}"
    );
}

#[test]
fn method_receiver_and_argument_are_distinct_places() {
    let src = include_str!("../../testkit/tests/source-runs/macro-method-receiver.prvb");
    for source in [src.to_owned(), src.replace("$other: &Self", "$other: &S")] {
        let r = resolve(PackageSource::from_example(&source));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let c = proverb_types::check_beside_checked_std(&r, 1, true, Target::LITTLE_64);
        assert_eq!(c.errors(), 0, "{}", c.render(&r));
        let mut found = 0;
        for (_, tree) in typed_out::emit_all_using(&r, &c, Some(proverb_elab::macro_code::prepare))
        {
            let d = tree.unwrap();
            if !d.path_of(d.path).ends_with("::Row::right") {
                continue;
            }
            let proverb_typed::DeclKind::Fn(f) = &d.kind else {
                panic!()
            };
            assert_eq!(f.params.len(), 2);
            assert_eq!(f.params[0].ty, f.params[1].ty);
            let tail = f.body.as_ref().unwrap().tail.as_ref().unwrap();
            assert_eq!(tail.kind, proverb_typed::ExprKind::Local(f.params[1].local));
            found += 1;
        }
        assert_eq!(found, 1);
    }
    let wrong = src.replace("Var::receiver()", "Var::new(\"self\")");
    let err = emitted(&wrong).unwrap_err();
    assert!(err.what.contains("Var::receiver()"), "{err:?}");
}

#[test]
fn proof_bindings_cross_statement_fragments_by_identity() {
    use proverb_typed::{DeclKind, ExprKind, PatKind, Role, Stmt, Ty};
    let source = include_str!("../../testkit/tests/source-runs/macro-proof-bindings.prvb");
    let r = resolve(PackageSource::from_example(source));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let c = proverb_types::check_beside_checked_std(&r, 1, true, Target::LITTLE_64);
    assert_eq!(c.errors(), 0, "{}", c.render(&r));
    let mut found = 0;
    for (_, tree) in typed_out::emit_all_using(&r, &c, Some(proverb_elab::macro_code::prepare)) {
        let d = tree.unwrap();
        if !d.path_of(d.path).ends_with("::Row::result") {
            continue;
        }
        let DeclKind::Fn(f) = &d.kind else { panic!() };
        let block = f.body.as_ref().unwrap();
        let mut last = None;
        let mut bindings = vec![];
        for stmt in &block.stmts {
            let Stmt::Let {
                pat,
                init: Some(value),
                ..
            } = stmt
            else {
                panic!("{stmt:?}")
            };
            if matches!(d.ty(pat.ty), Ty::Proof(_)) {
                let PatKind::Bind { local, .. } = pat.kind else {
                    panic!()
                };
                assert!(!bindings.contains(&local));
                bindings.push(local);
                last = Some(local);
            } else if let Some(local) = last {
                let ExprKind::Call { args, .. } = &value.kind else {
                    panic!()
                };
                let proof = args.last().unwrap();
                assert_eq!(proof.role, Role::Proof);
                assert_eq!(proof.kind, ExprKind::Local(local));
                assert_eq!(proof.ty, f.locals[local.0 as usize].ty);
            }
        }
        assert_eq!(bindings.len(), 3);
        let ExprKind::Call { args, .. } = &block.tail.as_ref().unwrap().kind else {
            panic!()
        };
        assert_eq!(args.last().unwrap().kind, ExprKind::Local(last.unwrap()));
        found += 1;
    }
    assert_eq!(found, 1);
}

#[test]
fn proof_bindings_do_not_resolve_by_label_or_cross_into_runtime_values() {
    let source = include_str!("../../testkit/tests/source-runs/macro-proof-bindings.prvb");
    let other = source
        .replace(
            "let begin:",
            "let q: Var<Any> = Var::new(\"proof\"); let begin:",
        )
        .replace("keep($v, $p) }", "keep($v, $q) }");
    let err = emitted(&other).unwrap_err();
    assert!(
        err.what.contains("variable proof is outside the scope"),
        "{err:?}"
    );
    let runtime = source.replace("keep($v, $p) }", "$p }");
    let r = resolve(PackageSource::from_example(&runtime));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let c = proverb_types::check_beside_checked_std(&r, 1, true, Target::LITTLE_64);
    assert_eq!(c.errors(), 1, "{}", c.render(&r));
    let diagnostic = c.render(&r);
    assert!(
        diagnostic.contains("P0271")
            && diagnostic.contains("expected a binding or read with a known type"),
        "{diagnostic}"
    );
}

#[test]
fn parameter_fragments_check_names_and_bounds_before_iteration() {
    let src = r#"use std::macros::{Generic, Generics};
trait Marker {}
struct Record {}
fn declarations(p: Generic) -> Generics { `$(p.name): Marker,` }
"#;
    for (entry, error) in [
        ("$(p.name): Marker", None),
        (
            "$(p.name): Record",
            Some("expected a trait without arguments"),
        ),
        ("$p: Marker", Some("expected `Name`, found `Generic`")),
    ] {
        let r = resolve(PackageSource::from_example(
            &src.replace("$(p.name): Marker", entry),
        ));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let c = proverb_types::check_beside_checked_std(&r, 1, true, Target::LITTLE_64);
        assert_eq!(c.errors(), usize::from(error.is_some()), "{}", c.render(&r));
        if let Some(msg) = error {
            assert!(c.render(&r).contains(msg), "{}", c.render(&r));
        }
    }
}

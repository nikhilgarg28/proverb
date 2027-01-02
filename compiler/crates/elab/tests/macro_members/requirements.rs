use super::{Memory, PackageSource, check_for_export, parse_all, prefix, typed_out};

#[test]
fn executed_requirements_follow_subject_edits() {
    let text = r#"use std::macros::{Struct, Impl, FieldOf};
trait Value: ?Send { fn value(&self) -> u32; }
impl Value for u32 { fn value(&self) -> u32 { self } }
trait Read: ?Send { fn read(&self) -> u32; }
derive Read using read;
macro fn read<S>(s: Struct<S>) -> Impl<S: Read> {
    for f in s.fields {
        if f.name == "data" {
            let g: Some<|T: Value| -> FieldOf<S,T>> = f.require();
            return `impl Read for S { fn read(&self) -> u32 { self.$g.value() } }`;
        }
    }
    `impl Read for S { fn read(&self) -> u32 { 0u32 } }`
}
#[derive(Read)]
struct Entry { skip: bool, data: u32 }
"#;
    // Discard the witness to distinguish the executed obligation from
    // ordinary method resolution in the emitted code.
    let unused = text
        .replace("self.$g.value()", "1u32")
        .replace("let g:", "let _g:");
    let multi = unused.clone() + "\n#[derive(Read)] struct Missing { skip: bool, data: bool }";
    let middle = unused.replace("data: u32", "data: bool");
    let forward = unused
        .replace("T: Value", "T: Read")
        .replace("data: u32", "data: Child")
        + "\n#[derive(Read)] struct Child {}";
    let nested = forward
        .replace("let _g:", "let g:")
        .replace("1u32", "self.$g.read()");
    let indirect = nested.replace("self.$g.read()", "helper(self.$g.read())")
        + "\nfn helper(_v: u32) -> u32 { let c = Child {};\n    c.read()\n}";
    let raw = text.replace(
        "let g: Some<|T: Value| -> FieldOf<S,T>> = f.require();",
        "let g = f;",
    );
    let bad_type = text.replace("FieldOf<S,T>", "FieldOf<S,u32>");
    let missing = "error[P0271]: field `data` requires `Value`";
    // One helper introduces a witness and a second transports it with
    // a renamed binder. Only the signature exposes the hidden bound.
    let helpers = r#"
fn retain<S>(g: Some<|T: Value| -> FieldOf<S, T>>) -> Some<|U: Value| -> FieldOf<S, U>> {
    g
}
fn checked<S>(f: Field) -> Some<|T: Value| -> FieldOf<S, T>> {
    f.require()
}
"#;
    let helper = text
        .replace("Impl, FieldOf", "Impl, Field, FieldOf")
        .replace("= f.require();", "= retain(checked(f));")
        + helpers;
    let ignored = helper
        .replace("self.$g.value()", "1u32")
        .replace("let g:", "let _g:");
    let bad_return = helper
        .replace("retain(checked(f))", "checked(f)")
        .replace("U: Value", "U: Read");
    let inferred = helper.replace(
        "let g: Some<|T: Value| -> FieldOf<S,T>> = retain(checked(f));",
        "let captured = checked<S>(f); let g = retain(captured);",
    );
    // Subject identity comes from the helper's actual type arguments.
    let second = inferred
        .replace("fn checked<S>", "fn checked<A,S>")
        .replace("checked<S>(f)", "checked<bool,S>(f)");
    // The hidden requirement belongs to the field's subject even when
    // a helper discards the witness and returns an unrelated value.
    let discarded = second.replace("self.$g.value()", "1u32").replace(
        "let captured = checked<bool,S>(f); let g = retain(captured);",
        "let _n = inspect<S,bool>(f);",
    ) + "
fn inspect<X,Y>(f: Field) -> u32 {
    let _g = checked<Y,X>(f);
    1u32
}
";
    let variants = [
        (discarded.clone(), "", ""),
        (
            discarded.replace("inspect<S,bool>", "inspect<bool,S>"),
            "error[P0271]: field witness belongs to another subject",
            "9:22",
        ),
        (discarded, "", ""),
        (second.clone(), "", ""),
        (
            second.replace("checked<bool,S>", "checked<S,bool>"),
            "error[P0271]: field witness belongs to another subject",
            "9:52",
        ),
        (second, "", ""),
        (inferred.clone(), "", ""),
        (inferred.replace("data: u32", "spare: bool"), "", ""),
        (
            helper.replace(
                "let g: Some<|T: Value| -> FieldOf<S,T>> = retain(checked(f))",
                "let g = checked<u32>(f)",
            ),
            "error[P0271]: field witness belongs to another subject",
            "9:17",
        ),
        (inferred, "", ""),
        (text.to_owned(), "", ""),
        (unused.clone(), "", ""),
        (multi, missing, "18:46"),
        (middle.clone(), missing, "16:28"),
        (format!("\n\n{middle}"), missing, "18:28"),
        (unused, "", ""),
        (middle.replace("data: bool", "other: bool"), "", ""),
        (helper.clone(), "", ""),
        (ignored.replace("data: u32", "data: bool"), missing, "16:28"),
        (ignored.replace("data: u32", "spare: bool"), "", ""),
        (
            bad_return,
            "error[P0200]: expected `Some<|S1: Read| -> FieldOf<S, S1>>`",
            "19:5",
        ),
        (
            helper.replace("retain(checked(f))", "retain<S>(f.require())"),
            "",
            "",
        ),
        (helper, "", ""),
        (forward, "", ""),
        (nested.clone(), "", ""),
        (nested.clone(), "", ""),
        (
            indirect,
            "error[P0271]: a declaring macro depends on a generated method",
            ":20:5",
        ),
        (nested, "", ""),
        (raw, "error[P0203]: no declared bound", "10:71"),
        (
            bad_type,
            "error[P0271]: invalid static field requirement",
            "9:25",
        ),
        (
            text.replace("let g: Some<|T: Value| -> FieldOf<S,T>>", "let g"),
            "error[P0271]: give `require` a static FieldOf target",
            "9:21",
        ),
        (
            text.replace("T: Value", "T: Read + Value"),
            "error[P0271]: field `data` requires `Read`",
            "16:28",
        ),
        (text.to_owned(), "", ""),
    ];
    check_edits(&variants);
}

const SAME: &str = r#"use std::macros::{Struct, FieldOf, Impl, Var, Stmts};
trait Same { fn same(&self, other: &Self) -> bool; }
impl Same for u32 { fn same(&self, other: &Self) -> bool { self == other } }
impl<T: Same> Same for Option<T> { fn same(&self, other: &Self) -> bool { true } }
impl<T: Same> Same for Ptr<T> { fn same(&self, other: &Self) -> bool { true } }

macro fn same<S>(s: Struct<S>) -> Impl<S: Same> {
    let me: Var<S> = Var::receiver();
    let other: Var<S> = Var::new("other");
    let ok: Var<bool> = Var::new("ok");
    let mut body: Stmts = ``;
    for f in s.fields {
        let g: Some<|T: Same| -> FieldOf<S, T>> = f.require();
        body += `$ok = $ok && $me.$g.same(&$other.$g);`;
    }
    `impl Same for S { fn same(&$me, $other: &Self) -> bool { let mut $ok = true; $body; $ok } }`
}

derive Same using same;

"#;

#[test]
fn executed_requirements_see_the_complete_implementation_batch() {
    // The method call in the quote can query Same before either impl
    // exists. Ptr keeps the snapshot graph acyclic while the two field
    // requirements reach one another through generic implementations.
    let both = SAME.to_owned()
        + r#"#[derive(Same)]
struct A { id: u32, b: Option<Ptr<B>> }

#[derive(Same)]
struct B { id: u32, a: Option<Ptr<A>> }
"#;
    let no_a = both.replace("#[derive(Same)]\nstruct A", "struct A");
    let no_b = both.replace("#[derive(Same)]\nstruct B", "struct B");
    check_edits(&[
        (both.to_owned(), "", ""),
        (both.to_owned(), "", ""),
        (no_a, "error[P0271]: field `a` requires `Same`", ":24:21"),
        (both.to_owned(), "", ""),
        (no_b, "error[P0271]: field `b` requires `Same`", ":22:21"),
        (both.to_owned(), "", ""),
    ]);
}

#[test]
fn subject_and_field_discard_bounds_are_independent() {
    // A shared borrow of a linear field needs no Discard evidence, but
    // omitting either permission must still reject the respective type.
    let valid = SAME
        .replace("same<S>", "same<S: ?Discard>")
        .replace("T: Same", "T: ?Discard + Same")
        .replace("Ptr<T>", "Box<T, Malloc>")
        + "#[derive(!Discard, Same)]\nstruct Entry { id: u32, b: Box<u32, Malloc> }";
    check_edits(&[
        (valid.clone(), "", ""),
        (
            valid.replace("same<S: ?Discard>", "same<S>"),
            "error[P0271]: the declaring macro requires a Discard subject",
            ":21:20",
        ),
        (valid.clone(), "", ""),
        (
            valid.replace("Some<|T: ?Discard + Same", "Some<|T: Same"),
            "error[P0271]: field `b` requires `Discard`",
            ":22:25",
        ),
        (
            valid.replace("Box<u32, Malloc>", "Box<bool, Malloc>"),
            "error[P0271]: field `b` requires `Same`",
            ":22:25",
        ),
        (valid, "", ""),
    ]);
}

fn check_edits(variants: &[(String, &str, &str)]) {
    let (std, types) = prefix();
    for resident in [false, true] {
        let mut memory = Memory(Default::default(), resident.then(Default::default));
        let mut previous = None;
        for (source, message, location) in variants {
            let files = PackageSource::from_example(source);
            let parsed = parse_all(&files, 1);
            let r = proverb_resolve::resolve_beside(std, files, parsed, 1);
            assert_eq!(r.errors(), 0, "{}", r.render());
            if let Some(saved) = &mut memory.1 {
                saved.advance(&r, 2, |_| false);
            }
            let (c, reuse) = check_for_export(types, &r, 2, std.target(), Some((&memory, false)));
            if !resident && previous == Some(source) {
                assert!(
                    reuse.bodies.reused > 0,
                    "expected cached bodies on an unchanged input"
                );
            }
            previous = Some(source);
            if resident {
                memory.1 = reuse.resident;
            }
            let (fresh, _) = check_for_export(types, &r, 1, std.target(), None);
            let rendered = c.render(&r);
            assert_eq!(rendered, fresh.render(&r));
            assert_eq!(c.errors() == 0, message.is_empty(), "{source}\n{rendered}");
            if message.is_empty() {
                let trees = typed_out::into_trees(&r, c);
                assert!(!trees.is_empty() && trees.iter().all(|(_, tree)| tree.is_ok()));
                assert_eq!(trees, typed_out::into_trees(&r, fresh));
            } else {
                assert!(
                    rendered.starts_with(*message)
                        && rendered.lines().nth(1).unwrap().ends_with(*location),
                    "{source}\n{rendered}"
                );
            }
        }
    }
}

#[test]
fn unrepresented_declarations_do_not_imply_missing_field_evidence() {
    let mixed = r#"use std::macros::{Struct, Impl, FieldOf};
trait Extra {}
trait Read { fn read(&self) -> u32; }
impl Read for u32 { fn read(&self) -> u32 { self } }
derive Read using read;
macro fn read<S>(s: Struct<S>) -> Impl<S: Read> {
    for f in s.fields {
        let _g: Some<|T: Read| -> FieldOf<S,T>> = f.require();
    }
    `impl Read for S { fn read(&self) -> u32 { 1u32 } }`
}
#[derive(Read, Extra)]
struct Entry { x: u32, y: u32 }
"#;
    let ok = mixed.replace(", Extra", "");
    let missing = ok.replace("y: u32", "y: bool");
    for (src, expected, token) in [
        (
            mixed,
            "error[P0271]: Extra cannot be derived for `Entry`",
            "Extra",
        ),
        (&ok, "", ""),
        (&missing, "error[P0271]: field `y` requires `Read`", "y"),
    ] {
        let (r, c) = super::after_prefix(PackageSource::from_example(src));
        assert_eq!(r.errors(), 0, "{}", r.render());
        assert_eq!(
            c.errors(),
            usize::from(!expected.is_empty()),
            "{}",
            c.render(&r)
        );
        if !expected.is_empty() {
            let text = c.render(&r);
            assert!(text.starts_with(expected), "{text}");
            let d = c
                .files
                .iter()
                .flat_map(|f| &f.diags)
                .find(|d| !d.is_warning())
                .unwrap();
            let span = d.primary.span;
            assert_eq!(&src[span.start as usize..span.end as usize], token);
            assert!(span.start as usize > src.find("#[derive(").unwrap());
            if token == "Extra" {
                assert_eq!(d.primary.text, "this trait has no registered derive macro");
            }
            if token == "y" {
                assert_eq!(d.primary.text, "required by macro `read`");
                let origin = d.secondary[0].span;
                assert_eq!(&src[origin.start as usize..origin.end as usize], "Read");
            }
        }
    }
}

#[test]
fn direct_trait_quotes_preserve_the_producer_bound() {
    // Adding a local forces ordinary guest execution. A closed quotation
    // has to expose exactly the same subject permission and method errors.
    let source = r#"use std::macros::{Impl, Struct};
pub trait Flag { fn test(&self) -> bool; }
derive Flag using make;
macro fn make<S: ?Discard>(_s: Struct<S>) -> Impl<S: Flag> {
    `impl Flag for S { fn test(&self) -> bool { true } }`
}
#[derive(!Discard, Flag)]
struct Subject {}
fn use_it(x: &Subject) -> bool { x.test() }
"#;
    let computed = source.replace("`impl", "let _flag = true; `impl");
    let mut edits = Vec::new();
    for text in [source, computed.as_str()] {
        let unused = text.split_once("#[derive").unwrap().0;
        edits.extend([
            (text.to_owned(), "", ""),
            (text.replace("!Discard, ", ""), "", ""),
            (
                text.replace("S: ?Discard", "S"),
                "error[P0271]: the declaring macro requires a Discard subject",
                ":7:20",
            ),
            (unused.to_owned(), "", ""),
            (
                unused.replace("{ true }", "{ 1u32 }"),
                "error[P0200]: expected `bool`, found `u32`",
                if text == source { ":5:49" } else { ":5:67" },
            ),
            (text.to_owned(), "", ""),
        ]);
    }
    check_edits(&edits);
}

#[test]
fn subject_bounds_apply_without_calling_a_generated_method() {
    let src = r#"use std::macros::{Struct, Impl};
trait Named { fn name() -> &str; }
impl Named for P { fn name() -> &str { "P" } }
macro fn shout<S: Named>(_s: Struct<S>) -> Impl<S> { `impl S { fn shout() -> &str { S::name() } }` }
#[derive(shout)]
struct P { x: u32 }
fn f() -> &str { P::shout() }
"#;
    super::check_derive_options(src);
    let empty = src
        .replace("fn shout() -> &str { S::name() }", "")
        .replace("fn f() -> &str { P::shout() }", "");
    super::check_derive_options(&empty);
    let missing = empty.replace("impl Named for P { fn name() -> &str { \"P\" } }", "");
    let later = missing.replace("#[derive(shout)]", "#[derive(shout, Named)]")
        + r#"
derive Named using give_name;
macro fn give_name<S>(_s: Struct<S>) -> Impl<S: Named> {
    let _text = true;
    `impl Named for S { fn name() -> &str { "generated" } }`
}
"#;
    let called = later.replace("impl S {  }", "impl S { fn shout() -> &str { S::name() } }")
        + "\nfn f() -> &str { P::shout() }";
    assert!(called.contains("S::name()"));
    let removed = src.replace("impl Named for P { fn name() -> &str { \"P\" } }", "");
    check_edits(&[
        (src.to_owned(), "", ""),
        (
            removed,
            "error[P0271]: subject `P` requires `Named`",
            ":5:10",
        ),
        (called, "", ""),
        (empty.clone(), "", ""),
        (
            missing.clone(),
            "error[P0271]: subject `P` requires `Named`",
            ":5:10",
        ),
        (later, "", ""),
        (
            missing,
            "error[P0271]: subject `P` requires `Named`",
            ":5:10",
        ),
        (empty, "", ""),
    ]);
}

#[test]
fn field_requirements_need_a_written_target() {
    let generic = r#"use std::macros::{Struct, Impl};
trait Same { fn same(&self, other: &Self) -> bool; }

fn keep<X>(x: X) -> X { x }

macro fn same<S>(s: Struct<S>) -> Impl<S: Same> {
    for f in s.fields { let g = keep(f.require()); }
    `impl Same for S { fn same(&self, other: &Self) -> bool { true } }`
}
"#;
    let nested = r#"use std::macros::{Struct, FieldOf, Impl, Items, concat};
trait Same { fn same(&self, other: &Self) -> bool; }

macro fn maybe<S>(s: Struct<S>) -> Impl<S> {
    let mut gs: Items = ``;
    for f in s.fields {
        let g: Option<Some<|T: Same| -> FieldOf<S, T>>> = f.require();
        if g.is_some() { gs += `fn $(concat("same_", f.name))(&self) {}`; }
    }
    `impl S { $gs }`
}
"#;
    let direct = nested
        .replace(
            "Option<Some<|T: Same| -> FieldOf<S, T>>>",
            "Some<|T: Same| -> FieldOf<S, T>>",
        )
        .replace("if g.is_some()", "if true");
    check_edits(&[
        (direct.clone(), "", ""),
        (
            generic.to_owned(),
            "error[P0271]: no type says what is required",
            ":7:38",
        ),
        (
            nested.to_owned(),
            "error[P0271]: a static witness cannot be nested in a type argument",
            ":7:23",
        ),
        (direct, "", ""),
    ]);
}

#[test]
fn type_views_survive_helpers_but_cannot_become_values() {
    let src = r#"use std::macros::{Struct, Impl, Type};
fn forward(t: Type) -> Type { t }
fn last<U,S>(s: Struct<S>) -> Type {
    let mut result: Type = forward(s.ty);
    for f in s.fields { result = forward(f.ty); }
    result
}
macro fn attach<S>(s: Struct<S>) -> Impl<S> {
    let t: Type = last<bool,S>(s);
    `impl S { fn answer() -> u32 { 43u32 } }`
}
#[derive(attach)]
struct Empty {}
#[derive(attach)]
struct Pair { a: u32, b: bool }
fn main() -> u32 { if Empty::answer() == 43u32 { Pair::answer() } else { 0u32 } }
"#;
    super::check_derive_options(src);
    for (check, why) in [
        ("let _same = t == s.ty;", "types cannot be compared"),
        (
            "let _seen = match t { _ => true };",
            "a Type cannot be matched on",
        ),
    ] {
        super::compare_member_edits(
            why,
            &[
                (src.to_owned(), true),
                (src.replace("`impl S", &format!("{check} `impl S")), false),
                (src.to_owned(), true),
            ],
        );
    }
    let bad = src.replace("{ 43u32 }", "{ $t }");
    super::compare_member_edits(
        "a Type cannot be placed where an expression is expected",
        &[
            (src.to_owned(), true),
            (bad.clone(), false),
            (bad.replace("$t", "$(s.ty)"), false),
            (src.to_owned(), true),
        ],
    );
}

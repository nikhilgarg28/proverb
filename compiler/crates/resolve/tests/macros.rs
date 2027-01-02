//! Binding checks for a fixed expression template, before placement.
use proverb_resolve::{PackageSource, codes, resolve};

const EXAMPLE: &str = r#"// file: dep/lib.prvb
pub struct Expr<T> {}
fn clamp(n: u32) -> u32 { n }
pub macro fn checked(e: Expr<u32>) -> Expr<u32> { `clamp($e)` }
// file: app/lib.prvb
use dep::checked;
fn clamp(n: bool) -> bool { n }
fn f(e: u32) -> u32 { checked!(e) }
"#;

#[test]
fn only_the_direct_code_index_can_hide_its_type() {
    let code = "use std::macros::{Expr, Var};
        struct Other<T> {}
        fn f(a: Expr<Any>, b: Var<Any>, c: Other<bool>, d: Expr<Option<u32>>) {}";
    let r = resolve(PackageSource::from_example(code));
    assert_eq!(r.errors(), 0, "{}", r.render());
    for bad in [
        code.replace("Other<bool>", "Other<Any>"),
        code.replace("Option<u32>", "Option<Any>"),
        code.replace("Var<Any>", "Var<Some>"),
    ] {
        let r = resolve(PackageSource::from_example(&bad));
        assert_eq!(r.errors(), 1, "{}", r.render());
        assert!(r.render().contains("error[P0129]"), "{}", r.render());
    }
}

#[test]
fn registration_paths_bind_the_trait_and_its_macro() {
    let text = "pub struct Struct<S> {}
        pub struct Impl<S> {}
        derive Label using make;
        trait Label { fn id(&self) -> u32; }
        macro fn make<S>(s: Struct<S>) -> Impl<S: Label> {
            `impl Label for S { fn id(&self) -> u32 { 4u32 } }` }";
    let r = resolve(PackageSource::from_example(text));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let names = r.dump();
    assert!(names.contains("make = macro "), "{names}");
    assert!(names.contains("Label = trait "), "{names}");
    for bad in [
        text.replace("using make", "using missing"),
        text.replace("derive Label", "derive Unknown"),
        text.replace("derive Label", "derive Struct"),
        text.replace("using make;", "using f; fn f() {}"),
        text.replace("derive Label", "derive Label<u32>"),
    ] {
        let bad = resolve(PackageSource::from_example(&bad));
        assert_ne!(bad.errors(), 0, "{}", bad.dump());
    }
}

#[test]
fn the_template_and_argument_resolve_in_their_own_packages() {
    let resolved = resolve(PackageSource::from_example(EXAMPLE));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let names = resolved.dump();
    assert!(names.contains("clamp = function dep::clamp"), "{names}");
    assert!(!names.contains("clamp = function app::clamp"), "{names}");
    assert_eq!(
        names.matches("checked = macro dep::checked").count(),
        2,
        "{names}"
    );
    assert_eq!(names.matches("e = parameter at").count(), 2, "{names}");
}

#[test]
fn visibility_names_and_namespace_are_checked_before_placement() {
    for (old, new, code) in [
        ("pub macro", "macro", codes::NOT_VISIBLE),
        ("$e", "$missing", codes::UNRESOLVED),
        (
            "fn clamp(n: u32)",
            "fn checked(n: u32) -> u32 { n }\nfn clamp(n: u32)",
            codes::DECLARED_TWICE,
        ),
    ] {
        let text = EXAMPLE.replace(old, new);
        let resolved = resolve(PackageSource::from_example(&text));
        let errors: Vec<_> = resolved
            .files
            .iter()
            .flat_map(|f| &f.diags)
            .map(|d| d.code)
            .collect();
        assert_eq!(errors, [code], "{text}\n{}", resolved.render());
    }
}

#[test]
fn fragment_categories_keep_their_written_name_across_packages() {
    let names = [
        "Fields", "Inits", "Variants", "Arms", "Stmts", "Items", "Elems", "Params", "Args",
        "Generics", "Bounds",
    ];
    let source = format!(
        "// file: dep/lib.prvb\nuse std::macros::{{{}, FieldOf, Param, Generic}};\n\
         // file: app/lib.prvb\nuse std::macros::{{{}, FieldOf, Param, Generic}};",
        names.join(", "),
        names.join(", "),
    );
    let resolved = resolve(PackageSource::from_example(&source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());

    let renamed = names
        .iter()
        .map(|name| format!("{name} as My{name}"))
        .collect::<Vec<_>>()
        .join(", ");
    let source = format!("use std::macros::{{{renamed}}};");
    let resolved = resolve(PackageSource::from_example(&source));
    let rendered = resolved.render();
    assert_eq!(
        rendered.matches("error[P0103]").count(),
        names.len(),
        "{rendered}"
    );
    assert_eq!(
        rendered.matches("is not renamed").count(),
        names.len(),
        "{rendered}"
    );

    let source = "// file: dep/lib.prvb\npub struct Args {}\n\
                  // file: app/lib.prvb\nuse dep::Args as List;";
    let resolved = resolve(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
}

#[test]
fn expression_category_uses_the_canonical_name_and_the_resolved_declaration() {
    for import in [
        "use std::macros::Expr as Code;",
        "use std::macros::Stmts as Code;",
        "use std::macros::Type as Code;",
        "use std::macros::Pat as Code;",
        "use std::macros::Impl as Code;",
        "use std::macros::{Expr as Code};",
        "// file: dep/lib.prvb\npub use std::macros::Expr as Code;",
    ] {
        let resolved = resolve(PackageSource::from_example(import));
        let rendered = resolved.render();
        assert!(rendered.contains("error[P0103]"), "{import}\n{rendered}");
        assert!(rendered.contains("is not renamed"), "{import}\n{rendered}");
    }
    let source = r#"// file: dep/lib.prvb
pub struct Expr<T> {}
// file: app/lib.prvb
use dep::Expr as Code;
use std::macros::Expr;
fn plain(e: Code<u32>) -> Code<u32> { e }
macro fn same(e: Expr<u32>) -> Expr<u32> { `$e` }
"#;
    let resolved = resolve(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
}

#[test]
fn a_quoted_implementation_resolves_helpers_in_the_defining_package() {
    let text = r#"// file: dep/lib.prvb
use std::macros::{Impl, Struct};
fn value() -> u32 { 43u32 }
pub macro fn answer<S>(s: Struct<S>) -> Impl<S> {
    `impl S { pub fn answer(&self) -> u32 { value() } }`
}
// file: app/lib.prvb
use dep::answer;
fn value() -> bool { false }
#[derive(answer)] struct Record {}
"#;
    let resolved = resolve(PackageSource::from_example(text));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let dump = resolved.dump();
    assert!(dump.contains("value = function dep::value"), "{dump}");
    assert!(!dump.contains("value = function app::value"), "{dump}");
    assert!(dump.contains("answer = macro dep::answer"), "{dump}");
}

#[test]
fn type_and_pattern_templates_resolve_calls_in_the_value_namespace() {
    let text = r#"// file: dep/lib.prvb
pub struct Type {}
pub struct Pat {}
pub macro fn word() -> Type { `u32` }
pub macro fn yes() -> Pat { `true` }
// file: app/lib.prvb
use dep::{word, yes};
fn value(x: word!(), y: bool) -> u32 {
    match y { yes!() => x, _ => 0u32 }
}
"#;
    let resolved = resolve(PackageSource::from_example(text));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let names = resolved.dump();
    for name in ["word", "yes"] {
        let uses = format!("{name} = macro dep::{name}");
        assert_eq!(names.matches(&uses).count(), 2, "{names}");
    }
    for name in ["word", "yes"] {
        let bad = text.replace(&format!("{name}!()"), "missing!()");
        let resolved = resolve(PackageSource::from_example(&bad));
        assert_eq!(resolved.errors(), 1, "{}", resolved.render());
        assert!(resolved.render().contains("missing"));
    }
}

#[test]
fn a_variable_binding_reads_the_macro_local_and_binds_no_source_name() {
    let text = r#"use std::macros::{Expr, Var};
fn make(v: Var<u32>) -> Expr<u32> {
    `{ let mut $v = 3u32; $v }`
}"#;
    let resolved = resolve(PackageSource::from_example(text));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let names = resolved.dump();
    assert_eq!(names.matches("v = parameter at").count(), 2, "{names}");
    let bad = resolve(PackageSource::from_example(
        &text.replace("mut $v", "mut $missing"),
    ));
    assert_eq!(bad.errors(), 1, "{}", bad.render());
    assert!(bad.render().contains("missing"));
}

#[test]
fn compiler_and_generated_code_read_different_declarations() {
    use proverb_resolve::{Def, Use};
    let text = r#"// file: dep/lib.prvb
use std::macros::Expr;
use std::macros::ConstArray as Arguments;
fn argument_count(xs: Arguments<u32>) -> usize { xs.len() }
struct ConstArray<T> {}
fn runtime_count(xs: ConstArray<u32>) -> usize { 1usize }
fn runtime_pair(a: u32, b: u32) -> u32 { a.wrapping_add(b) }
pub fn build_twice(e: Expr<u32>) -> Expr<u32> { `runtime_pair($e, $e)` }
// file: app/lib.prvb
use std::macros::Expr;
use dep::build_twice;
fn app_pair(a: u32, b: u32) -> u32 { a.wrapping_add(b) }
macro fn computed_pair(e: Expr<u32>) -> Expr<u32> {
    let t = build_twice(e);
    `app_pair($t, $(build_twice(e)))`
}
macro fn select_template(on: bool) -> Expr<u32> {
    `{ let k = 1u32; $if on { 2u32 | $if on { k | k } else { k } } else { 0u32 } }`
}
"#;
    let resolved = resolve(PackageSource::from_example(text));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let id = |name: &str| {
        resolved
            .world
            .items
            .iter()
            .find(|(_, item)| item.name == name)
            .unwrap()
            .0
    };
    let items = |uses: &[Use]| {
        uses.iter()
            .filter_map(|u| match u.def {
                Def::Item(i) => Some(i),
                _ => None,
            })
            .collect::<Vec<_>>()
    };
    let selection = resolved.expression_body(id("select_template")).unwrap();
    let [root, yes, inner, other, no] = selection.templates.as_slice() else {
        panic!("{:?}", selection.templates)
    };
    assert_eq!(yes.outer, Some(root.node));
    assert_eq!(inner.outer, Some(yes.node));
    assert_eq!(inner.bindings.len(), 1);
    assert_eq!(inner.bindings, other.bindings);
    assert_eq!(yes.bindings, inner.bindings);
    assert!(root.bindings.is_empty() && no.bindings.is_empty());
    assert!(selection.in_template(inner.bindings[0]));
    for use_ in &selection.evaluation {
        assert!(!selection.in_template(use_.at));
    }
    for branch in &selection.templates {
        for use_ in &branch.generated {
            assert!(selection.in_template(use_.at));
        }
    }
    let helper = id("build_twice");
    let code = resolved.expression_body(id("computed_pair")).unwrap();
    assert!(code.entry);
    assert_eq!(items(&code.evaluation), [helper, helper]);
    let [quote] = &code.templates[..] else {
        panic!("expected one quote")
    };
    assert_eq!(quote.splices.len(), 2);
    assert_eq!(items(&quote.generated), [id("app_pair")]);
    let body = resolved.expression_body(helper).unwrap();
    assert!(!body.entry);
    assert_ne!(body.file, code.file);
    assert!(items(&body.evaluation).is_empty());
    assert_eq!(items(&body.templates[0].generated), [id("runtime_pair")]);
    assert_eq!(body.templates[0].splices.len(), 2);
    assert!(resolved.expression_body(id("runtime_pair")).is_none());
    let count = resolved.expression_body(id("argument_count")).unwrap();
    assert!(!count.entry);
    assert!(count.templates.is_empty());
    assert!(resolved.expression_body(id("runtime_count")).is_none());
}

const HEADERS: &str = r#"// file: dep/lib.prvb
use std::macros::{Struct, Name, concat};
pub macro fn view<S>(s: Struct<S>) -> Struct {
    `pub struct $(concat(s.name, "View")) {}`
}
pub macro fn tag(n: Name) -> Struct {
    `struct $(concat("Tag", n)) {}`
}
// file: app/main.prvb
use dep::{view, tag};
fn before() -> (AView, TagTwo) { (AView {}, TagTwo {}) }
tag!("Two");
#[derive(view)] struct A {}
"#;

#[test]
fn module_headers_are_visible_to_earlier_signatures() {
    let sources = PackageSource::from_example(HEADERS);
    let resolved = resolve(sources);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    for wanted in ["AView", "TagTwo"] {
        let ids = &resolved.world.by_name[wanted];
        assert_eq!(ids.len(), 1);
        let item = resolved.world.item(ids[0]);
        let file = resolved.world.file(item.file);
        assert_eq!(resolved.world.module(item.module).shown(), "app");
        let origin = file
            .expansion
            .as_ref()
            .unwrap()
            .origin(item.name_span.start)
            .unwrap();
        assert!(origin.what.contains(wanted));
        assert!(origin.at.start < file.expansion.as_ref().unwrap().written);
    }
}

#[test]
fn module_header_errors_reject_the_entire_batch() {
    for (before, after) in [
        ("tag!(\"Two\");", "tag!(\"Two\"); tag!(\"Two\");"),
        ("tag!(\"Two\");", "tag!(\"-\");"),
        ("tag!(\"Two\");", "tag!(false);"),
        ("tag!(\"Two\");", "view!();"),
        ("s.name", "s.wrong"),
        ("#[derive(view)]", "#[derive(tag)]"),
        ("struct A {}", "struct A {} struct TagTwo {}"),
    ] {
        let text = HEADERS.replace(before, after);
        let resolved = resolve(PackageSource::from_example(&text));
        assert_ne!(resolved.errors(), 0, "{text}");
        assert!(!resolved.world.by_name.contains_key("AView"), "{text}");
    }
}

const GROUP: &str = r#"// file: tools/lib.prvb
use std::macros::{Items, Enum, Decl, Name, concat};
pub macro fn entries<S>(s: Decl<S>) -> Items {
    `struct $(concat(s.name, "Key")) {}
    pub enum $(concat(s.name, "State")) { Good, Bad }`
}
pub macro fn flags(n: Name) -> Enum { `enum $n { Set, Clear }` }
pub macro fn nothing() -> Items { `` }
// file: app/main.prvb
use tools::{entries, flags, nothing};
fn before(key: AKey, copy: BKey) -> (AState, BState, Flag) {
    (AState::Good, BState::Bad, Flag::Set)
}
nothing!();
flags!("Flag");
#[derive(entries)] struct A {}
#[derive(entries)] enum B { First, Last }
"#;

#[test]
fn module_header_groups_follow_subject_and_template_order() {
    let r = resolve(PackageSource::from_example(GROUP));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let names = ["Flag", "AKey", "AState", "BKey", "BState"];
    let offsets = names.map(|n| {
        let item = r.world.item(r.world.by_name[n][0]);
        let file = r.world.file(item.file);
        let start = item.name_span.start;
        let origin = file.expansion.as_ref().unwrap().origin(start).unwrap();
        assert!(origin.what.contains(n));
        (start, origin.at)
    });
    assert!(offsets.windows(2).all(|w| w[0].0 < w[1].0));
    assert_eq!(offsets[1].1, offsets[2].1);
    assert_ne!(offsets[2].1, offsets[3].1);
}

#[test]
fn module_header_groups_fail_atomically() {
    for (before, after) in [
        ("-> Enum", "-> ItemsWrong"),
        ("-> Enum", "-> std::macros::Struct"),
        ("Good, Bad", "Good, Good"),
        ("Flag\");", "BState\");"),
        ("flags!(\"Flag\");", "missing!();"),
        ("State\"", "Key\""),
        ("Decl<S>", "Enum<S>"),
        (
            "#[derive(entries)] enum",
            "pub struct BState {} #[derive(entries)] enum",
        ),
    ] {
        let src = GROUP.replace(before, after);
        let r = resolve(PackageSource::from_example(&src));
        assert_ne!(r.errors(), 0, "{src}");
        assert!(!r.world.by_name.contains_key("AKey"), "{src}");
    }
}

const FUNCTIONS: &str = r#"// file: tools/lib.prvb
use std::macros::{Fn, Items, Name, concat};
pub macro fn one(name: Name) -> Fn { `fn $name() -> u32 { 1u32 }` }
pub macro fn pair(n: Name) -> Items {
    `pub fn $(concat(n, "_id"))(v: u32) -> u32 { v }
    struct $(concat(n, "_key")) {}`
}
// file: app/main.prvb
use tools::{one, pair};
fn before() -> u32 { sample_id(uno()) }
one!("uno");
pair!("sample");
"#;

#[test]
fn module_header_functions_are_owned_by_the_caller() {
    let r = resolve(PackageSource::from_example(FUNCTIONS));
    assert_eq!(r.errors(), 0, "{}", r.render());
    for name in ["uno", "sample_id", "sample_key"] {
        let item = r.world.item(r.world.by_name[name][0]);
        assert_eq!(r.world.module(item.module).shown(), "app");
    }
}

#[test]
fn module_header_functions_cannot_capture_or_replace_a_written_name() {
    for (before, after) in [
        ("uno\"", "before\""),
        ("{ v }", "{ n }"),
        ("{ 1u32 }", "{ before() }"),
        ("-> Fn", "-> std::macros::Enum"),
    ] {
        let src = FUNCTIONS.replace(before, after);
        let r = resolve(PackageSource::from_example(&src));
        assert_ne!(r.errors(), 0, "{src}");
        assert!(!r.world.by_name.contains_key("sample_key"), "{src}");
    }
}

const FIELD_GROUP: &str = r#"// file: dep/lib.prvb
use std::macros::{Name, Items, concat};
pub macro fn declare(n: Name) -> Items {
    `pub struct $n { pub a: u32, pub b: (u32, bool) }
    pub struct $(concat(n,"Pair"))(pub u32, pub u32);
    pub enum $(concat(n,"State")) { Empty, Data(u32, bool) }`
}
// file: app/main.prvb
use dep::declare;
fn before(a: Row, b: RowPair) -> RowState { RowState::Data(a.a, true) }
declare!("Row");
"#;

#[test]
fn module_header_field_lists_have_closed_type_bindings() {
    let r = resolve(PackageSource::from_example(FIELD_GROUP));
    assert_eq!(r.errors(), 0, "{}", r.render());
    for name in ["Row", "RowPair", "RowState"] {
        assert_eq!(r.world.by_name[name].len(), 1);
    }
}

#[test]
fn module_header_field_errors_are_rejected_before_use() {
    let src = FIELD_GROUP.split("// file: app").next().unwrap().to_owned() + "struct Other {}";
    for (from, to) in [
        ("pub b:", "pub a:"),
        ("Data(u32, bool)", "Empty(u32)"),
        ("Data(u32, bool)", "Data(Other, bool)"),
        ("pub a: u32", "pub a: Other"),
        ("pub u32, pub u32", "pub u32, pub Other"),
    ] {
        let bad = src.replace(from, to);
        let r = resolve(PackageSource::from_example(&bad));
        assert!(
            r.render().contains("cannot declare this item"),
            "{bad}\n{}",
            r.render()
        );
    }
}

const PIECES: &str = r#"// file: dep/lib.prvb
use std::macros::{Items, Name, Fn, Field, Fields, Variant, Variants, Struct, Enum, concat};

pub macro fn declare(n: Name) -> Items {
    let zero: Fields = ``;
    let slot: Field = `pub key: u32`;
    let fields: Fields = `$zero $slot pub info: (u32, bool)`;
    let data: Variant = `Data(u32, bool),`;
    let choices: Variants = `Empty, $data`;
    let record: Struct = `pub struct $n { $fields }`;
    let state: Enum = `pub enum $(concat(n, "State")) { $choices }`;
    let id: Fn = `pub fn $(concat(n, "Id"))(n: u32) -> u32 { n }`;
    let pair: Items = `$record $state`;
    `$pair $id`
}
// file: app/main.prvb
use dep::declare;
fn before(a: Row) -> RowState { RowState::Data(RowId(a.key), true) }
declare!("Row");
"#;

#[test]
fn module_header_fragments_flatten_in_source_order() {
    let r = resolve(PackageSource::from_example(PIECES));
    assert_eq!(r.errors(), 0, "{}", r.render());
    for (name, content) in [
        ("Row", "{ pub key: u32, pub info: (u32, bool), }"),
        ("RowState", "{ Empty, Data(u32, bool), }"),
        ("RowId", "-> u32"),
    ] {
        let item = r.world.item(r.world.by_name[name][0]);
        let file = r.world.file(item.file);
        let placed = file.parsed.tree.node(item.node).text(&file.text);
        assert!(placed.contains(content), "{placed}");
    }
}

#[test]
fn module_header_fragments_reject_mixed_kinds_and_duplicates_even_if_unused() {
    let src = PIECES.split("// file: app").next().unwrap();
    for (before, after) in [
        ("slot: Field =", "slot: Variant ="),
        ("$choices", "$fields"),
        ("$fields", "$choices"),
        ("$slot", "$slot $slot"),
        ("$slot", "$slot pub key: bool,"),
        ("$zero", "$choices"),
        ("$pair $id", "$pair $fields"),
        ("$pair $id", "$pair $record"),
        ("data: Variant = `Data", "data: Variant = `Extra, Data"),
        ("$choices", "$data $choices"),
        ("$slot", "$zero $zero pub info: u32,"),
    ] {
        let bad = src.replace(before, after);
        let r = resolve(PackageSource::from_example(&bad));
        assert!(r.errors() > 0, "{bad}\n{}", r.render());
    }
}

const LOOPS: &str = r#"// file: dep/lib.prvb
use std::macros::{Struct, Enum, Fields, concat};

pub macro fn mirror<S>(s: Struct<S>) -> Struct {
    let fields: Fields = `$for f in s.fields {
        pub $(concat("copy_", f.name)): $(f.ty),
        pub $(concat("has_", f.name)): bool,
    }`;
    `pub struct $(concat(s.name, "Copy")) { $fields }`
}

pub macro fn tags<E>(e: Enum<E>) -> Enum {
    `pub enum $(concat(e.name, "Tag")) { $for v in e.variants {
        $(concat(v.name, "Code"))(u32),
    } }`
}
// file: app/main.prvb
use dep::{mirror, tags};
fn before(r: RowCopy) -> PacketTag { PacketTag::DataCode(r.copy_n) }
#[derive(mirror)] struct Row { n: u32, ok: bool }
#[derive(tags)] enum Packet { Empty, Data(u32, bool) }
#[derive(mirror)] struct Empty {}
"#;

#[test]
fn module_header_member_runs_follow_the_source_subject() {
    for (from, to, expected) in [
        (
            "n: u32, ok: bool",
            "n: u32, ok: bool",
            "pub copy_n: u32, pub has_n: bool, pub copy_ok: bool, pub has_ok: bool,",
        ),
        (
            "n: u32, ok: bool",
            "ok: bool, n: u64",
            "pub copy_ok: bool, pub has_ok: bool, pub copy_n: u64, pub has_n: bool,",
        ),
    ] {
        let source = LOOPS.replace(from, to);
        let r = resolve(PackageSource::from_example(&source));
        assert_eq!(r.errors(), 0, "{}", r.render());
        for (name, content) in [
            ("RowCopy", expected),
            ("PacketTag", "EmptyCode(u32), DataCode(u32),"),
            ("EmptyCopy", "{ }"),
        ] {
            let item = r.world.item(r.world.by_name[name][0]);
            let file = r.world.file(item.file);
            let placed = file.parsed.tree.node(item.node).text(&file.text);
            assert!(placed.contains(content), "{placed}");
        }
    }
}

#[test]
fn module_header_member_runs_check_binders_and_reject_partial_batches() {
    for (from, to) in [
        ("f.ty", "s.ty"),
        ("f.name", "f.ty"),
        ("s.fields", "s.variants"),
        ("e.variants", "e.fields"),
        ("v.name", "e.missing"),
        ("Row { n: u32", "Row<T> { n: T"),
        ("Row { n: u32", "Row<u32> { n: u32"),
        ("has_", "copy_"),
        ("copy_", "bad-"),
        ("$fields }", "$fields pub copy_ok: bool }"),
    ] {
        let source = LOOPS.replace(from, to);
        let r = resolve(PackageSource::from_example(&source));
        assert_ne!(r.errors(), 0, "{source}");
        assert!(
            !r.world.by_name.contains_key("PacketTag"),
            "{source}\n{}",
            r.render()
        );
    }
}

#[test]
fn module_header_primitive_has_definition_site_identity() {
    use proverb_resolve::Def;
    use proverb_syntax::Kind as K;
    let source = r#"// file: dep/lib.prvb
use std::macros::{Items, Name, concat};
pub macro fn record(n: Name) -> Items {
    `pub struct $n { pub x: u32 }
     pub fn $(concat(n, "Id"))(value: u32) -> u32 { value }`
}
// file: app/main.prvb
use dep::record;
struct u32 {}
struct Written { x: u32 }
record!("Made");
"#;
    let r = resolve(PackageSource::from_example(source));
    assert_eq!(r.errors(), 0, "{}", r.render());
    for (name, count) in [("Written", 1), ("Made", 1), ("MadeId", 2)] {
        let item = r.world.item(r.world.by_name[name][0]);
        let file = r.world.file(item.file);
        let mut found = 0;
        for node in file
            .parsed
            .tree
            .node(item.node)
            .subtree()
            .filter(|n| n.kind() == K::PathType)
        {
            let ty = node.child(K::PathSeg).unwrap().child(K::Ident).unwrap();
            let def = r.files[item.file.0 as usize].uses.def(ty.index());
            if name == "Written" {
                assert!(matches!(def, Some(Def::Item(_))), "{name}: {def:?}");
            } else {
                assert!(
                    matches!(def,Some(Def::Builtin(i)) if proverb_resolve::names::BUILTIN[i as usize].0=="u32"),
                    "{name}: {def:?}"
                );
            }
            found += 1;
        }
        assert_eq!(found, count);
    }
}

#[test]
fn module_header_opaque_type_and_written_primitive_keep_separate_scopes() {
    use proverb_resolve::Def;
    use proverb_syntax::Kind as K;
    let src = r#"// file: dep/lib.prvb
use std::macros::{Struct, concat};
pub macro fn pair<S>(s: Struct<S>) -> Struct {
    `struct $(concat(s.name, "Pair")) {
        $for f in s.fields { $(f.name): $(f.ty), }
        count: u32,
    }`
}
// file: app/main.prvb
use dep::pair;
struct u32 {}
#[derive(pair)] struct P { first: u32, nested: (u32, bool) }
"#;
    let r = resolve(PackageSource::from_example(src));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let item = r.world.item(r.world.by_name["PPair"][0]);
    let file = r.world.file(item.file);
    let defs = file
        .parsed
        .tree
        .node(item.node)
        .subtree()
        .filter(|n| n.kind() == K::PathType && n.text(&file.text) == "u32")
        .map(|n| {
            r.files[item.file.0 as usize].uses.def(
                n.child(K::PathSeg)
                    .unwrap()
                    .child(K::Ident)
                    .unwrap()
                    .index(),
            )
        })
        .collect::<Vec<_>>();
    assert!(
        matches!(&defs[..],[Some(Def::Item(a)),Some(Def::Item(b)),Some(Def::Builtin(_))] if a==b),
        "{defs:?}"
    );
}

#[test]
fn module_header_pending_field_types_resolve_in_both_orders() {
    let src = r#"use std::macros::{Struct, concat};

pub macro fn mirror<S>(s: Struct<S>) -> Struct {
    `struct $(concat(s.name, "Builder")) {
        $for f in s.fields {
            $(f.name): $(f.ty),
        }
    }`
}
#[derive(mirror)] struct Left { right: Ptr<RightBuilder> }
#[derive(mirror)] struct Right { left: Ptr<LeftBuilder> }"#;
    let reversed=src.replace("#[derive(mirror)] struct Left { right: Ptr<RightBuilder> }\n#[derive(mirror)] struct Right { left: Ptr<LeftBuilder> }","#[derive(mirror)] struct Right { left: Ptr<LeftBuilder> }\n#[derive(mirror)] struct Left { right: Ptr<RightBuilder> }");
    assert_ne!(src, reversed);
    for s in [src, &reversed] {
        let r = resolve(PackageSource::from_example(s));
        assert_eq!(r.errors(), 0, "{}", r.render());
        for name in ["LeftBuilder", "RightBuilder"] {
            assert_eq!(r.world.by_name[name].len(), 1);
        }
        let missing = s.replace("Ptr<RightBuilder>", "Ptr<MissingBuilder>");
        let r = resolve(PackageSource::from_example(&missing));
        assert_ne!(r.errors(), 0);
        assert!(r.render().contains("MissingBuilder"), "{}", r.render());
    }
}

#[test]
fn module_header_nested_constructors_and_arguments_bind_separately() {
    use proverb_resolve::Def;
    use proverb_syntax::Kind as K;
    let src = r#"// file: dep/lib.prvb
use std::macros::{Struct, concat};
pub enum Slot<T: ?Discard> { Occupied(T), Empty }
pub macro fn builder<S>(s: Struct<S>) -> Struct {
    `struct $(concat(s.name, "Builder")) {
        $for f in s.fields { $(f.name): Slot<Option<$(f.ty)>>, }
    }`
}
// file: app/main.prvb
use dep::builder;
struct Slot {}
struct Option {}
#[derive(builder)] struct P { first: Slot, second: Option }
"#;
    let r = resolve(PackageSource::from_example(src));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let item = r.world.item(r.world.by_name["PBuilder"][0]);
    let file = r.world.file(item.file);
    let defs = file
        .parsed
        .tree
        .node(item.node)
        .subtree()
        .filter(|n| n.kind() == K::PathType)
        .map(|n| {
            let token = n.child(K::PathSeg).unwrap().child(K::Ident).unwrap();
            let Some(Def::Item(id)) = r.files[item.file.0 as usize].uses.def(token.index()) else {
                panic!("{:?}", n.text(&file.text))
            };
            id
        })
        .collect::<Vec<_>>();
    let [slot, opt, first, slot2, opt2, second] = defs[..] else {
        panic!("{defs:?}")
    };
    assert_eq!((slot, opt), (slot2, opt2));
    assert_ne!(slot, first);
    assert_ne!(opt, second);
    assert_eq!(r.world.item(first).file, item.file);
    assert_eq!(r.world.item(second).file, item.file);
    assert_ne!(r.world.item(slot).file, item.file);
    assert!(r.world.is_lang(opt, "option"));
}

#[test]
fn module_header_append_loops_keep_iteration_order() {
    use proverb_syntax::Kind as K;
    let src = include_str!("../../testkit/tests/source-runs/macro-append.prvb");
    let empty = src.replace("Fields::new()", "``");
    let reset = empty.replace("for f in", "fields = ``; for f in");
    for text in [&empty, &reset, src] {
        let r = resolve(PackageSource::from_example(text));
        assert_eq!(r.errors(), 0, "{text}\n{}", r.render());
        for (name, expected) in [
            (
                "RowBuilder",
                &["revision", "id", "has_id", "active", "has_active"][..],
            ),
            ("EmptyBuilder", &["revision"][..]),
        ] {
            let item = r.world.item(r.world.by_name[name][0]);
            let file = r.world.file(item.file);
            let fields = file
                .parsed
                .tree
                .node(item.node)
                .subtree()
                .filter(|n| n.kind() == K::Field)
                .map(|n| n.child(K::Ident).unwrap().text(&file.text))
                .collect::<Vec<_>>();
            assert_eq!(fields, expected);
        }
    }
}

#[test]
fn module_header_append_loops_reject_invalid_updates_when_unused() {
    let src = include_str!("../../testkit/tests/source-runs/macro-append.prvb")
        .split("#[derive(builder)]")
        .next()
        .unwrap()
        .replace("Fields::new()", "``");
    for (old, new) in [
        ("let mut fields", "let fields"),
        ("fields += slot", "fields -= slot"),
        ("fields += slot", "fields += fields"),
        ("fields += slot", "fields += slot; fields += slot"),
        ("head + fields", "head + head"),
        ("items += b", "items += fields"),
        ("items += b", "items = b"),
        (
            "let mut items: Items = ``",
            "let mut items: Items = Items::new(b)",
        ),
        ("let head: Fields", "let head: Field"),
        (
            "let mut items: Items = ``",
            "let mut items: Items = Fields::new()",
        ),
    ] {
        assert!(src.contains(old));
        let bad = src.replace(old, new);
        let r = resolve(PackageSource::from_example(&bad));
        assert!(r.errors() > 0, "accepted {bad}");
        assert!(
            r.render().contains("cannot declare this item"),
            "{}",
            r.render()
        );
    }
}

#[test]
fn module_header_impl_uses_the_returned_declaration() {
    use proverb_resolve::Def;
    use proverb_syntax::Kind as K;
    let src = include_str!("../../testkit/tests/source-runs/macro-companion.prvb");
    let reverse = src
        .replace("`impl $(b.ty)", "`$b impl $(b.ty)")
        .replace("} $b`", "}`");
    assert_ne!(src, reverse);
    for s in [src, &reverse] {
        let r = resolve(PackageSource::from_example(s));
        assert_eq!(r.errors(), 0, "{}", r.render());
        for (name, methods) in [
            ("PairBuilder", &["check_x", "check_y", "value"][..]),
            ("EmptyBuilder", &["value"][..]),
        ] {
            let &[id] = r.world.by_name[name].as_slice() else {
                panic!("missing {name}")
            };
            let file = r.world.item(id).file;
            let f = r.world.file(file);
            let mut blocks = f.parsed.tree.root().children().filter(|n| {
                n.kind() == K::ImplItem
                    && n.child(K::PathType).is_some_and(|ty| {
                        let token = ty.child(K::PathSeg).unwrap().child(K::Ident).unwrap();
                        r.files[file.0 as usize].uses.def(token.index()) == Some(Def::Item(id))
                    })
            });
            let imp = blocks.next().expect("implementation of the generated type");
            assert!(blocks.next().is_none());
            let names = imp
                .child(K::ItemList)
                .unwrap()
                .children()
                .filter(|n| n.kind() == K::FnItem)
                .map(|n| n.child(K::Ident).unwrap().text(&f.text))
                .collect::<Vec<_>>();
            assert_eq!(names, methods);
        }
    }
}

#[test]
fn module_header_impl_cannot_claim_a_name_or_an_unreturned_type() {
    let s = include_str!("../../testkit/tests/source-runs/macro-companion.prvb")
        .split("fn run")
        .next()
        .unwrap();
    for (old, new) in [
        ("$(b.ty)", "$(b.name)"),
        ("$(b.ty)", "$(s.ty)"),
        ("} $b`", "}`"),
        ("$methods", "$b"),
        ("$methods", "$methods $methods"),
        ("} $b`", "} pub struct $(concat(s.name, \"Builder\")) {}`"),
    ] {
        assert!(s.contains(old));
        let text = s.replace(old, new);
        let r = resolve(PackageSource::from_example(&text));
        assert!(
            r.errors() > 0 && r.render().contains("cannot declare this item"),
            "{text}\n{}",
            r.render()
        );
    }
}

#[test]
fn module_header_typed_methods_place_every_projection() {
    use proverb_syntax::Kind as K;
    let src = include_str!("../../testkit/tests/source-runs/macro-pair-methods.prvb");
    let r = resolve(PackageSource::from_example(src));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let f = r.world.file(r.world.item(r.world.by_name["AOps"][0]).file);
    let imp = f
        .parsed
        .tree
        .root()
        .children()
        .find(|n| {
            n.kind() == K::ImplItem
                && n.child(K::PathType)
                    .is_some_and(|path| path.text(&f.text) == "AOps")
        })
        .unwrap();
    assert!(
        !imp.subtree()
            .any(|n| matches!(n.kind(), K::MacroType | K::Splice))
    );
    for (n, ty) in [("n", "u32"), ("ok", "bool"), ("nested", "(u32, bool)")] {
        let wanted = format!("swap_{n}(a: {ty}, b: {ty}) -> ({ty}, {ty})");
        assert!(imp.text(&f.text).contains(&wanted), "{}", imp.text(&f.text));
    }
}

#[test]
fn module_header_receiver_belongs_to_a_method() {
    let src = include_str!("../../testkit/tests/source-runs/macro-method-inputs.prvb");
    let r = resolve(PackageSource::from_example(src));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let f = r
        .world
        .file(r.world.item(r.world.by_name["ACarrier"][0]).file);
    assert!(
        f.text
            .contains("with_nested(self, v: Option<(u32, bool)>) -> (Self, Option<(u32, bool)>)"),
        "{}",
        &*f.text
    );
    let free = "use std::macros::Items; macro fn loose() -> Items { `pub fn loose(self) -> Self { self }` }";
    let r = resolve(PackageSource::from_example(free));
    assert!(r.errors() > 0);
}

#[test]
fn module_header_slot_tracks_the_exact_declaration() {
    let src = include_str!("../../testkit/tests/source-runs/macro-builder.prvb");
    let r = resolve(PackageSource::from_example(src));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let f = r
        .world
        .file(r.world.item(r.world.by_name["RowBuilder"][0]).file);
    for field in ["slot_id", "slot_active"] {
        assert!(
            f.text
                .contains(&format!("exchange(&mut next.{field}, Some(v))")),
            "{}",
            &*f.text
        );
    }
    // Even an unused macro cannot associate a selector with another
    // field which would receive exactly the same name.
    let def = src.split("#[derive(builder)]").next().unwrap();
    let other = def.replace(
        "fields += slot;",
        r#"fields += `pub $(concat("slot_", f.name)): Option<$(f.ty)>,`;"#,
    );
    for bad in [
        other.clone(),
        format!("{other}#[derive(builder)] struct Empty {{}}"),
    ] {
        let rejected = resolve(PackageSource::from_example(&bad));
        assert!(rejected.errors() > 0, "accepted the wrong field");
    }
}

#[test]
fn module_header_local_proofs_bind_only_the_output_parameters() {
    let src = include_str!("../../testkit/tests/source-runs/macro-function-fact.prvb");
    let r = resolve(PackageSource::from_example(src));
    assert_eq!(r.errors(), 0, "{}", r.render());
    for bad in [
        src.replace("prove!(x === 43u32)", "prove!(name === name)"),
        src.replace("prove!(x === 43u32)", "prove!(x === 43u32) by compute"),
        src.replace("needs(@(x === 43u32))", "needs(@(name === name))"),
    ] {
        assert_ne!(src, bad);
        let r = resolve(PackageSource::from_example(&bad));
        assert!(r.errors() > 0, "{bad}\n{}", r.dump());
    }
}

#[test]
fn module_header_function_inputs_are_positional_and_do_not_replace_the_original() {
    let src = include_str!("../../testkit/tests/source-runs/macro-function-input.prvb");
    let r = resolve(PackageSource::from_example(src));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let names = r.dump();
    for name in ["original", "fresh", "alternate", "value", "seed"] {
        assert!(names.contains(&format!("{name} = function")), "{names}");
    }

    let local = src.replace("note($(f.name));", "let x = 7u32;");
    let r = resolve(PackageSource::from_example(&local));
    assert_eq!(r.errors(), 0, "{}", r.render());
    for invalid in [
        src.replace("original);", "original(1u32, true));"),
        src.replace("fresh\"", "original\""),
        src.replace("again!(original,", "again!(fresh,"),
        src.replace("f.signature", "f.body"),
        src.replace("note($(f.name));", "note($(f.body));"),
        src.replace("f.arguments", "name.arguments"),
        src.replace("$(f.signature)", "(x: u32, take: bool) -> u32"),
        src.replace("f: Fn", "f: &mut Fn"),
        src.replace("fn seed()", "logic fn seed()"),
    ] {
        assert_ne!(src, invalid);
        let r = resolve(PackageSource::from_example(&invalid));
        assert!(r.errors() > 0, "{invalid}\n{}", r.dump());
    }
}

#[test]
fn module_header_function_diagnostics_mark_the_bad_operation_or_input() {
    let src = r#"use std::macros::{Name, Fn};
macro fn forward(name: Name, f: Fn) -> Fn {
    `fn $name $(f.signature) { $f($(f.arguments)) }`
}
fn one() -> u32 { 1u32 }
forward!("other", one);
"#;
    let cases = [
        (
            src.replace("$f($(f.arguments))", "$(f.body)"),
            "f.body",
            "no body on a function declaration",
        ),
        (
            src.replace("f: Fn", "f: &mut Fn"),
            "f: &mut Fn",
            "function declarations are read-only",
        ),
        (
            src.replace("$(f.signature)", "(x: u32) -> u32"),
            "f.arguments",
            "outside the matching signature",
        ),
        (
            src.replace(", one);", ", one());"),
            "one()",
            "expected a function path",
        ),
        (
            src.replace("fn one()", "logic fn one()"),
            "one",
            "expected a runtime function",
        ),
        (
            src.replace("name: Name, f: Fn", "f: Fn, name: Name")
                .replace(r#""other", one"#, r#"one(), "other""#),
            "one()",
            "expected a function path",
        ),
    ];
    for (text, operation, reason) in cases {
        let r = resolve(PackageSource::from_example(&text));
        let errors = r
            .files
            .iter()
            .flat_map(|file| &file.diags)
            .filter(|d| !d.is_warning())
            .collect::<Vec<_>>();
        let [d] = errors.as_slice() else {
            panic!("{}", r.render())
        };
        assert_eq!(d.code, codes::UNRESOLVED);
        assert!(d.primary.text.contains(reason), "{}", r.render());
        let at = text.rfind(operation).unwrap();
        assert_eq!(d.primary.span.start as usize, at, "{}", r.render());
        assert_eq!(
            d.primary.span.end as usize,
            at + operation.len(),
            "{}",
            r.render()
        );
    }
}

#[test]
fn module_header_function_access_checks_the_actual_input_binding() {
    for (body, marked, reason) in [
        (
            r#"f.name = "other"; f"#,
            "f.name",
            "function declarations are read-only",
        ),
        (
            "let text = f.body.source; f",
            "f.body",
            "no body on a function declaration",
        ),
        ("f", "f", "expected a newly generated declaration"),
    ] {
        let text = format!("use std::macros::Fn;\nmacro fn duplicate(f: Fn) -> Fn {{ {body} }}");
        let r = resolve(PackageSource::from_example(&text));
        let errors = r
            .files
            .iter()
            .flat_map(|f| &f.diags)
            .filter(|d| !d.is_warning())
            .collect::<Vec<_>>();
        let [d] = errors.as_slice() else {
            panic!("{}", r.render())
        };
        let start = text.rfind(marked).unwrap();
        assert_eq!(d.code, codes::UNRESOLVED);
        assert_eq!(d.primary.span.start as usize, start, "{}", r.render());
        assert_eq!(
            d.primary.span.end as usize,
            start + marked.len(),
            "{}",
            r.render()
        );
        assert!(r.render().contains(reason), "{}", r.render());
    }
    let text = "use std::macros::Fn;\nmacro fn duplicate(f: Fn) -> Fn { let f = 1u32; f.name = 2u32; f.body.source }";
    let r = resolve(PackageSource::from_example(text));
    let rendered = r.render();
    assert!(r.errors() > 0);
    assert!(
        !rendered.contains("read-only") && !rendered.contains("no body on"),
        "{rendered}"
    );
}

#[test]
fn module_header_function_outputs_explain_collisions_and_rejected_chaining() {
    let text = r#"use std::macros::{Name, Fn};
macro fn forward(name: Name, f: Fn) -> Fn {
    `fn $name $(f.signature) { $f($(f.arguments)) }`
}
fn one() -> u32 { 1u32 }
forward!("other", one);
"#;
    for (call, reason) in [
        (
            r#"forward!("third", other);"#,
            "generated in the same package",
        ),
        (r#"forward!("one", one);"#, "already declared"),
        (r#"forward!("other", one);"#, "already declared"),
    ] {
        let source = format!("{text}{call}\n");
        let r = resolve(PackageSource::from_example(&source));
        let rendered = r.render();
        assert_eq!(r.errors(), 1, "{rendered}");
        assert!(rendered.contains(reason), "{rendered}");
        assert!(!r.dump().contains("other = function"), "{}", r.dump());
    }
    let missing = format!("{text}forward!(\"third\", absent);");
    let r = resolve(PackageSource::from_example(&missing));
    assert!(r.errors() > 0);
    assert!(
        !r.render().contains("generated in the same package"),
        "{}",
        r.render()
    );
}

const FALLIBLE: &str = include_str!("../../testkit/tests/source-runs/macro-function-result.prvb");

#[test]
fn fallible_function_publishes_only_a_successful_batch() {
    let src = FALLIBLE.split("fn main").next().unwrap();
    let success = resolve(PackageSource::from_example(FALLIBLE));
    assert_eq!(success.errors(), 0, "{}", success.render());
    assert_eq!(success.world.by_name["two"].len(), 1);
    let rejected = src.replace("one, false", "one, true");
    let written = "fn two() -> u32 { one() }";
    for suffix in ["", written] {
        let program = format!("{rejected}{suffix}");
        let r = resolve(PackageSource::from_example(&program));
        assert_eq!(r.errors(), 1, "{}", r.render());
        let d = r
            .files
            .iter()
            .flat_map(|f| &f.diags)
            .find(|d| !d.is_warning())
            .unwrap();
        assert!(d.message.contains("generation refused"), "{}", r.render());
        let range = |span: proverb_syntax::Span| &program[span.start as usize..span.end as usize];
        assert_eq!(range(d.primary.span), "one");
        assert!(
            d.secondary
                .iter()
                .any(|s| range(s.span) == r#"maybe!("two", one, true);"#)
        );
        assert_eq!(
            r.world.by_name.get("two").map_or(0, Vec::len),
            usize::from(!suffix.is_empty())
        );
    }
    let collision = resolve(PackageSource::from_example(&format!("{src}{written}")));
    assert!(
        collision.render().contains("already declared"),
        "{}",
        collision.render()
    );
}

#[test]
fn fallible_function_checks_unselected_errors_and_success_bindings() {
    let unused = FALLIBLE.split("fn one").next().unwrap();
    for (before, after) in [
        ("Ok(sibling)", "Ok(f)"),
        ("Ok(sibling)", "Ok(`fn other() {}`)"),
        ("Ok(sibling)", "sibling"),
        ("Error::at(f,", "Error::at(sibling,"),
        ("Error::at(f,", "Error::at(f.body,"),
        ("Error::at(f,", "Error::other(f,"),
        ("if fail", "if name"),
        ("if fail", "if 42u32"),
        ("generation refused\"", "generation refused\", name"),
        ("Ok(sibling)", "Err(sibling)"),
        ("let sibling: Fn", "let sibling: Name"),
    ] {
        let bad = unused.replace(before, after);
        assert_ne!(bad, unused);
        let r = resolve(PackageSource::from_example(&bad));
        assert_ne!(r.errors(), 0, "{bad}");
    }
}

#[test]
fn fallible_function_uses_resolved_constructors_and_error_type() {
    let src = FALLIBLE.split("fn one").next().unwrap();
    let alias = src
        .replace("Error}", "Error as Blame}")
        .replace(", Error>", ", Blame>")
        .replace("Error::at", "Blame::at");
    let good = resolve(PackageSource::from_example(&alias));
    assert_eq!(good.errors(), 0, "{}", good.render());
    for bad in [
        src.replace("Result<Fn, Error>", "Result<Fn>"),
        src.replace("Result<Fn, Error>", "Result<Fn, bool>"),
        src.replace("Result<Fn, Error>", "Result<Fn, Error, bool>"),
        format!("enum Error {{ Local }}\n{}", src.replace(", Error};", "};")),
        format!("fn Ok(x: bool) -> bool {{ x }}\n{src}"),
        format!("fn Err(x: bool) -> bool {{ x }}\n{src}"),
    ] {
        let r = resolve(PackageSource::from_example(&bad));
        assert_ne!(r.errors(), 0, "{bad}");
    }
}

#[test]
fn fallible_function_blames_the_selected_argument_and_stops_at_the_first_refusal() {
    let src = FALLIBLE
        .split("fn main")
        .next()
        .unwrap()
        .replace("Name, Error", "Name, Error, concat")
        .replace(
            "name: Name, f: Fn, fail: bool",
            "fail: bool, name: Name, f: Fn",
        )
        .replace(r#""two", one, false"#, r#"false, "two", one"#)
        .replace("if fail", "if !fail")
        .replace(
            r#"Error::at(f, "generation refused")"#,
            r#"Error::at(name, concat("cannot generate ", name))"#,
        )
        .replace(
            "    Ok(sibling)",
            "    if !fail { return Err(Error::at(fail, f.name)); }\n    Ok(sibling)",
        );
    let r = resolve(PackageSource::from_example(&src));
    assert_eq!(r.errors(), 1, "{}", r.render());
    let d = r
        .files
        .iter()
        .flat_map(|f| &f.diags)
        .find(|d| !d.is_warning())
        .unwrap();
    assert_eq!(d.message, "cannot generate two", "{}", r.render());
    let span = d.primary.span;
    assert_eq!(&src[span.start as usize..span.end as usize], r#""two""#);
    let good = src.replace("false,", "true,");
    let r = resolve(PackageSource::from_example(&good));
    assert_eq!(r.errors(), 0, "{}", r.render());
    assert_eq!(r.world.by_name["two"].len(), 1);
}

#[test]
fn module_header_parameter_queries_keep_modes_separate_from_types() {
    use proverb_syntax::Kind as K;
    let src = include_str!("../../testkit/tests/source-runs/macro-function-count.prvb");
    for (query, counts) in [
        (
            "f.params.filter(|p| p.mode == Mode::Ref).len()",
            ["2usize", "0usize"],
        ),
        (
            "f.params.filter(|p| p.mode == Mode::RefMut).len()",
            ["1usize", "1usize"],
        ),
        (
            "f.params.filter(|x| x.mode != Mode::Value).len()",
            ["3usize", "1usize"],
        ),
        (
            "f.params.rev().filter(|p| Mode::Ref != p.mode).filter(|x| x.mode != Mode::RefMut).len()",
            ["1usize", "1usize"],
        ),
        ("f.params.len()", ["4usize", "2usize"]),
    ] {
        let text = src.replace("f.params.filter(|p| p.mode == Mode::Ref).len()", query);
        let r = resolve(PackageSource::from_example(&text));
        assert_eq!(r.errors(), 0, "{text}\n{}", r.render());
        // std::loans also declares a function named `none`.
        let module = r.world.item(r.world.by_name["count_borrowed"][0]).module;
        for (name, expected) in ["shared", "none"].into_iter().zip(counts) {
            let item = r.world.by_name[name]
                .iter()
                .map(|&id| r.world.item(id))
                .find(|i| i.module == module)
                .unwrap();
            let file = r.world.file(item.file);
            let lits = file
                .parsed
                .tree
                .node(item.node)
                .subtree()
                .filter(|t| t.kind() == K::Lit)
                .map(|t| t.text(&file.text))
                .collect::<Vec<_>>();
            assert_eq!(lits, [expected], "{text}\n{name}");
        }
    }
}

#[test]
fn module_header_parameter_queries_check_the_predicate_without_callers() {
    let src = include_str!("../../testkit/tests/source-runs/macro-function-count.prvb")
        .split("fn both(")
        .next()
        .unwrap();
    for text in [
        src.replace("p.mode", "f.mode"),
        src.replace("p.mode", "p.ty"),
        src.replace("Mode::Ref", "true"),
        src.replace("f.params", "name.params"),
        src.replace("filter(", "map("),
        src.replace("len()", "len(1u32)"),
        src.replace("|p|", "|p, q|"),
        src.replace("{Fn, Name, Mode};", "{Fn, Name};\nenum Mode { Ref }"),
    ] {
        assert_ne!(text, src);
        let r = resolve(PackageSource::from_example(&text));
        assert!(r.errors() > 0, "{text}\n{}", r.dump());
    }
}

#[test]
fn module_header_function_input_work_tracks_distinct_declarations() {
    let mut measured = Vec::new();
    for callers in [8, 128] {
        let mut example = r#"use std::macros::{Name, Fn};
macro fn forward(name: Name, f: Fn) -> Fn {
    `fn $name $(f.signature) { $f($(f.arguments)) }`
}
fn first(x: u32) -> u32 { x }
fn second(x: bool) -> bool { x }
"#
        .to_owned();
        for i in 0..callers {
            let source = if i % 2 == 0 { "first" } else { "second" };
            example.push_str(&format!("forward!(\"generated{i}\", {source});\n"));
        }
        example.push_str(
            "fn use_both() -> u32 { if generated1(true) { generated0(43u32) } else { 0u32 } }",
        );
        let r = resolve(PackageSource::from_example(&example));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let work = r.world.function_inputs;
        assert_eq!(work.requests, callers);
        eprintln!("{callers} generators: {work:?}");
        measured.push((callers, work));
    }
    for (calls, work) in measured {
        assert_eq!(work.signatures, 2);
        assert!(work.files_scanned <= 1);
        assert!(work.items_visited <= calls + 5);
    }
}

#[test]
fn module_header_contracts_rebind_parameter_and_named_result_in_the_new_function() {
    let source = include_str!("../../testkit/tests/source-runs/macro-function-contract.prvb");
    for example in [
        source.to_owned(),
        source.replace("(r:", "(v:").replace("r === x", "v === x"),
    ] {
        let r = resolve(PackageSource::from_example(&example));
        assert_eq!(r.errors(), 0, "{}", r.render());
    }
    // A name outside the transported binders must never resolve by
    // accident to a declaration in the caller.
    let external = source.replace("r === x", "r === limit") + "const limit: u32 = 43u32;\n";
    let r = resolve(PackageSource::from_example(&external));
    assert!(r.errors() > 0, "unbound names need their original scope");
}

#[test]
fn module_header_forwarded_type_arguments_use_the_new_signature() {
    let source = include_str!("../../testkit/tests/source-runs/macro-function-generic.prvb");
    let r = resolve(PackageSource::from_example(source));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let names = r.dump();
    assert!(names.contains("tagged = function"), "{names}");
    let bounded = source.replace("identity<T>", "identity<T: Copy>");
    let r = resolve(PackageSource::from_example(&bounded));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let names = r.dump();
    assert_eq!(names.matches("Copy = ").count(), 2, "{names}");
    let invalid = source.replace("identity<T>", "identity<T: Missing>");
    let r = resolve(PackageSource::from_example(&invalid));
    assert!(r.errors() > 0, "a bound must never silently disappear");
}

#[test]
fn module_header_forwarded_bounds_keep_the_providers_trait() {
    let source = r#"// file: dep/lib.prvb
pub trait Read { fn read(&self) -> u32; }
pub fn score<T: Read>(x: &T) -> u32 { x.read() }
// file: app/lib.prvb
use std::macros::{Name, Fn};
use dep::score as input;
trait Read { fn unrelated(&self) -> bool; }
macro fn forward(name: Name, f: Fn) -> Fn {
    `fn $name $(f.signature) { $f($(f.arguments)) }`
}
forward!("fresh", input);
"#;
    let r = resolve(PackageSource::from_example(source));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let names = r.dump();
    assert_eq!(
        names.matches("Read = trait dep::Read").count(),
        2,
        "{names}"
    );
    let hidden = source.replace("pub trait Read", "trait Read");
    let r = resolve(PackageSource::from_example(&hidden));
    assert!(r.errors() > 0, "a private bound escaped its package");
}

#[test]
fn module_header_forwarded_call_uses_the_original_function_through_an_import() {
    let src = r#"// file: dep/lib.prvb
pub fn same(same: u32) -> u32 { same }
// file: app/lib.prvb
use std::macros::{Name, Fn};
use dep::same as input;
macro fn forward(name: Name, f: Fn) -> Fn {
    `fn $name $(f.signature) { $f($(f.arguments)) }`
}
fn same(x: bool) -> bool { x }
forward!("fresh", input);
fn test() -> u32 { fresh(43u32) }
"#;
    let r = resolve(PackageSource::from_example(src));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let names = r.dump();
    assert!(names.contains("same = function dep::same"), "{names}");
    let private = src.replace("pub fn same", "fn same");
    let r = resolve(PackageSource::from_example(&private));
    assert!(r.errors() > 0);
}

#[test]
fn module_header_private_helper_is_not_imported_at_the_use() {
    let src = r#"// file: dep/lib.prvb
use std::macros::{Name, Fn};
fn seed() -> u32 { 43u32 }
pub macro fn generate(n: Name) -> Fn { `pub fn $n() -> u32 { seed() }` }
// file: app/lib.prvb
use dep::generate;
fn seed() -> bool { false }
generate!("answer");
fn run() -> u32 { answer() }
"#;
    let r = resolve(PackageSource::from_example(src));
    assert_eq!(r.errors(), 0, "{}", r.render());
    let names = r.dump();
    assert!(
        names.matches("seed = function dep::seed").count() >= 2,
        "{names}"
    );
    let direct = src.replace("{ answer() }", "{ dep::seed() }");
    let r = resolve(PackageSource::from_example(&direct));
    assert!(r.errors() > 0, "a private helper leaked into the caller");
}

#[test]
fn module_header_parameter_iteration_preserves_the_written_order() {
    use proverb_syntax::Kind as K;
    let src = include_str!("../../testkit/tests/source-runs/macro-function-ordered.prvb");
    for (program, expected) in [
        (src.to_owned(), vec!["mut", "ref", "value"]),
        (
            src.replace("Mode::Value", "_"),
            vec!["value", "value", "value"],
        ),
        (
            src.replace("Mode::Ref => { note(\"ref\"); },", ""),
            vec!["mut", "value"],
        ),
        (
            src.replace("note(\"ref\");", "note(\"ref\"); note(\"again\");"),
            vec!["mut", "ref", "again", "value"],
        ),
    ] {
        let r = resolve(PackageSource::from_example(&program));
        assert_eq!(r.errors(), 0, "{program}\n{}", r.render());
        let names = |name: &str| {
            let module = r.world.item(r.world.by_name["by_mode"][0]).module;
            let item = r.world.by_name[name]
                .iter()
                .map(|&id| r.world.item(id))
                .find(|item| item.module == module)
                .unwrap();
            let file = r.world.file(item.file);
            file.parsed
                .tree
                .node(item.node)
                .subtree()
                .filter(|n| n.kind() == K::Lit)
                .map(|t| t.text(&file.text).trim_matches('"').to_owned())
                .collect::<Vec<_>>()
        };
        assert_eq!(names("observed_write"), expected);
        assert!(names("observed_seed").is_empty());
        if program == src {
            assert_eq!(names("observed_read"), ["value", "ref", "mut"]);
        }
    }
}

#[test]
fn module_header_parameter_iteration_checks_the_header_without_uses() {
    let src = include_str!("../../testkit/tests/source-runs/macro-function-ordered.prvb")
        .split("fn write(")
        .next()
        .unwrap();
    for bad in [
        src.replace("p.mode", "f.mode"),
        src.replace("p.mode", "p.name"),
        src.replace("f.params", "name.params"),
        src.replace(
            "{Fn, Name, Mode};",
            "{Fn, Name};\nenum Mode { Value, Ref, RefMut }",
        ),
        src.replace("note(\"mut\");", "note(p);"),
    ] {
        assert_ne!(bad, src);
        let r = resolve(PackageSource::from_example(&bad));
        assert_ne!(r.errors(), 0, "{bad}");
    }
}

#[test]
fn initializer_label_value_and_tail_are_separate_uses() {
    let text = r#"use std::macros::{Field, Inits, Expr};
fn one(k: Field, v: Expr<u32>, tail: Inits) -> Inits { `$k: $v, $tail` }
"#;
    let ok = resolve(PackageSource::from_example(text));
    assert_eq!(ok.errors(), 0, "{}", ok.render());
    let names = ok.dump();
    for name in ["k", "v", "tail"] {
        assert_eq!(
            names.matches(&format!("{name} = parameter at")).count(),
            1,
            "{names}"
        );
        let wrong = text.replace(&format!("${name}"), "$missing");
        let bad = resolve(PackageSource::from_example(&wrong));
        assert_eq!(bad.errors(), 1, "{}", bad.render());
        assert!(bad.render().contains("missing"), "{}", bad.render());
    }
}

#[test]
fn template_parameter_splices_resolve_as_macro_variables() {
    let source = "pub struct Struct<S> {}
        pub struct Impl<S> {}
        macro fn attach<S>(s: Struct<S>) -> Impl<S> {
            let me = true;
            let other = false;
            `impl S { fn eq(&$me, $other: &Self) -> bool { $me == $other } }`
        }";
    let r = resolve(PackageSource::from_example(source));
    assert_eq!(r.errors(), 0, "{}", r.render());
    use proverb_resolve::{Def, LocalKind};
    let (_, entry) = r
        .world
        .items
        .iter()
        .find(|(_, i)| {
            i.name == "attach"
                && !r.world.beside_std(i.file)
                && i.kind == proverb_resolve::ItemKind::Macro
        })
        .unwrap();
    let names = r.files[entry.file.0 as usize]
        .uses
        .iter()
        .filter_map(|u| match u.def {
            Def::Local(l)
                if matches!(
                    l.kind,
                    LocalKind::Let | LocalKind::SelfValue | LocalKind::Param
                ) =>
            {
                Some((u.at, l))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    let [
        (me, outer_me),
        (other, outer_other),
        (_, receiver),
        (_, argument),
    ] = names.as_slice()
    else {
        panic!("{names:?}")
    };
    assert_eq!(
        (outer_me.kind, outer_other.kind),
        (LocalKind::Let, LocalKind::Let)
    );
    assert_eq!((receiver.kind, receiver.decl), (LocalKind::SelfValue, *me));
    assert_eq!((argument.kind, argument.decl), (LocalKind::Param, *other));
    for old in ["&$me", "$other:", "== $other"] {
        let bad = source.replacen(
            old,
            &old.replace("me", "missing").replace("other", "missing"),
            1,
        );
        let r = resolve(PackageSource::from_example(&bad));
        assert!(
            r.errors() > 0 && r.render().contains("missing"),
            "{}",
            r.render()
        );
    }
}

#[test]
fn field_attributes_are_unique_by_type_on_each_field() {
    let source = r#"// file: meta/lib.prvb
pub struct Tag { pub n: u32 }
// file: app/lib.prvb
use meta::Tag as Label;
use meta;
type Alias = Label;
struct Other { n: u32 }
struct Skip;
const ID: Other = Other { n: 4u32 };
struct Row {
    #[attr(Skip)] #[attr(ID)] z: u32,
    #[attr(Label { n: 1u32 })] #[attr(Other { n: 2u32 })] x: u32,
    #[attr(Label { n: 3u32 })] y: u32,
}"#;
    let r = resolve(PackageSource::from_example(source));
    assert_eq!(r.errors(), 0, "{}", r.render());
    for second in ["Label", "Alias", "meta::Tag"] {
        let bad = source.replace("Other { n: 2u32 }", &format!("{second} {{ n: 2u32 }}"));
        let r = resolve(PackageSource::from_example(&bad));
        assert_eq!(r.errors(), 1, "{}", r.render());
        assert!(r.render().contains("x already has a Tag"), "{}", r.render());
    }
}

#[test]
fn generated_fields_bind_the_actual_subject_across_modules() {
    let source = HEADERS
        .replace("View\")) {}", "View\")) { inner: S, pair: (S, u32, S) }")
        .replace("use dep::{view, tag};", "use dep::{view, tag}; struct S {}")
        .replace("struct A {}", "struct A {} #[derive(view)] struct B {}");
    let r = resolve(PackageSource::from_example(&source));
    assert_eq!(r.errors(), 0, "{}", r.render());
    for subject in ["A", "B"] {
        let actual = r.world.by_name[subject][0];
        let view = r.world.item(r.world.by_name[&format!("{subject}View")][0]);
        let file = r.world.file(view.file);
        let names = &r.files[view.file.0 as usize].uses;
        let fields = file.parsed.tree.node(view.node);
        let count = fields
            .subtree()
            .filter(|n| {
                n.kind() == proverb_syntax::Kind::Ident
                    && names.def(n.index()) == Some(proverb_resolve::Def::Item(actual))
            })
            .count();
        assert_eq!(count, 3, "{}", r.dump());
    }
    for invalid in [
        source.replace("inner: S", "inner: Missing"),
        source.replace("struct B {}", "struct B<T> {}"),
    ] {
        let failed = resolve(PackageSource::from_example(&invalid));
        assert_ne!(failed.errors(), 0);
        assert!(!failed.world.by_name.contains_key("AView"));
    }
}

#[test]
fn module_header_subject_mismatch_names_the_producer() {
    for (descriptor, wrong, right, kind) in [
        ("Struct", "enum E { A }", "struct E {}", "a struct"),
        ("Enum", "struct E {}", "enum E { A }", "an enum"),
    ] {
        let program = format!(
            "use std::macros::{{{descriptor}, Items}}; macro fn view<S>(s: {descriptor}<S>) -> Items {{ `struct View {{}}` }} #[derive(view)]"
        );
        let bad = resolve(PackageSource::from_example(&format!("{program} {wrong}")));
        assert_eq!(bad.errors(), 1, "{}", bad.render());
        assert!(
            bad.render().contains(&format!("view applies to {kind}")),
            "{}",
            bad.render()
        );
        let good = resolve(PackageSource::from_example(&format!("{program} {right}")));
        assert_eq!(good.errors(), 0, "{}", good.render());
    }
}

#[test]
fn module_header_assignment_requires_the_returned_field() {
    let src = include_str!("../../testkit/tests/source-runs/macro-assign-field.prvb");
    let (definition, _) = src.split_once("#[derive(builder)]").unwrap();
    let other = definition.replace(
        "fields += slot;",
        "fields += `$(f.name): Option<$(f.ty)>,`;",
    );
    let rejected = resolve(PackageSource::from_example(&other));
    assert!(
        rejected.errors() > 0,
        "accepted assignment through an unrelated selector"
    );
}

#[test]
fn module_header_distinguishes_chosen_derives_from_options() {
    let decl = r#"use std::macros::{Struct, concat};
macro fn preview<T>(s: Struct<T>) -> Struct {
    `struct $(concat(s.name, "Result")) {}`
}"#;
    for args in ["derive(Clone)", "derive()", "x = 1u32, derive(Clone)"] {
        let src = format!("{decl}\n#[derive(preview({args}))] struct Subject {{}}");
        let r = resolve(PackageSource::from_example(&src));
        assert_eq!(r.errors(), 1, "{}", r.render());
        assert!(
            r.render().contains("preview takes no derives"),
            "{}",
            r.render()
        );
        assert!(!r.world.by_name.contains_key("SubjectResult"));
    }
    let src = format!("{decl}\n#[derive(preview)] struct Subject {{}}");
    let r = resolve(PackageSource::from_example(&src));
    assert_eq!(r.errors(), 0, "{}", r.render());
    assert!(r.world.by_name.contains_key("SubjectResult"));
}

use proverb_resolve::{PackageSource, resolve};
use proverb_target::{PointerWidth, Target};

fn errors(source: &str, width: PointerWidth) -> String {
    let resolved = resolve(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    proverb_types::check_for_target(
        &resolved,
        1,
        true,
        Target {
            pointer_width: width,
            ..Target::host()
        },
    )
    .render(&resolved)
}

#[test]
fn concrete_short_associated_chains_and_aliases_retain_declaration_identity() {
    let source = "trait Shape { type Inner; } struct A {} struct B {}\n\
        impl Shape for A { type Inner = B::Inner; }\n\
        impl Shape for B { type Inner = u32; }\n\
        type Alias = A;\n\
        fn identity(x: Alias::Inner) -> u32 { x }";
    for width in [PointerWidth::W32, PointerWidth::W64] {
        assert!(
            errors(source, width).is_empty(),
            "{}",
            errors(source, width)
        );
    }
}

#[test]
fn expected_results_do_not_resolve_an_ambiguous_short_projection() {
    let source = "trait One { type Out; } trait Two { type Out; } struct S {}\n\
        impl One for S { type Out = u32; } impl Two for S { type Out = bool; }\n\
        fn identity(x: S::Out) -> u32 { x }";
    for width in [PointerWidth::W32, PointerWidth::W64] {
        let error = errors(source, width);
        assert_eq!(error.matches("error[").count(), 1, "{error}");
        assert!(error.contains("P0219"), "{error}");
        let qualified = source.replace("S::Out", "<S as One>::Out");
        assert!(errors(&qualified, width).is_empty());
    }
}

#[test]
fn closed_associated_cycles_are_reported_once_without_cascades() {
    let examples = [
        "trait Shape { type Inner; } struct S {} impl Shape for S { type Inner = S::Inner; }",
        "trait Shape { type Inner; } struct A {} struct B {}\n\
         impl Shape for A { type Inner = B::Inner; }\n\
         impl Shape for B { type Inner = A::Inner; }",
    ];
    for source in examples {
        for width in [PointerWidth::W32, PointerWidth::W64] {
            let error = errors(source, width);
            assert_eq!(error.matches("error[").count(), 1, "{error}");
            assert!(error.contains("P0236"), "{error}");
            assert!(!error.contains("source implementation"), "{error}");
            assert!(!error.contains("source trait"), "{error}");
        }
    }
}

#[test]
fn an_earlier_valid_implementation_is_not_blamed_for_another_cycle() {
    let source = "trait Shape { type Inner; }\n\
        struct Good {} struct A {} struct B {}\n\
        impl Shape for Good { type Inner = u32; }\n\
        impl Shape for A { type Inner = B::Inner; }\n\
        impl Shape for B { type Inner = A::Inner; }\n\
        fn broken(x: A::Inner) -> u32 { x }";
    let error = errors(source, PointerWidth::W64);
    assert_eq!(error.matches("error[").count(), 1, "{error}");
    assert!(error.contains("P0236"), "{error}");
    assert!(!error.contains("impl Shape for Good"), "{error}");
}

#[test]
fn separate_cycles_each_have_one_diagnostic() {
    let source = "trait Shape { type Inner; } struct A {} struct B {} struct C {}\n\
        impl Shape for A { type Inner = A::Inner; }\n\
        impl Shape for B { type Inner = C::Inner; }\n\
        impl Shape for C { type Inner = B::Inner; }";
    let error = errors(source, PointerWidth::W64);
    assert_eq!(error.matches("error[").count(), 2, "{error}");
    assert_eq!(error.matches("P0236").count(), 2, "{error}");
    assert!(
        error.contains("<A as Shape>::Inner -> <A as Shape>::Inner"),
        "{error}"
    );
    assert!(
        error.contains("<B as Shape>::Inner -> <C as Shape>::Inner -> <B as Shape>::Inner"),
        "{error}"
    );
}

#[test]
fn primitive_receivers_and_imported_trait_aliases_keep_their_identity() {
    let source = "trait Shape { type Inner; } use example::Shape as Alias;\n\
        impl Alias for u32 { type Inner = bool; }\n\
        fn identity(x: u32::Inner) -> bool { x }";
    for width in [PointerWidth::W32, PointerWidth::W64] {
        assert!(
            errors(source, width).is_empty(),
            "{}",
            errors(source, width)
        );
    }
}

#[test]
fn same_module_cross_file_imports_keep_associated_identity() {
    let resolved = resolve(vec![proverb_resolve::standard(), PackageSource {
        name: "example".into(), standard: false, shown_under: String::new(),
        files: vec![
            ("a.prvb".into(), "pub trait Shape { type Inner; } pub struct S {} impl Shape for S { type Inner = u32; }".into()),
            ("b.prvb".into(), "use example::S as Alias; fn identity(x: Alias::Inner) -> u32 { x }".into()),
        ],
    }]);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let result = proverb_types::check(&resolved, 1).render(&resolved);
    assert!(result.is_empty(), "{result}");
}

#[test]
fn inherent_self_uses_the_same_closed_associated_lookup() {
    let source = "trait Shape { type Inner; } struct S {}\n\
        impl Shape for S { type Inner = u32; }\n\
        impl S { fn identity(x: Self::Inner) -> u32 { x } }";
    for width in [PointerWidth::W32, PointerWidth::W64] {
        assert!(
            errors(source, width).is_empty(),
            "{}",
            errors(source, width)
        );
    }
}

#[test]
fn a_closed_cycle_cannot_hide_in_a_normalized_receiver() {
    let source = "trait Shape { type Inner; } struct A {} struct B {}\n\
        impl Shape for A { type Inner = <B::Inner as Shape>::Inner; }\n\
        impl Shape for B { type Inner = A; }";
    let error = errors(source, PointerWidth::W64);
    assert_eq!(error.matches("error[").count(), 1, "{error}");
    assert!(error.contains("P0236"), "{error}");
    // No concrete cycle is diagnosed for this finite graph. Its nested query
    // is still outside the core SCT normalizer's current precision; do not
    // present this diagnostic control as full source-to-core acceptance.
    let finite = source.replace("type Inner = A;", "type Inner = C;")
        + " struct C {} impl Shape for C { type Inner = u32; }";
    assert!(
        errors(&finite, PointerWidth::W64).is_empty(),
        "{}",
        errors(&finite, PointerWidth::W64)
    );
}

#[test]
fn an_unrelated_overlap_does_not_hide_a_cycle_on_the_same_receiver() {
    let source = "trait Bad { type X; } trait Cycle { type Out; } struct S {}\n\
        impl Bad for S { type X = u32; } impl Bad for S { type X = bool; }\n\
        impl Cycle for S { type Out = <S as Cycle>::Out; }";
    let error = errors(source, PointerWidth::W64);
    assert_eq!(error.matches("error[").count(), 2, "{error}");
    assert!(error.contains("P0235"), "{error}");
    assert!(error.contains("P0236"), "{error}");
}

#[test]
fn failing_sibling_projections_do_not_hide_separate_cycles() {
    let source = "trait Shape { type Out; } struct A {} struct B {}\n\
        impl Shape for A { type Out = (B::Out, A::Out); }\n\
        impl Shape for B { type Out = B::Out; }";
    let error = errors(source, PointerWidth::W64);
    assert_eq!(error.matches("error[").count(), 2, "{error}");
    assert_eq!(error.matches("P0236").count(), 2, "{error}");
}

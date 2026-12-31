use proverb_resolve::{PackageSource, resolve};
use proverb_target::{PointerWidth, Target};

fn errors(source: &str, width: PointerWidth) -> String {
    let resolved = resolve(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    proverb_types::check_for_target(
        &resolved,
        1,
        true,
        Target::new(width, Target::host().endian),
    )
    .render(&resolved)
}

#[test]
fn short_associated_chains_and_aliases_retain_declaration_identity() {
    // a definition reads a projection of a smaller receiver (RFC 0044)
    let source = "trait Shape { type Inner; } struct B {} struct Wrap<T> { t: T }\n\
        impl<T: Shape> Shape for Wrap<T> { type Inner = T::Inner; }\n\
        impl Shape for B { type Inner = u32; }\n\
        type Alias = Wrap<B>;\n\
        fn identity(x: <Alias as Shape>::Inner) -> u32 { x }";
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
fn each_definition_with_a_receiver_not_smaller_is_reported_once() {
    // (source, definitions that read a receiver not smaller than their head)
    let examples = [
        (
            "trait Shape { type Inner; } struct S {} impl Shape for S { type Inner = S::Inner; }",
            1,
        ),
        (
            "trait Shape { type Inner; } struct A {} struct B {}\n\
             impl Shape for A { type Inner = B::Inner; }\n\
             impl Shape for B { type Inner = A::Inner; }",
            2,
        ),
        (
            "trait Shape { type Inner; } struct A {} struct B {} struct C {}\n\
             impl Shape for A { type Inner = A::Inner; }\n\
             impl Shape for B { type Inner = C::Inner; }\n\
             impl Shape for C { type Inner = B::Inner; }",
            3,
        ),
        (
            "trait Shape { type Out; } struct A {} struct B {}\n\
             impl Shape for A { type Out = (B::Out, A::Out); }\n\
             impl Shape for B { type Out = B::Out; }",
            2,
        ),
    ];
    for (source, count) in examples {
        for width in [PointerWidth::W32, PointerWidth::W64] {
            let error = errors(source, width);
            assert_eq!(error.matches("error[").count(), count, "{error}");
            assert_eq!(error.matches("P0236").count(), count, "{error}");
            assert!(error.contains("is not smaller than"), "{error}");
            assert!(!error.contains("source implementation"), "{error}");
            assert!(!error.contains("source trait"), "{error}");
        }
    }
}

#[test]
fn a_valid_implementation_is_not_blamed_for_another_definition() {
    let source = "trait Shape { type Inner; }\n\
        struct Good {} struct A {} struct B {}\n\
        impl Shape for Good { type Inner = u32; }\n\
        impl Shape for A { type Inner = B::Inner; }\n\
        impl Shape for B { type Inner = A::Inner; }\n\
        fn broken(x: A::Inner) -> u32 { x }";
    let error = errors(source, PointerWidth::W64);
    assert_eq!(error.matches("error[").count(), 2, "{error}");
    assert_eq!(error.matches("P0236").count(), 2, "{error}");
    assert!(!error.contains("impl Shape for Good"), "{error}");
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
        layout: Default::default(), name: "example".into(), standard: false, shown_under: String::new(),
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
fn a_projection_of_a_projection_is_reported() {
    // a nested projection is rejected by its form, whatever the graph
    let source = "trait Shape { type Inner; } struct A {} struct B {} struct C {}\n\
        impl Shape for A { type Inner = <B::Inner as Shape>::Inner; }\n\
        impl Shape for B { type Inner = C; }\n\
        impl Shape for C { type Inner = u32; }";
    let error = errors(source, PointerWidth::W64);
    assert_eq!(error.matches("error[").count(), 1, "{error}");
    assert!(error.contains("P0236"), "{error}");
    assert!(
        error.contains("is an associated type of an associated type"),
        "{error}"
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
fn generic_supertrait_projections_in_member_signatures() {
    let source = "trait Family { type Item; }
        trait Read: Family { fn read(&self) -> Option<<Self as Family>::Item>; }
        struct Boxed<T> { x: T }
        impl<T> Family for Boxed<T> { type Item = T; }
        impl<T> Read for Boxed<T> { fn read(&self) -> Option<T> { None } }";
    for width in [PointerWidth::W32, PointerWidth::W64] {
        let valid = errors(source, width);
        assert!(valid.is_empty(), "{valid}");
        let invalid = errors(&source.replace("Option<T>", "Option<bool>"), width);
        assert!(invalid.contains("P0200"), "{invalid}");
    }
}

#[test]
fn primitive_self_call_keeps_its_implementation() {
    let source = "
trait Count { fn count() -> u32; fn via_self() -> u32; }
trait Other { fn count() -> bool; }
impl Count for u32 {
    fn count() -> u32 { 42 }
    fn via_self() -> u32 { Self::count() }
}
impl Other for u32 { fn count() -> bool { true } }
";
    for width in [PointerWidth::W32, PointerWidth::W64] {
        let report = errors(source, width);
        assert!(!report.contains("error["), "{report}");
        // Outside that implementation, the return type cannot break the tie.
        let ambiguous = format!("{source}\nfn outside() -> u32 {{ u32::count() }}");
        let report = errors(&ambiguous, width);
        assert!(report.contains("P0219"), "{report}");
    }
}

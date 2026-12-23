//! Unused implementations must still establish their associated bounds.
use proverb_resolve::{PackageSource, resolve};
use proverb_types::{check, check_with_locals, codes};

fn verify(source: &str, accept: bool) {
    let resolved = resolve(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    for checked in [check(&resolved, 1), check_with_locals(&resolved, 2)] {
        let diagnostics: Vec<_> = checked
            .files
            .iter()
            .flat_map(|f| &f.diags)
            .filter(|d| !d.code.is_warning())
            .map(|d| d.code)
            .collect();
        let expected = if accept {
            vec![]
        } else {
            vec![codes::GENERIC_REQUIREMENT]
        };
        assert_eq!(
            diagnostics,
            expected,
            "{source}\n{}",
            checked.render(&resolved)
        );
        if !accept {
            assert!(checked.render(&resolved).contains("Marker"));
        }
    }
}

#[test]
fn associated_bounds_are_checked_without_a_call() {
    let source = r#"
        trait Marker { }
        trait Family { type Out: Marker; }
        struct Number { }
        impl Family for Number { type Out = u32; }
        fn main() { }
    "#;
    verify(source, false);
    verify(&format!("{source} impl Marker for u32 {{}}"), true);
}

#[test]
fn associated_bounds_use_the_implemented_trait_arguments() {
    let source = r#"
        trait Marker<A> { }
        trait Family<A> { type Out: Marker<A>; }
        struct Number { }
        impl Marker<u8> for u32 { }
        impl Family<u64> for Number { type Out = u32; }
    "#;
    verify(source, false);
    verify(&source.replace("Family<u64>", "Family<u8>"), true);
}

#[test]
fn associated_bounds_use_only_the_implementation_assumptions() {
    let source = r#"
        trait Marker { }
        trait Family { type Out: Marker; }
        struct Boxed<T> { value: T }
        impl<T> Family for Boxed<T> { type Out = T; }
    "#;
    verify(source, false);
    verify(&source.replace("impl<T>", "impl<T: Marker>"), true);
}

#[test]
fn a_forwarded_output_retains_its_declared_bound() {
    verify(
        r#"
        trait Marker { }
        trait Family { type Out: Marker; }
        struct Boxed<T> { value: T }
        impl<T: Family> Family for Boxed<T> { type Out = T::Out; }
    "#,
        true,
    );
}

#[test]
fn permission_evidence_is_structural_and_uses_the_standard_trait_identity() {
    let source = r#"
        use std::perm::{Abort, Fungible};
        trait Marker { type Token: ?Discard + Fungible; }
        struct Number { }
        impl Marker for Number { type Token = (Abort, ()); }
    "#;
    verify(source, true);
    verify(&source.replace("(Abort, ())", "(Abort, u32)"), false);
    verify(
        &source.replace(
            "use std::perm::{Abort, Fungible};",
            "use std::perm::Abort; trait Fungible { }",
        ),
        false,
    );
}

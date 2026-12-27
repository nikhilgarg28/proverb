//! RFC 0173. Vary the declarations independently of the package cases.
use proverb_resolve::{PackageSource, resolve};
use proverb_types::check;

fn verify(text: &str, error: Option<&str>) {
    let resolved = resolve(PackageSource::from_example(text));
    let checked = check(&resolved, 1);
    let rendered = resolved.render() + &checked.render(&resolved);
    let errors = resolved.errors() + checked.errors();
    match error {
        Some(fragment) => assert!(
            errors > 0 && rendered.contains(fragment),
            "expected {fragment} in {text}\n{rendered}"
        ),
        None => assert_eq!(errors, 0, "{text}\n{rendered}"),
    }
}

#[test]
fn guard_shape_and_parameter_identity() {
    let prelude = "trait A<X, Y> {} trait P {} trait Q {}";
    for (tail, fragment) in [
        ("trait C<X,Y>: A<Y,X> whenever X: P {}", "carry X"),
        ("trait C<X,Y>: A<X,X> whenever X: P {}", "carry Y"),
        ("trait C<X,Y>: A<X,Y> whenever Self: Copy {}", "guard"),
        ("trait C<X,Y>: A<X,Y> whenever bool: P {}", "type parameter"),
        (
            "trait C<X,Y>: A<X,Y> whenever X: P { type Output; }",
            "associated types",
        ),
        ("trait C<X,Y>: A<X,Y> whenever X: P where Y: Q {}", "Y: Q"),
    ] {
        verify(&format!("{prelude} {tail}"), Some(fragment));
    }
    verify(
        &format!("{prelude} trait C<K,V>: A<K,V> whenever K: P + Q, V: P where K: Q {{}}"),
        None,
    );
}

#[test]
fn free_guard_becomes_concrete_in_either_order() {
    for guards in ["Q: P, Self: M", "Self: M, Q: P"] {
        let start = format!(
            "trait Base<Q> {{}} trait P {{}} trait M {{}}
            trait C<Q>: Base<Q> whenever {guards} {{}}
            struct W<T> {{ x: T }}
            impl<T> Base<T> for W<T> {{}}
            impl M for W<u32> {{}}"
        );
        verify(&start, None);
        let active = format!("{start} impl P for u32 {{}}");
        verify(&active, Some("C<u32> for W<u32>"));
        verify(&format!("{active} impl C<u32> for W<u32> {{}}"), None);
    }
}

#[test]
fn unrelated_index_restrictions_are_local_to_a_matching_head() {
    let base = "trait A {} trait P {} trait C: A whenever Self: P {}
        struct K {} struct Indexed<n: Nat> {}
        impl A for K {} impl P for Indexed<0> {}";
    verify(base, None);
    verify(
        &format!("{base} impl<n: Nat> A for Indexed<n> {{}}"),
        Some("fixed index"),
    );
}

#[test]
fn copied_parameter_bounds_are_checked_even_without_an_implementation() {
    let base = "trait P {} trait M {} trait A<X: P> {}";
    verify(
        &format!("{base} trait C<T: P>: A<T> whenever Self: M {{}}"),
        None,
    );
    verify(
        &format!("{base} trait C<T>: A<T> whenever Self: M {{}}"),
        Some("copy the anchor"),
    );
}

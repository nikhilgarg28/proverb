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
        ("trait C<X,Y>: A<X,Y> whenever Self: ?Discard {}", "guard"),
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

#[test]
fn associated_outputs_refine_the_whole_head() {
    let base = "trait Src { type Item; } trait Base<Q> {} trait Mark {}
        trait Extra<Q>: Base<Q> whenever Self: Mark {}
        struct W<T> { x: T }
        impl<U, T: Src<Item = U>> Base<U> for W<T> {}
        impl<T: Src<Item = u32>> Mark for W<T> {}";
    verify(base, Some("Extra<u32>"));
    verify(
        &format!("{base} impl<T: Src<Item = u32>> Extra<u32> for W<T> {{}}"),
        None,
    );
    let conflict = "trait Src { type Item; } trait Base {} trait Mark {}
        trait Extra: Base whenever Self: Mark {} struct W<T> { x: T }
        impl<T: Src<Item = bool>> Base for W<T> {}
        impl<T: Src<Item = u32>> Mark for W<T> {}";
    verify(conflict, None);
    verify(
        &conflict.replace("u32", "bool"),
        Some("no implementation covers"),
    );
}

#[test]
fn constructed_provider_argument_must_meet_its_class() {
    let text = "trait Base {} trait Mark {} trait Other {}
        trait Extra: Base whenever Self: Mark {}
        struct Bag<U: ?Discard> { x: U } struct Cup<T: ?Discard> { x: T }
        impl<U: ?Discard> Base for Cup<Bag<Bag<U>>> {}
        impl<U: ?Discard> Mark for Cup<Bag<Bag<U>>> {}
        impl<T> Other for Bag<T> {}
        impl<U: ?Discard> Extra for Cup<Bag<Bag<U>>> where Bag<Bag<U>>: Other {}";
    verify(text, Some("would also need"));
    verify(
        &text.replace("impl<T> Other", "impl<T: ?Discard> Other"),
        None,
    );
}

#[test]
fn models_match_by_the_source_declaration_and_its_arguments() {
    let text = "use std::logical::ModelOf; struct G<T> { x: T }
        trait Base {} trait Mark {} trait Extra: Base whenever Self: Mark {}
        impl<T> Base for ModelOf<G<T>> {}
        impl<U> Mark for ModelOf<G<U>> {}
        impl<V> Extra for ModelOf<G<V>> {}";
    verify(text, None);
    verify(
        &text.replace("impl<V> Extra for ModelOf<G<V>> {}", ""),
        Some("no implementation covers"),
    );
}

#[test]
#[ignore = "scaling benchmark, run with --ignored --nocapture"]
fn many_anchors() {
    use std::fmt::Write;
    for n in [1_000, 2_000, 4_000] {
        let mut items = String::new();
        for i in 0..n {
            writeln!(&mut items,"struct K{i} {{}} impl Base for K{i} {{}} impl Mark for K{i} {{}} impl Extra for K{i} {{}}").unwrap();
        }
        for clause in ["+ Mark", "whenever Self: Mark"] {
            let text =
                format!("trait Base {{}} trait Mark {{}} trait Extra: Base {clause} {{}}\n{items}");
            let start = std::time::Instant::now();
            verify(&text, None);
            eprintln!("{n} anchors {clause} {:?}", start.elapsed());
        }
    }
}

#[test]
fn marker_prerequisites_are_checked_in_both_directions() {
    let base = "trait A {} trait C: A whenever Self: Copy {}";
    verify(&format!("{base} impl A for u32 {{}}"), Some("C for u32"));
    verify(
        &format!("{base} struct R {{}} impl A for R {{}} impl C for R {{}}"),
        Some("R: Copy"),
    );
    verify(
        "trait A {} trait C: A whenever Self: Copy where Self: Discard {}",
        None,
    );
    verify(
        "trait A {} trait C: A whenever Self: Discard where Self: Copy {}",
        Some("restate"),
    );
    verify(
        "trait A {} trait C: A whenever Self: Closed {} trait Visit { fn go<T: C>(); }",
        Some("cannot be bounded `Closed`"),
    );
    verify(
        "trait A {} trait C: A whenever Self: Copy {} struct R {} impl Copy for R {}",
        Some("derived"),
    );
}

#[test]
fn changing_a_field_bound_changes_coverage() {
    let src = "trait A {} trait C: A whenever Self: Copy {}
        #[derive(Copy)] struct Bag<T: ?Discard> { x: T }
        impl<T: ?Discard> A for Bag<T> {}
        impl<T: Copy> C for Bag<T> {}";
    verify(src, None);
    verify(
        &src.replace("impl<T: Copy>", "impl<T>"),
        Some("Bag<T>: Copy"),
    );
    verify(
        &src.replace("impl<T: Copy> C for Bag<T> {}", ""),
        Some("C for Bag<T>"),
    );
}

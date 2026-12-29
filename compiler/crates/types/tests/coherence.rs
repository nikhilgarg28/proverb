use proverb_resolve::{PackageSource, resolve};
fn errors(s: &str) -> String {
    let r = resolve(PackageSource::from_example(s));
    assert_eq!(r.errors(), 0, "{}", r.render());
    proverb_types::check(&r, 1).render(&r)
}
#[test]
fn drop_compares_bindings_by_type_and_uses_the_language_item() {
    let source = "trait Source { type Out; } struct W<T: Source<Out = u32>> { x: T }";
    for (bound, reject) in [
        ("Source<Out = u32>", false),
        ("Source<Out = bool>", true),
        ("Source", true),
    ] {
        let report = errors(&format!(
            "{source} impl<X: {bound}> Drop for W<X> {{ type Needs = (); type NeedsMut = (); type Gives = (); fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {{}} }}"
        ));
        if reject {
            assert!(report.contains("P0259"), "{report}");
        } else {
            assert!(report.is_empty(), "{report}");
        }
    }
    assert!(errors("trait Drop {} struct Wrap<T> { x:T } impl Drop for Wrap<u32> {}").is_empty());
    assert!(errors("use std::alloc::AllocId; struct W<k: AllocId> {} impl<i: AllocId> Drop for W<i> { type Needs = (); type NeedsMut = (); type Gives = (); fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {} }").is_empty());
}

#[test]
fn drop_requires_explicit_parameters_even_when_the_type_has_defaults() {
    let source = "struct W<T, U = u32> { x: T, y: U }";
    for (head, expected) in [
        ("impl<X, Y> Drop for W<X, Y>", ""),
        ("impl<X> Drop for W<X>", "P0259"),
        ("impl<X, Y> Drop for W<X>", "P0259"),
        ("impl Drop for W", "P0201"),
        ("impl Drop for W<u8, u8, u8>", "P0201"),
    ] {
        let report = errors(&format!(
            "{source} {head} {{ type Needs = (); type NeedsMut = (); type Gives = (); fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {{}} }}"
        ));
        if expected.is_empty() {
            assert!(report.is_empty(), "{report}");
        } else {
            assert!(report.contains(expected), "{report}");
            assert_eq!(report.matches("error[").count(), 1, "{report}");
        }
    }
}

#[test]
fn unused_overlap_and_distinct_arguments() {
    assert!(
        errors("trait Tag {} struct W<T> { x:T } impl<T> Tag for W<T> {} impl Tag for W<u32> {}")
            .contains("P0235")
    );
    assert!(
        errors("trait Tag<T> {} struct S {} impl Tag<u32> for S {} impl Tag<bool> for S {}")
            .is_empty()
    );
    assert!(
        errors("trait Tag<T> {} struct S {} impl<T> Tag<T> for S {} impl Tag<bool> for S {}")
            .contains("P0235")
    );
}
#[test]
fn bounds_outputs_and_aliases_do_not_separate_heads() {
    assert!(errors("trait A {} trait B {} trait Tag {} struct W<T> { x:T } impl<T:A> Tag for W<T> {} impl<T:B> Tag for W<T> {}").contains("P0235"));
    assert!(errors("trait Tag { type Out; } struct S {} impl Tag for S { type Out=u32; } impl Tag for S { type Out=bool; }").contains("P0235"));
    assert!(errors("trait Tag {} use example::Tag as Other; struct S {} type Alias=S; impl Tag for S {} impl Other for Alias {}").contains("P0235"));
}
#[test]
fn repeated_parameters_and_finite_types() {
    assert!(errors("trait Tag {} struct Pair<A,B>{a:A,b:B} impl<T> Tag for Pair<T,T> {} impl Tag for Pair<u32,bool> {}").is_empty());
    assert!(errors("trait Tag {} struct Pair<A,B>{a:A,b:B} impl<T> Tag for Pair<T,T> {} impl Tag for Pair<u32,u32> {}").contains("P0235"));
    assert!(errors("trait Tag {} struct W<T>{x:T} struct Pair<A,B>{a:A,b:B} impl<T> Tag for Pair<T,W<T>> {} impl<U> Tag for Pair<W<U>,U> {}").is_empty());
}
#[test]
fn logical_positions_are_removed_and_ordinary_identity_retained() {
    assert!(errors("use std::alloc::AllocId; trait Tag<k:AllocId> {} struct S<k:AllocId> {} impl<a:AllocId,b:AllocId> Tag<a> for S<b> {} impl<k:AllocId> Tag<k> for S<k> {}").contains("P0235"));
    assert!(
        errors("trait Tag {} struct A {} struct B {} impl Tag for A {} impl Tag for B {}")
            .is_empty()
    );
}
#[test]
fn trait_methods_keep_application_identity() {
    assert!(errors("trait Family<T> { fn get()->T; } struct S {} impl Family<u32> for S { fn get()->u32 { 7 } } impl Family<bool> for S { fn get()->bool { true } }").is_empty());
    assert!(
        errors("struct S {} impl S { fn get()->u32 { 7 } } impl S { fn get()->bool { true } }")
            .contains("P0219")
    );
}

#[test]
fn abstract_fields_and_ambiguous_trait_calls_are_rejected() {
    assert!(errors("fn f<T>(x: &T)->u32 { x.field }").contains("P0203"));
    assert!(errors("trait A { fn get(&self)->u32; } trait B { fn get(&self)->u32; } struct S {} impl A for S { fn get(&self)->u32 {7} } impl B for S { fn get(&self)->u32 {8} } fn f(s:&S)->u32 {s.get()}").contains("P0219"));
}

#[test]
fn direct_structural_receivers_and_receiver_selection() {
    for ty in ["(u32,bool)", "[u32;2]", "[u32]"] {
        assert!(
            errors(&format!(
                "trait Tag {{}} impl Tag for {ty} {{}} impl Tag for {ty} {{}}"
            ))
            .contains("P0235"),
            "{ty}"
        );
    }
    assert!(errors("trait Get<T> {fn get(&self)->T;} struct W<T>{x:T} impl Get<u32> for W<u32> {fn get(&self)->u32{self.x}} impl Get<bool> for W<bool> {fn get(&self)->bool{self.x}} fn f(w:&W<bool>)->bool{w.get()}").is_empty());
}

#[test]
fn incompatible_receiver_does_not_use_default_fallback() {
    assert!(errors("trait Tag {fn get(&self)->u32;} struct W<T>{x:T} impl Tag for W<u32> {fn get(&self)->u32{7}} fn f(w:&W<bool>)->u32{w.get()}").contains("P0203"));
}

#[test]
fn qualified_projection_requires_unique_evidence() {
    let declarations = include_str!("ui/qualified-projection/app/main.prvb");
    let report = errors(declarations);
    assert!(report.is_empty(), "{report}");
    let missing = errors(&declarations.replace("Item: Mark", "Item"));
    assert!(missing.contains("P0219"), "{missing}");
    let overlapping = errors(&format!(
        "{declarations} impl<U: Mark> Read for (U,) {{ fn read(&self) -> u32 {{ 3 }} }}"
    ));
    assert!(overlapping.contains("P0235"), "{overlapping}");
    assert!(overlapping.contains("P0219"), "{overlapping}");
}

#[test]
fn projections_in_function_pointer_entries_are_checked_in_impl_heads() {
    let prefix = "trait Source { type Item; } trait Tag<F> {} struct Cell<T> { v: T }";
    for clause in ["needs", "gives"] {
        for (entry, reject) in [("T::Item", true), ("u32", false)] {
            let source = format!(
                "{prefix} impl<T: Source> Tag<fn() -> u32 {clause}({entry})> for Cell<T> {{}}"
            );
            let report = errors(&source);
            if reject {
                assert!(report.contains("P0236"), "{clause}: {report}");
                assert_eq!(report.matches("error[").count(), 1, "{report}");
            } else {
                assert!(report.is_empty(), "{clause}: {report}");
            }
        }
    }
}

#[test]
fn projections_in_trait_value_types_are_checked_in_impl_heads() {
    let prefix =
        "trait Source { type Item; } trait Tag<F> {} trait Bound<A> {} struct Cell<T> { v: T }";
    for shape in [
        "Any<|S: Source| -> (fn(S) -> u32, ENTRY)>",
        "Any<|S: Bound<ENTRY>| -> fn(S) -> u32>",
        "Any<|S: Source<Item = ENTRY>| -> fn(S) -> u32>",
    ] {
        for (entry, reject) in [("T::Item", true), ("u32", false)] {
            let head = shape.replace("ENTRY", entry);
            let source = format!("{prefix} impl<T: Source> Tag<{head}> for Cell<T> {{}}");
            let report = errors(&source);
            if reject {
                assert!(report.contains("P0236"), "{head}: {report}");
                assert_eq!(report.matches("error[").count(), 1, "{report}");
            } else {
                assert!(report.is_empty(), "{head}: {report}");
            }
        }
    }
}

use proverb_resolve::{PackageSource, resolve};

fn elaborate(text: &str) -> proverb_elab::Elaborated {
    let source = PackageSource {
        name: "generic_test".into(),
        standard: false,
        shown_under: "generic_test".into(),
        files: vec![("main.prvb".into(), text.into())],
    };
    let resolved = resolve(vec![source]);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let core = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(core.diags.is_empty(), "{}", core.render(&resolved));
    core
}

#[test]
fn associated_declarations_preserve_abstract_copy_and_discard_evidence() {
    let good = elaborate(
        r#"
        trait Family<A> { type Out: Copy; }
        struct Number { }
        impl Family<u32> for Number { type Out = u32; }
        fn duplicate<T: Family<u32>>(value: &<T as Family<u32>>::Out) -> <T as Family<u32>>::Out { value }
        fn main() { }
    "#,
    );
    proverb_core::check_program(&good.program).unwrap();
    // an unused associated definition still satisfies its declared
    // classes; the type checker reports it (`gen.assoc.discard`)
    let source = PackageSource {
        name: "generic_test".into(),
        standard: false,
        shown_under: "generic_test".into(),
        files: vec![(
            "main.prvb".into(),
            r#"
        trait Family { type Out: Copy; }
        struct Number { }
        #[derive(!Discard)]
        struct Linear { }
        impl Family for Number { type Out = Linear; }
        fn main() { }
    "#
            .into(),
        )],
    };
    let resolved = resolve(vec![source]);
    let checked = proverb_types::check_with_locals(&resolved, 1);
    let shown = checked.render(&resolved);
    assert!(
        shown.contains("P0225") && shown.contains("`Linear` is not `Copy`"),
        "{shown}"
    );
    let linear = elaborate(
        r#"
        trait Family { type Out: ?Discard; }
        fn abandon<T: Family>(value: <T as Family>::Out) { }
        fn main() { }
    "#,
    );
    assert!(
        proverb_core::check_program(&linear.program).is_err(),
        "a possibly-linear associated output cannot be abandoned"
    );
}

#[test]
fn associated_output_methods_use_their_declared_evidence() {
    let core = elaborate(
        r#"
        trait Read { fn into_u32(self) -> u32; }
        impl Read for u32 { fn into_u32(self) -> u32 { self } }
        trait Factory { type Out: Read; fn make() -> <Self as Factory>::Out; }
        struct Number { }
        impl Factory for Number { type Out = u32; fn make() -> u32 { 42 } }
        fn create<T: Factory>() -> u32 {
            let value = <T as Factory>::make();
            value.into_u32()
        }
        fn main() -> u32 { create<Number>() }
    "#,
    );
    proverb_core::check_program(&core.program).unwrap();
}

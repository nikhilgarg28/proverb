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
fn unrepresented_declaration_requirements_are_never_erased() {
    for source in [
        "trait Bad { type Out: Copy<u32>; }",
        "trait Bad { type Out: Copy(7); }",
        "trait Bad { type Out: ?Discard(7); }",
        "trait Bad { type Out: ?Discard<u32>; }",
        "trait Bad<T: Copy<u32>> { }",
        "trait Marker { } trait Keep<T> where T: Marker { fn get(&self) -> u32 { 42 } }",
        "trait Marker { } trait Keep { fn get(&self) -> u32 { 42 } } struct W<T> { value: T } impl<T> Keep for W<T> where T: Marker { }",
        "trait Keep<T: Ord> { fn get(&self) -> u32 { 42 } }",
        "trait Keep { fn get(&self) -> u32 { 42 } } struct W<T> { value: T } impl<T: Ord> Keep for W<T> { }",
    ] {
        let resolved = resolve(PackageSource::from_example(source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = proverb_types::check_with_locals(&resolved, 1);
        let core = proverb_elab::elaborate(&resolved, &checked, 1);
        assert!(
            !core.diags.is_empty(),
            "an unsupported requirement was erased: {source}"
        );
        assert!(core.render(&resolved).contains("P0300"));
    }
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
fn associated_type_trait_requirements_are_preserved() {
    let good = elaborate(
        r#"
        trait Marker { }
        trait Family { type Out: Marker; }
        struct Number { }
        impl Marker for u32 { }
        impl Family for Number { type Out = u32; }
        fn main() { }
    "#,
    );
    proverb_core::check_program(&good.program).unwrap();
    let bad = elaborate(
        r#"
        trait Marker { }
        trait Family { type Out: Marker; }
        struct Number { }
        impl Family for Number { type Out = u32; }
        fn main() { }
    "#,
    );
    assert!(
        proverb_core::check_program(&bad.program).is_err(),
        "the implementation must establish its associated output's trait bounds"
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

#[test]
fn pointer_sized_identity_cannot_supply_fixed_width_trait_evidence() {
    for fixed in ["u32", "u64"] {
        let source = format!(
            r#"
            trait Flag {{ fn value(&self) -> u32; }}
            impl Flag for usize {{ fn value(&self) -> u32 {{ 42 }} }}
            fn read<T: Flag>(x: &T) -> u32 {{ x.value() }}
            fn main() -> u32 {{ let x = 1{fixed}; read(&x) }}
        "#
        );
        let resolved = resolve(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 1, "{}", checked.render(&resolved));
        assert!(
            checked.render(&resolved).contains("P0225"),
            "usize evidence leaked to {fixed}"
        );
    }
}

#[test]
fn never_result_has_no_core_constructor() {
    let core = elaborate(include_str!("never-result.prvb"));
    proverb_core::check_program(&core.program).unwrap();
    let spin = core.program.fns.iter().find(|f| f.name == "spin").unwrap();
    let proverb_core::Ty::Named(never) = &spin.ret else {
        panic!("return type was {:?}", spin.ret)
    };
    assert!(
        core.program
            .enums
            .iter()
            .any(|e| e.name == *never && e.variants.is_empty())
    );
    let mut inhabited = core.program.clone();
    let declared = inhabited
        .enums
        .iter_mut()
        .find(|e| e.name == "NoEvent")
        .unwrap();
    declared.variants.push(("Present".into(), vec![]));
    assert!(proverb_core::check_program(&inhabited).is_err());
    let mut forged = core.program;
    forged
        .fns
        .iter_mut()
        .find(|f| f.name == "spin")
        .unwrap()
        .body = Some(proverb_core::Stmt::Ret(proverb_core::Operand::Unit, vec![]));
    assert!(proverb_core::check_program(&forged).is_err());
}

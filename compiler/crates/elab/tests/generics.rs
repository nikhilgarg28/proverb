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
fn generic_source_retains_contracts_and_inferred_arguments_in_core() {
    let core = elaborate(
        r#"
        fn identity<T: ?Discard>(x: T) -> (r: T) gives(@(r === x)) { x }
        fn main() -> u32 { identity(37) }
    "#,
    );
    assert_eq!(core.program.generics.functions.len(), 1);
    assert!(
        core.program.generics.functions[0]
            .definition
            .typed_postcondition
            .is_some()
    );
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn a_generic_aggregate_is_checked_with_an_opaque_field_type() {
    let core = elaborate(
        r#"
        struct Wrap<T: ?Discard> { value: T }
        fn unwrap<T: ?Discard>(value: Wrap<T>) -> T { value.value }
        fn main() -> u32 { unwrap(Wrap { value: 42 }) }
    "#,
    );
    assert_eq!(core.program.generics.structs.len(), 1);
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn declared_copy_evidence_survives_elaboration() {
    let core = elaborate(
        r#"
        fn duplicate<T: Copy>(x: &T) -> T { x }
        fn main() -> u32 { let x = 12; duplicate(&x) }
    "#,
    );
    assert!(core.program.generics.functions[0].parameters[0].copy);
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn generic_discard_is_explicit_on_each_branch_and_at_return() {
    let core = elaborate(
        r#"
        fn pick<T>(first: bool, x: T, y: T) -> T { if first { x } else { y } }
        fn copied<T: Copy>(x: T) -> T { x }
        fn main() -> u32 { copied(pick(true, 42, 7)) }
    "#,
    );
    proverb_core::check_program(&core.program).unwrap();
    let printed = serde_json::to_string(&core.program).unwrap();
    assert!(
        printed.contains("Drop"),
        "implicit Discard must become checked core operations"
    );
}

#[test]
fn discard_is_not_inserted_early_to_repair_a_continuing_join() {
    let core = elaborate(
        r#"
        fn consume<T>(x: T) { }
        fn observe() { assert(true); }
        fn bad<T>(first: bool, x: T) {
            if first { consume(x); }
            observe();
        }
    "#,
    );
    assert!(
        proverb_core::check_program(&core.program).is_err(),
        "a nonplain whole/moved continuing join must remain rejected"
    );
}

#[test]
fn destructured_generic_values_drop_their_retained_fields() {
    let core = elaborate(
        r#"
        struct Wrap<T> { value: T }
        fn unpack<T: Copy>(w: Wrap<T>) -> T { let Wrap { value } = w; value }
        fn main() -> u32 { unpack(Wrap { value: 42 }) }
    "#,
    );
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn explicit_function_and_method_type_arguments_are_retained() {
    let core = elaborate(
        r#"
        struct Holder<T: ?Discard> { value: T }
        impl<T: ?Discard> Holder<T> {
            fn choose<U: ?Discard>(&self, value: U) -> U { value }
        }
        fn identity<T: ?Discard>(x: T) -> T { x }
        fn main() -> u32 { let holder = Holder { value: true }; identity<u32>(holder.choose<u32>(42)) }
    "#,
    );
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn generic_enum_match_cleans_only_the_selected_payload_and_fallback() {
    let core = elaborate(
        r#"
        enum Choice<T> { Empty, Value(T) }
        fn choose<T>(x: Choice<T>, fallback: T) -> T {
            match x { Choice::Empty => fallback, Choice::Value(value) => value }
        }
        fn ignore<T>(x: Choice<T>) { match x { Choice::Empty => (), Choice::Value(_) => () } }
        fn take_or<T>(x: Choice<T>, fallback: T) -> T {
            match x { Choice::Value(value) => value, _ => fallback }
        }
        fn main() -> u32 { ignore(Choice::Value(true)); choose(Choice::Value(42), take_or(Choice::Empty, 7)) }
    "#,
    );
    proverb_core::check_program(&core.program).unwrap_or_else(|e| {
        panic!(
            "{e}\n{}",
            serde_json::to_string_pretty(&core.program).unwrap()
        )
    });
}

#[test]
fn generic_loop_exits_retain_their_ownership_state() {
    let core = elaborate(
        r#"
        fn consume<T>(x: T) { }
        fn once<T>(x: T, extra: T) -> T { loop { consume(extra); break; } x }
        fn once_nested<T>(first: bool, x: T, y: T) -> T {
            loop { if first { return x; } else { consume(y); break; } }
            x
        }
        fn main() -> u32 { once(once_nested(false, 42, 7), 8) }
    "#,
    );
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn nested_terminal_branches_keep_cleanup_on_return_edges() {
    let core = elaborate(
        r#"
        enum Choice<T> { Empty, Value(T) }
        fn pick3<T>(a: bool, b: bool, x: T, y: T, z: T) -> T {
            if a { x } else { if b { y } else { z } }
        }
        fn nested<T>(a: bool, x: Choice<T>, y: T, z: T) -> T {
            if a { { match x { Choice::Empty => y, Choice::Value(value) => value } } } else { z }
        }
        fn main() -> u32 { nested(true, Choice::Empty, pick3(false, false, 7, 8, 42), 0) }
    "#,
    );
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn source_trait_evidence_reaches_core_members_and_dispatch() {
    let core = elaborate(
        r#"
        trait Value { fn get(&self) -> u32; }
        struct Number { value: u32 }
        impl Value for Number { fn get(&self) -> u32 { self.value } }
        fn read_value<T: Value>(x: &T) -> u32 { x.get() }
        fn main() -> u32 { let x = Number { value: 42 }; read_value(&x) }
    "#,
    );
    assert_eq!(core.program.generics.traits.len(), 1);
    assert_eq!(core.program.generics.impls.len(), 1);
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn trait_contracts_are_checked_even_for_unused_implementations() {
    let bad = elaborate(
        r#"
        trait Value { fn get(&self) -> (r: u32) gives(@(r === 42)); }
        struct Number { }
        impl Value for Number { fn get(&self) -> (r: u32) gives(@(r === 43)) { 43 } }
        fn main() { }
    "#,
    );
    assert!(
        proverb_core::check_program(&bad.program).is_err(),
        "an unused implementation cannot replace the trait's contract"
    );
    let good = elaborate(
        r#"
        trait Value { fn get(&self) -> (r: u32) gives(@(r === 42)); }
        struct Number { }
        impl Value for Number { fn get(&self) -> (answer: u32) gives(@(answer === 42)) { 42 } }
        fn read_value<T: Value>(x: &T) -> (r: u32) gives(@(r === 42)) { x.get() }
        fn main() -> u32 { let value = Number { }; read_value(&value) }
    "#,
    );
    proverb_core::check_program(&good.program).unwrap();
}

#[test]
fn checked_default_and_member_type_parameters_reach_core() {
    let core = elaborate(
        r#"
        trait Keeper {
            fn keep<U: ?Discard>(&self, value: U) -> U { value }
        }
        struct Number { }
        impl Keeper for Number { }
        fn keep_with<T: Keeper, U: ?Discard>(owner: &T, value: U) -> U { owner.keep<U>(value) }
        fn main() -> u32 { let n = Number { }; n.keep<u32>(keep_with(&n, 42)) }
    "#,
    );
    proverb_core::check_program(&core.program).unwrap();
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
fn qualification_selects_trait_arguments_and_keeps_the_public_contract() {
    let core = elaborate(
        r#"
        trait Family<A> { fn keep(&self, value: A) -> (r: A) gives(@(r === value)) { value } }
        struct Number { }
        impl Family<u32> for Number { }
        impl Family<bool> for Number { }
        fn select<T: Family<u32> + Family<bool>>(n: &T) -> u32 {
            <T as Family<u32>>::keep(&n, 42)
        }
        fn main() -> u32 {
            let n = Number { };
            <Number as Family<bool>>::keep(&n, true);
            <Number as Family<u32>>::keep(&n, select(&n))
        }
    "#,
    );
    proverb_core::check_program(&core.program).unwrap();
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
fn short_associated_paths_keep_the_unique_declared_application() {
    let core = elaborate(
        r#"
        trait Family<A> {
            type Out;
            fn bare(value: Out) -> Out { value }
            fn own(value: Self::Out) -> <Self as Family<A>>::Out { value }
        }
        fn same<T: Family<u32>>(value: T::Out) -> <T as Family<u32>>::Out { value }
        fn main() { }
    "#,
    );
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn arguments_on_associated_paths_are_not_silently_erased() {
    for source in [
        "trait Family { type Out; } fn bad<T: Family>(x: T::Out(7)) -> T::Out(8) { x }",
        "trait Family { type Out; } fn bad<T: Family>(x: T<u32>::Out) -> T::Out { x }",
        "trait Family { type Out; fn bad(x: Self<u32>::Out) -> Self::Out { x } }",
    ] {
        let resolved = resolve(PackageSource::from_example(source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = proverb_types::check_with_locals(&resolved, 1);
        let core = proverb_elab::elaborate(&resolved, &checked, 1);
        assert!(
            !core.diags.is_empty(),
            "arguments disappeared from: {source}"
        );
        assert!(core.render(&resolved).contains("P0300"));
    }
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

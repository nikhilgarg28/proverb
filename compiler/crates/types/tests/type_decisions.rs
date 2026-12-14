use proverb_resolve::{PackageSource, resolve};
use proverb_target::{PointerWidth, Target};
use proverb_types::{check, check_for_target};
fn errors(text: &str) -> String {
    let r = resolve(PackageSource::from_example(text));
    assert_eq!(r.errors(), 0, "{}", r.render());
    check(&r, 1).render(&r)
}
#[test]
fn components_and_declaration_identity_control_comparisons() {
    assert!(errors("fn f(a: [bool; 0], b: [bool; 0]) -> bool { a < b }").is_empty());
    assert!(
        errors("struct NoEq {} fn f(a: [NoEq; 0], b: [NoEq; 0]) -> bool { a == b }")
            .contains("P0206")
    );
    assert!(
        errors("struct NoEq {} fn f() -> bool { let a: Option<NoEq> = None; a == a }")
            .contains("P0206")
    );
    assert!(errors("fn f(a: Option<bool>, b: Option<bool>) -> bool { a < b }").is_empty());
    assert!(errors("trait PartialEq {} struct S {} impl PartialEq for S {} fn f(a: S, b: S) -> bool { a == b }").contains("P0206"));
    let source = "use std::cmp::PartialEq as Equal;
        use std::logical::{ModelOf, PartialEquiv};
        struct S {}
        impl PartialEquiv for ModelOf<S> {
            logic fn equiv(a: Self, b: Self) -> Prop { true }
        }
        impl Equal for S { fn eq(&self, other: &Self) -> bool { true } }
        fn f(a: S, b: S) -> bool { a == b }";
    assert!(errors(source).is_empty());
}
#[test]
fn pointer_width_changes_bounds_without_changing_type_identity() {
    let r = resolve(PackageSource::from_example(
        "fn u() -> usize { 4294967296usize } fn i() -> isize { -2147483649isize } fn z() -> usize { -0usize }",
    ));
    for (width, expected) in [(PointerWidth::W32, 3), (PointerWidth::W64, 1)] {
        let t = Target {
            pointer_width: width,
            ..Target::host()
        };
        let c = check_for_target(&r, 1, true, t);
        assert_eq!(c.errors(), expected, "{}", c.render(&r));
    }
}

#[test]
fn integer_methods_use_declared_signatures() {
    assert!(errors("fn f() -> u16 { u16::from_le_bytes([1u8, 2u8]) }").is_empty());
    assert!(errors("fn f() -> u16 { u16::from_le_bytes([1u8, 2u8, 3u8, 4u8]) }").contains("P0200"));
    assert!(errors("fn f() -> i16 { u16::from_le_bytes([1u8, 2u8]) }").contains("P0200"));
    assert!(errors("trait Halve { fn halve(self) -> Self; } impl Halve for u32 { fn halve(self) -> u32 { self / 2u32 } } fn quarter(n: u32) -> u32 { n.halve().halve() }").is_empty());
    assert!(errors("fn f(x: u8) -> Option<u8> { x.checked_shl(8u32) }").is_empty());
    assert!(errors("fn f(x: i8) -> u32 { x.leading_zeros() }").is_empty());
    assert!(errors("fn f(x: u8) -> u8 { x.saturating_shl(1u32) }").contains("P0203"));
    assert!(errors("fn f(x: u8) -> u8 { x.saturating_shr(1u32) }").contains("P0203"));
    assert!(errors("fn f(x: u8) -> u8 { x.wrapping_shl(1u8) }").contains("P0200"));
    assert!(errors("fn f(x: u8) -> u8 { x.leading_zeros() }").contains("P0200"));
}

#[test]
fn operators_retain_only_their_selected_dictionaries() {
    let source = "use std::cmp::PartialEq as Equal;
        use std::logical::{ModelOf, PartialEquiv};
        impl<T> PartialEquiv for ModelOf<Inner<T>> { logic fn equiv(a: Self, b: Self) -> Prop { true } }
        impl<T> PartialEquiv for ModelOf<Outer<T>> { logic fn equiv(a: Self, b: Self) -> Prop { true } }
        trait Eligible {}
        struct Yes {} struct Other {} struct No {}
        impl Eligible for Yes {} impl Eligible for Other {}
        struct Inner<T> { value: T }
        impl<T: Eligible> Equal for Inner<T> { fn eq(&self, other: &Self) -> bool { true } }
        struct Outer<T> { value: T }
        impl<T: Equal> Equal for Outer<T> { fn eq(&self, other: &Self) -> bool { true } }
        fn compare(a: Outer<Inner<Yes>>, b: Outer<Inner<Yes>>) -> bool { a == b && a != b }
        fn unavailable(a: (Outer<Inner<Yes>>, No), b: (Outer<Inner<Yes>>, No)) -> bool { a == b }";
    let resolved = resolve(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let typed = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(typed.errors(), 1, "{}", typed.render(&resolved));
    let checked_body = |function: &str| {
        let index = typed
            .sigs
            .fns
            .iter()
            .position(|f| f.name == function)
            .unwrap();
        typed.bodies[index].as_ref().unwrap()
    };
    let selected = |function: &str| {
        let body = checked_body(function);
        body.implementations
            .iter()
            .map(|id| {
                let implementation = &typed.sigs.impls[id.0 as usize];
                let proverb_types::Kind::Adt(id, _) =
                    typed.sigs.interner.global_kind(implementation.self_ty)
                else {
                    panic!("expected a nominal dictionary")
                };
                resolved.world.item(id).name.as_str()
            })
            .collect::<Vec<_>>()
    };
    let mut witnesses = selected("compare");
    witnesses.sort_unstable();
    assert_eq!(witnesses, ["Inner", "Outer", "Yes"]);
    assert!(selected("unavailable").is_empty());
    let calls = &checked_body("compare").calls;
    assert_eq!(calls.len(), 2);
    for call in calls.values() {
        let method = &typed.sigs.fns[call.function.0 as usize];
        assert_eq!(method.name, "eq");
        assert!(
            method
                .trait_owner
                .is_some_and(|id| resolved.world.is_std_item(id, "cmp", "PartialEq"))
        );
    }
    assert!(checked_body("unavailable").calls.is_empty());
}

#[test]
fn nested_exhaustiveness_keeps_sibling_constraints_together() {
    let source = "enum Side { Left, Right } enum Pair<T> { Both(T, T) }
        enum Boxed { Wrap(Pair<Side>) }
        fn f(x: Boxed) -> bool { match x {
            Boxed::Wrap(Pair::Both(Side::Left, _)) => true,
            Boxed::Wrap(Pair::Both(Side::Right, Side::Left)) => false,
            Boxed::Wrap(Pair::Both(Side::Right, Side::Right)) => true,
        } }";
    assert!(errors(source).is_empty(), "{}", errors(source));
    for replacement in ["if false => true", "if true => true"] {
        let incomplete = source.replace(
            "Side::Right)) => true",
            &format!("Side::Right)) {replacement}"),
        );
        assert!(
            errors(&incomplete).contains("P0214"),
            "{}",
            errors(&incomplete)
        );
    }
}

#[test]
fn boolean_payload_coverage_matches_each_subset_of_the_product() {
    let values = [(false, false), (false, true), (true, false), (true, true)];
    for mask in 1..16 {
        let mut source =
            String::from("enum Flags { Pair(bool, bool) } fn f(x: Flags) -> bool { match x {");
        for (i, (a, b)) in values.iter().enumerate() {
            if mask & (1 << i) != 0 {
                source.push_str(&format!("Flags::Pair({a}, {b}) => true,"));
            }
        }
        source.push_str("} }");
        let diagnostics = errors(&source);
        if mask == 15 {
            assert!(diagnostics.is_empty(), "{diagnostics}");
        } else {
            assert!(diagnostics.contains("P0214"), "{source}: {diagnostics}");
        }
    }
}

#[test]
fn logical_comparisons_require_evidence_with_and_without_retained_bodies() {
    let source = r#"
        use std::logical::{ModelOf, PartialEquiv};
        #[derive(Logical, Copy)]
        enum Flag { On, Off }
        logic fn equal(a: Flag, b: Flag) -> Prop { a == b }
        logic fn different(a: Flag, b: Flag) -> Prop { a != b }
        logic fn exact(a: Flag, b: Flag) -> Prop { a === b }
        logic fn bounded<T: Logical + Copy + PartialEquiv>(a: T, b: T) -> Prop { a == b }
        logic fn models<T: PartialEq>(a: ModelOf<T>, b: ModelOf<T>) -> Prop { a == b }
    "#;
    let resolved = resolve(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    for locals in [false, true] {
        let checked = check_for_target(&resolved, 1, locals, Target::host());
        let diagnostics = checked.render(&resolved);
        assert_eq!(checked.errors(), 2, "{diagnostics}");
        assert_eq!(
            diagnostics.matches("missing `Flag: PartialEquiv`").count(),
            2,
            "{diagnostics}"
        );
    }
}

#[test]
fn comparison_derives() {
    let source = r#"
        use std::logical::{PartialEquiv, Equiv, ExactEquiv, ModelOf};
        #[derive(Logical, Copy, PartialEquiv, Equiv, ExactEquiv)]
        struct Point { x: Nat, y: Nat }
        #[derive(Logical, Copy, PartialEquiv, Equiv, ExactEquiv)]
        enum Choice { Empty, Pair(Nat, Nat) }
        #[derive(Model, PartialEq, Eq)]
        #[model(derive(PartialEquiv, Equiv, ExactEquiv))]
        struct Record { id: u32, flag: bool }
        #[derive(Model, PartialEq, Eq)]
        #[model(derive(PartialEquiv, Equiv))]
        enum Maybe { Empty, Value(u32) }
        #[derive(Model, PartialEq, Eq)]
        #[model(derive(PartialEquiv, Equiv))]
        struct Wrap<T> { x: T }
        #[derive(Model(derive(PartialEquiv, Equiv)))]
        struct Tagged { tag: u32 }
        logic fn tags(a:ModelOf<Tagged>,b:ModelOf<Tagged>)->Prop {a == b}
        logic fn points(a: Point,b: Point) -> Prop { a == b }
        logic fn choices(a: Choice,b: Choice) -> Prop { a != b }
        logic fn records(a: ModelOf<Record>,b: ModelOf<Record>) -> Prop { a == b }
        logic fn generic<T: Logical + Copy + ExactEquiv>(a:T, b:T)->Prop { a == b }
        fn records_eq(a: Record, b: Record) -> bool { a == b }
        fn maybe(a: Maybe, b: Maybe) -> bool { a == b }
        fn wrap(a: Wrap<u32>, b: Wrap<u32>) -> bool { a == b }
    "#;
    let d = errors(source);
    assert!(d.is_empty(), "{d}");
}

#[test]
fn comparison_laws_require_evidence() {
    let cases = [
        (
            "struct Bare { value: u32 } logic fn compare(a: ModelOf<Bare>, b: ModelOf<Bare>) -> Prop { a == b }",
            "PartialEquiv",
        ),
        (
            "struct Bare {} impl PartialEq for Bare { fn eq(&self, other: &Self) -> bool { true } }",
            "PartialEquiv",
        ),
        (
            "#[derive(Model, PartialEq, Eq)] #[model(derive(PartialEquiv))] struct Bare { flag: bool }",
            "Equiv",
        ),
        (
            "#[derive(Logical, Copy)] enum Bare { A, B } impl Equiv for Bare {}",
            "PartialEquiv",
        ),
        (
            "#[derive(Logical, Copy, PartialEquiv)] enum Bare { A, B } impl ExactEquiv for Bare {}",
            "Equiv",
        ),
        (
            "#[derive(Logical, Copy)] enum Bare { A, B } #[derive(Logical, Copy, PartialEquiv)] struct Outer { inner: Bare }",
            "PartialEquiv",
        ),
        (
            "#[derive(Logical, Copy, PartialEquiv, Equiv)] enum Bare { A, B } #[derive(Logical, Copy, PartialEquiv, Equiv, ExactEquiv)] struct Outer { inner: Bare }",
            "every compared component needs `ExactEquiv`",
        ),
        (
            "#[derive(Logical, Copy)] enum Bare { A, B } impl PartialEquiv for Bare { logic fn equiv(a: Self, b: Self) -> Prop { 0 !== 0 } } impl Equiv for Bare {}",
            "reflexive",
        ),
    ];
    for (case, message) in cases {
        let d = errors(&format!(
            "use std::logical::{{PartialEquiv, Equiv, ExactEquiv, ModelOf}}; {case}"
        ));
        assert!(d.contains("P0225") && d.contains(message), "{case}: {d}");
    }
    let bad = include_str!("../../../../litmus/gen-std/exact-key.reject.prvb");
    let asymmetric = bad
        .split("impl Equiv")
        .next()
        .unwrap()
        .replace("a.key === b.key", "a.key < b.key");
    let d = errors(&asymmetric);
    assert!(d.contains("symmetry and transitivity"), "{d}");
    let d = errors(bad);
    assert!(d.contains("equivalence must imply sameness"), "{d}");
    let d = errors(&bad.replace("a.key === b.key", "a === b"));
    assert!(d.is_empty(), "{d}");
    let d = errors(include_str!(
        "../../../../litmus/gen-std/exact-point.accept.prvb"
    ));
    assert!(d.is_empty(), "{d}");
}

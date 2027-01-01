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
        errors("struct NoEq {} fn f(a: [NoEq; 0], b: [NoEq; 0]) -> bool { a == *b }")
            .contains("P0206")
    );
    assert!(
        errors("struct NoEq {} fn f() -> bool { let a: Option<NoEq> = None; a == a }")
            .contains("P0206")
    );
    assert!(errors("fn f(a: Option<bool>, b: Option<bool>) -> bool { a < b }").is_empty());
    assert!(errors("trait PartialEq {} struct S {} impl PartialEq for S {} fn f(a: S, b: S) -> bool { a == *b }").contains("P0206"));
    let source = "use std::cmp::PartialEq as Equal;
        use std::logical::{ModelOf, PartialEquiv};
        use std::proof::Goal;
        struct S {}
        impl PartialEquiv for ModelOf<S> {
            logic fn equiv(a: Self, b: Self) -> Prop { true } logic fn symm(a: Self, b: Self, h: @(a == b)) -> @(b == a) { prove!(_) by |g: Goal| g.open(names!(<Self as PartialEquiv>::equiv)).check() } logic fn trans(a: Self, b: Self, c: Self, h1: @(a == b), h2: @(b == c)) -> @(a == c) { prove!(_) by |g: Goal| g.open(names!(<Self as PartialEquiv>::equiv)).check() }
        }
        impl Equal for S { fn eq(&self, other: &Self) -> bool { true } }
        fn f(a: S, b: S) -> bool { a == *b }";
    assert!(errors(source).is_empty());
}
#[test]
fn pointer_width_changes_bounds_without_changing_type_identity() {
    let r = resolve(PackageSource::from_example(
        "fn u() -> usize { 4294967296usize } fn i() -> isize { -2147483649isize } fn z() -> usize { -0usize }",
    ));
    for (width, expected) in [(PointerWidth::W32, 3), (PointerWidth::W64, 1)] {
        let t = Target::new(width, Target::host().endian);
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

/// `std::integers` gives each slice of integers a `count` of its own; a call
/// takes the one for its receiver's elements (`mod.method.clash`).
#[test]
fn slice_methods_are_found_by_their_element() {
    assert!(errors("fn f(xs: &[u16]) -> usize { xs.count(7u16) }").is_empty());
    assert!(errors("fn f(xs: &[i64]) -> usize { xs.count(-7i64) }").is_empty());
    assert!(errors("fn f() -> usize { [7i8, 7][..].count(7) }").is_empty());
    assert!(errors("fn f(xs: &[u16]) -> usize { xs.count(7u8) }").contains("P0200"));
    assert!(errors("fn f(xs: &[bool]) -> usize { xs.count(true) }").contains("P0203"));
    assert!(errors("fn f(xs: &[u32]) -> u64 { xs.wrapping_sum() }").contains("P0203"));
}

#[test]
fn operators_retain_only_their_selected_dictionaries() {
    let source = "use std::cmp::PartialEq as Equal;
        use std::logical::{ModelOf, PartialEquiv};
        use std::proof::Goal;
        impl<T> PartialEquiv for ModelOf<Inner<T>> { logic fn equiv(a: Self, b: Self) -> Prop { true } logic fn symm(a: Self, b: Self, h: @(a == b)) -> @(b == a) { prove!(_) by |g: Goal| g.open(names!(<Self as PartialEquiv>::equiv)).check() } logic fn trans(a: Self, b: Self, c: Self, h1: @(a == b), h2: @(b == c)) -> @(a == c) { prove!(_) by |g: Goal| g.open(names!(<Self as PartialEquiv>::equiv)).check() } }
        impl<T> PartialEquiv for ModelOf<Outer<T>> { logic fn equiv(a: Self, b: Self) -> Prop { true } logic fn symm(a: Self, b: Self, h: @(a == b)) -> @(b == a) { prove!(_) by |g: Goal| g.open(names!(<Self as PartialEquiv>::equiv)).check() } logic fn trans(a: Self, b: Self, c: Self, h1: @(a == b), h2: @(b == c)) -> @(a == c) { prove!(_) by |g: Goal| g.open(names!(<Self as PartialEquiv>::equiv)).check() } }
        trait Eligible {}
        struct Yes {} struct Other {} struct No {}
        impl Eligible for Yes {} impl Eligible for Other {}
        struct Inner<T> { value: T }
        impl<T: Eligible> Equal for Inner<T> { fn eq(&self, other: &Self) -> bool { true } }
        struct Outer<T> { value: T }
        impl<T: Equal> Equal for Outer<T> { fn eq(&self, other: &Self) -> bool { true } }
        fn compare(a: Outer<Inner<Yes>>, b: Outer<Inner<Yes>>) -> bool { a == b && a != b }
        fn unavailable(a: (Outer<Inner<Yes>>, No), b: (Outer<Inner<Yes>>, No)) -> bool { a == *b }";
    let resolved = resolve(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let typed = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(typed.errors(), 1, "{}", typed.render(&resolved));
    let checked_body = |function: &str| {
        let index = typed
            .sigs
            .fns
            .iter()
            .position(|f| {
                f.name == function && resolved.world.file(f.file).path == "example/main.prvb"
            })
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
                .is_some_and(|id| resolved.world.is_lang(id, "cmp.partial_eq"))
        );
    }
    assert!(checked_body("unavailable").calls.is_empty());
}

#[test]
fn comparison_evidence_preserves_the_callers_payload_bound() {
    let source = "
        fn same<T: PartialEq>(a: &Option<T>, b: &Option<T>) -> bool { *a == *b }
        fn different<T: Eq>(a: &Option<T>, b: &Option<T>) -> bool { *a != *b }
        fn direct<T: PartialEq>(a: &Option<T>, b: &Option<T>) -> bool { a.eq(&b) }
        fn pair<T: PartialEq>(a: &(T,T), b: &(T,T)) -> bool { *a == *b }
        fn result<T: PartialEq>(a: &Result<T,T>, b: &Result<T,T>) -> bool { *a == *b }";
    let resolved = resolve(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let typed = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(typed.errors(), 0, "{}", typed.render(&resolved));
    let trees = proverb_types::typed_out::emit_all(&resolved, &typed);
    assert_eq!(trees.len(), 5);
    for (file, tree) in trees {
        let declaration = tree.unwrap();
        let name = declaration.path_of(declaration.path);
        let index = typed
            .sigs
            .fns
            .iter()
            .position(|f| f.file.0 == file && name == format!("example::{}", f.name))
            .unwrap();
        let body = typed.bodies[index].as_ref().unwrap();
        assert_eq!(body.calls.len(), 1, "{name}");
        assert_eq!(body.implementations.len(), 1, "{name}");
    }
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
        use std::logical::{PartialEquiv, Equiv, ModelOf};
        #[derive(Logical, Copy, PartialEquiv, Equiv)]
        struct Point { x: Nat, y: Nat }
        #[derive(Logical, Copy, PartialEquiv, Equiv)]
        enum Choice { Empty, Pair(Nat, Nat) }
        #[derive(Model, PartialEq, Eq)]
        #[model(derive(PartialEquiv, Equiv))]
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
        logic fn generic<T: Logical + Copy + Equiv>(a:T, b:T)->Prop { a == b }
        fn records_eq(a: Record, b: Record) -> bool { a == *b }
        fn maybe(a: Maybe, b: Maybe) -> bool { a == *b }
        fn wrap(a: Wrap<u32>, b: Wrap<u32>) -> bool { a == *b }
    "#;
    let resolved = resolve(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = check_for_target(&resolved, 1, true, Target::host());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let trees = proverb_types::typed_out::emit_all(&resolved, &checked);
    assert!(!trees.is_empty());
    for (_, tree) in trees {
        tree.expect("the source declarations and generated impls must reach elaboration");
    }
}

#[test]
fn comparison_laws_require_evidence() {
    let cases = [
        (
            "struct Bare { value: u32 } logic fn compare(a: ModelOf<Bare>, b: ModelOf<Bare>) -> Prop { a == b }",
            "P0206",
            "PartialEquiv",
        ),
        (
            "struct Bare {} impl PartialEq for Bare { fn eq(&self, other: &Self) -> bool { true } }",
            "P0225",
            "PartialEquiv",
        ),
        (
            "#[derive(Model, PartialEq, Eq)] #[model(derive(PartialEquiv))] struct Bare { flag: bool }",
            "P0225",
            "Equiv",
        ),
        (
            "#[derive(Logical, Copy)] enum Bare { A, B } impl Equiv for Bare {}",
            "P0225",
            "PartialEquiv",
        ),
        (
            "#[derive(Logical, Copy)] enum Bare { A, B } #[derive(Logical, Copy, PartialEquiv)] struct Outer { inner: Bare }",
            "P0206",
            "PartialEquiv",
        ),
        (
            "#[derive(Logical, Copy)] enum Bare { A, B } impl PartialEquiv for Bare { logic fn equiv(a: Self, b: Self) -> Prop { 0 !== 0 } } impl Equiv for Bare {}",
            "P0225",
            "missing `symm`, `trans`",
        ),
        (
            "#[derive(Logical, Copy, PartialEquiv)] enum Bare { A, B } impl Equiv for Bare {}",
            "P0225",
            "missing `refl`",
        ),
    ];
    for (case, code, message) in cases {
        let d = errors(&format!(
            "use std::logical::{{PartialEquiv, Equiv, ModelOf}}; {case}"
        ));
        assert!(d.contains(code) && d.contains(message), "{case}: {d}");
    }
    let d = errors(
        r#"
        use std::logical::PartialEquiv;
        #[derive(Logical, Copy)] struct Record { key: Nat, note: Nat }
        impl PartialEquiv for Record {
            logic fn equiv(a: Self, b: Self) -> Prop { a.key < b.key }
        }
    "#,
    );
    // the laws are members, proved where they are written
    // (`gen.std.logical.laws`); a relation without them is incomplete
    assert!(d.contains("missing `symm`, `trans`"), "{d}");
}

#[test]
fn comparison_derives_use_the_standard_model_bounds() {
    let source = r#"
        use std::logical::ModelOf;
        trait PartialEq {}
        trait Eq {}
        #[model(derive(PartialEquiv, Equiv))]
        struct Wrap<T> { value: T }
        logic fn compare(a: ModelOf<Wrap<u32>>, b: ModelOf<Wrap<u32>>) -> Prop { a == b }
    "#;
    let diagnostics = errors(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
}

#[test]
fn const_lengths_retain_their_own_parameter() {
    let src = "fn get<const N: usize, const M: usize>(xs: [u32; N], ys: [u32; M], i: usize, h: @(i < N)) -> u32 { xs[i] by h }";
    let resolved = resolve(PackageSource::from_example(src));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let trees = proverb_types::typed_out::emit_all(&resolved, &checked);
    assert_eq!(trees.len(), 1);
    let (_, tree) = trees.into_iter().next().unwrap();
    let tree = tree.unwrap();
    let proverb_typed::DeclKind::Fn(f) = &tree.kind else {
        panic!()
    };
    for (p, name) in f.params.iter().zip(["N", "M"]) {
        assert!(
            matches!(tree.ty(p.ty),proverb_typed::Ty::Array{len:proverb_typed::LenKey::Param(x),..} if x == name)
        );
    }
}

#[test]
fn comparison_uses_the_actual_library_impl_bounds() {
    use proverb_types::check_with_locals;
    // the equality trait and `Option` are declared in `foundation`
    // (RFC 0085); an empty `std` stands beside it
    let library = PackageSource {
        layout: proverb_resolve::package::Layout::Fixture(
            [
                ("marker/mod.prvb".into(), vec!["marker".into()]),
                ("cmp/cmp.prvb".into(), vec!["cmp".into()]),
                ("option/option.prvb".into(), vec!["option".into()]),
            ]
            .into(),
        ),
        name: "foundation".into(),
        standard: true,
        shown_under: String::new(),
        files: vec![
            ("marker/mod.prvb".into(), Default::default()),
            (
                "cmp/cmp.prvb".into(),
                r#"
                #[attr(Lang { item: "cmp.partial_eq" })]
                pub trait Same { fn eq(&self, other: &Self) -> bool; }
                pub trait Allowed {}
            "#
                .into(),
            ),
            (
                "option/option.prvb".into(),
                "
                use foundation::cmp::{Same, Allowed};
                pub enum Option<T> { Some(T), None }
                impl<T: Allowed> Same for Option<T> {
                    fn eq(&self, other: &Self) -> bool { true }
                }
            "
                .into(),
            ),
        ],
    };
    for (payload, allowed) in [("Token", true), ("bool", false)] {
        let mut sources = vec![
            PackageSource {
                layout: Default::default(),
                name: "std".into(),
                standard: true,
                shown_under: String::new(),
                files: vec![("marker/mod.prvb".into(), String::new().into())],
            },
            library.clone(),
        ];
        sources.extend(PackageSource::from_example(&format!(
            "use foundation::cmp::Allowed;
             use foundation::option::Option;
             struct Token {{}}
             impl Allowed for Token {{}}
             fn same(a: &Option<{payload}>, b: &Option<{payload}>) -> bool {{ a == b }}"
        )));
        let r = resolve(sources);
        assert_eq!(r.errors(), 0, "{}", r.render());
        for checked in [check(&r, 1), check_with_locals(&r, 1)] {
            let diagnostics = checked.render(&r);
            assert_eq!(checked.errors(), usize::from(!allowed), "{diagnostics}");
            if !allowed {
                assert!(diagnostics.contains("P0206"), "{diagnostics}");
                assert!(
                    diagnostics.contains("`Same` implementation"),
                    "{diagnostics}"
                );
            }
        }
    }
}

#[test]
fn logical_tuple_fields_check_literals_and_reject_wrong_types() {
    let decl = "use std::logical::Nat;
                #[derive(Logical, Copy)]
                struct Count(Nat);";
    for (value, valid) in [("42", true), ("true", false)] {
        let r = resolve(PackageSource::from_example(&format!(
            "{decl} logic fn build() -> Count {{ Count({value}) }}"
        )));
        assert_eq!(r.errors(), 0, "{}", r.render());
        for c in [check(&r, 1), proverb_types::check_with_locals(&r, 1)] {
            let diagnostics = c.render(&r);
            assert_eq!(c.errors(), usize::from(!valid), "{diagnostics}");
            if !valid {
                assert!(diagnostics.contains("P0200"), "{diagnostics}");
            }
        }
    }
}

#[test]
fn array_calls_infer_one_length_per_const_binder() {
    let decl = "fn pair<T, const N: usize>(a: &[T; N], b: &[T; N]) -> &[T; N] { a }";
    for call in ["pair(&a, &a)", "pair<u32, 2>(&a, &a)"] {
        let src = format!("{decl} fn take(a: &[u32; 2]) -> &[u32; 2] {{ {call} }}");
        let resolved = resolve(PackageSource::from_example(&src));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let trees = proverb_types::typed_out::emit_all(&resolved, &checked);
        assert_eq!(trees.len(), 2);
        for (_, tree) in trees {
            tree.unwrap();
        }
    }
    for (call, code) in [
        ("pair(&a, &b)", "P0200"),
        ("pair<u32, 3>(&a, &a)", "P0200"),
        ("pair<u32, -2>(&a, &a)", "P0207"),
        ("pair<u32, true>(&a, &a)", "P0200"),
    ] {
        let src = format!("{decl} fn bad(a: &[u32; 2], b: &[u32; 3]) {{ let _x = &{call}; }}");
        assert!(errors(&src).contains(code), "{src}");
    }
}

#[test]
fn array_call_lengths_keep_distinct_caller_binders() {
    let decl =
        "fn first<T, const N: usize, const M: usize>(a: &[T; N], b: &[T; M]) -> &[T; N] { a }";
    for call in ["first(&b, &a)", "first<u32, B, A>(&b, &a)"] {
        let src = format!(
            "{decl} fn take<const A: usize, const B: usize>(a: &[u32; A], b: &[u32; B]) -> &[u32; B] {{ {call} }}"
        );
        let r = resolve(PackageSource::from_example(&src));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let c = proverb_types::check_with_locals(&r, 1);
        assert_eq!(c.errors(), 0, "{}", c.render(&r));
        for (_, tree) in proverb_types::typed_out::emit_all(&r, &c) {
            tree.unwrap();
        }
        assert!(errors(&src.replace("-> &[u32; B]", "-> &[u32; A]")).contains("P0200"));
    }
}

#[test]
fn sequence_receivers_use_their_own_element_and_length() {
    let decl = "impl<T: ?Discard, const N: usize> [T; N] {
        fn identity(&self) -> &[T; N] { self }
    }
    impl<T: ?Discard> [T] {
        fn identity(&self) -> &[T] { self }
    }";
    for ty in ["[u32; 0]", "[u32; 2]", "[u32]"] {
        let src = format!("{decl} fn use_view(a: &{ty}) -> &{ty} {{ a.identity() }}");
        let r = resolve(PackageSource::from_example(&src));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let c = proverb_types::check_with_locals(&r, 1);
        assert_eq!(c.errors(), 0, "{}", c.render(&r));
        for (_, tree) in proverb_types::typed_out::emit_all(&r, &c) {
            tree.unwrap();
        }
    }
    for ty in ["[u32; 3]", "[bool; 2]", "[u32]"] {
        let src = format!("{decl} fn bad(a: &[u32; 2]) -> &{ty} {{ a.identity() }}");
        assert!(errors(&src).contains("P0200"), "{src}");
    }
}

/// `final!` in a proof that the function returns (`fn.contract.final`): the
/// proof alone, or a part of the result list. Inside another type its
/// holder could read it at any time, and a parameter has no exit value.
#[test]
fn an_exit_value_stands_only_in_a_proof_the_function_returns() {
    for result in [
        "@(final!(x) === 1)",
        "(old: u32, h: @(final!(x) === 1))",
        "(old: u32, @(final!(x) === 1))",
        "(u32, @(final!(x) === 1))",
    ] {
        let text = format!("fn f(x: &mut u32) -> {result};\n");
        let found = errors(&text);
        assert!(!found.contains("P0202"), "{result}: {found}");
    }
    for signature in [
        "x: &mut u32) -> (old: u32, o: (u32, @(final!(x) === 1)))",
        "x: &mut u32, h: @(final!(x) === 1)) -> u32",
        "x: &u32) -> (old: u32, h: @(final!(x) === 1))",
    ] {
        let found = errors(&format!("fn f({signature};\n"));
        assert!(found.contains("P0202"), "{signature}: {found}");
    }
}

/// A `let` may name what a block or every branch hands on
/// (`fn.contract.tail`), but not an entry that stays inside.
#[test]
fn a_let_names_only_the_entries_that_leave_a_block() {
    let header = "use std::perm::Abort;
        fn same(n: u32) -> (r: u32) gives(@(r === n)) { n }
        fn stamp(a: Abort) -> u32 gives(Abort) { 1 }
        fn look(a: &Abort) -> (r: &Abort) gives(@(1 < 2)) { a # (_) }
        fn g() -> u32 { 3 }
        fn f(c: bool, n: u32, a: Abort) { ";
    for (body, wanted) in [
        ("let _r # _b = stamp(a);", None),
        ("let _r # _b = { let _k = 3; stamp(a) };", None),
        ("let _r # _b = if c { stamp(a) } else { return };", None),
        ("let _r # _h = { let _k = g(); same(n) };", None),
        (
            "let _r # _b = if c { stamp(a) } else { 2 };",
            Some("the branches do not give the same"),
        ),
        (
            "let _r # _h = { let k = g(); same(k) };",
            Some("mentions `k`, which ends with the block"),
        ),
        (
            "let _r # _h = { look(&a) };",
            Some("does not leave the block"),
        ),
        (
            "let _r # _h = { same(n); };",
            Some("gives no proof or permission"),
        ),
    ] {
        let found = errors(&format!("{header}{body} }}"));
        match wanted {
            Some(wanted) => assert!(found.contains(wanted), "{body}: {found}"),
            None => assert!(!found.contains("P0201"), "{body}: {found}"),
        }
    }
}

#[test]
fn declaration_lengths_and_tags_use_the_target_pointer_width() {
    let r = resolve(PackageSource::from_example(
        "#[repr(C)] struct Big { a: [u8; 9223372036854775807], b: u32 }
         #[repr(usize)] enum Large { A = 4294967296 }
         #[repr(isize)] enum Small { A = -2147483649 }",
    ));
    assert_eq!(r.errors(), 0, "{}", r.render());
    for width in [PointerWidth::W32, PointerWidth::W64] {
        let t = Target::new(width, Target::host().endian);
        let c = check_for_target(&r, 2, true, t);
        let out = c.render(&r);
        if width == PointerWidth::W32 {
            assert_eq!(out.matches("P0207").count(), 1, "{out}");
            assert_eq!(out.matches("P0342").count(), 2, "{out}");
            assert_eq!(c.errors(), 3, "{out}");
        } else {
            assert_eq!(c.errors(), 0, "{out}");
        }
    }
}

#[test]
fn trait_const_slots_share_the_receivers_parameter_history() {
    let declarations = "struct Buf<const N:usize> { items:[u8;N] } trait Tag<T,const N:usize> {}";
    for head in [
        "impl Tag<u8,4> for u16 {}",
        "impl<const N:usize> Tag<u8,N> for Buf<N> {}",
        "impl<const N:usize> Tag<Buf<N>,N> for u16 {}",
        "impl<const N:usize,const M:usize> Tag<Buf<4>,M> for Buf<N> {}",
    ] {
        let diagnostics = errors(&format!("{declarations} {head}"));
        assert!(diagnostics.contains("P0295"), "{head}: {diagnostics}");
    }
    let head = "impl<const N:usize,const M:usize> Tag<u8,M> for Buf<N> {}";
    assert!(errors(&format!("{declarations} {head}")).is_empty());
}

#[test]
fn implementation_heads_admit_each_array_length_parameter_once() {
    let prefix = "trait Tag {} trait View<A> {} struct Boxed<T> { value: T }";
    for (head, rejected) in [
        ("impl Tag for [u16; 4]", true),
        ("impl<const N: usize> Tag for [u16; N]", false),
        ("impl<const N: usize> View<[u8; N]> for [u16; N]", true),
        (
            "impl<const N: usize, const M: usize> View<[u8; M]> for [u16; N]",
            false,
        ),
        ("impl Tag for Boxed<fn() -> u32 needs([u16; 4])>", true),
    ] {
        let report = errors(&format!("{prefix} {head} {{}}"));
        if rejected {
            assert!(report.contains("P0295"), "{head}: {report}");
            assert_eq!(report.matches("error[").count(), 1, "{report}");
        } else {
            assert!(report.is_empty(), "{head}: {report}");
        }
    }
}

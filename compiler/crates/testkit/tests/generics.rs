//! Generic source declarations must survive Chapter 13 elaboration and checking.
use proverb_core::chapter13 as c;
use proverb_target::Target;
use proverb_testkit::checked::with_program;

fn inspect(source: &str, check: impl FnOnce(&c::Program, &str)) {
    with_program(source, Target::host(), |p, main| {
        check(p.program(), main.strip_suffix("::main").unwrap())
    })
    .unwrap();
}

fn accepted(source: &str) {
    inspect(source, |_, _| ());
}

fn rejected(source: &str, reason: &str) {
    let err = with_program(source, Target::host(), |_, _| ()).unwrap_err();
    assert!(err.contains(reason), "{source}\n{err}");
}

fn signature<'a>(p: &'a c::Program, name: &str) -> &'a c::FnSig {
    &p.fns.iter().find(|(n, _)| n == name).unwrap().1
}

fn drops(p: &c::Program, name: &str) -> usize {
    let body = &p.bodies.iter().find(|(n, _)| n == name).unwrap().1;
    serde_json::to_string(body)
        .unwrap()
        .matches(proverb_elab::from_typed::DROP)
        .count()
}

#[test]
fn generic_source_retains_contracts_and_inferred_arguments_in_core() {
    inspect(
        r#"
        fn identity<T: ?Discard>(x: T) -> (r: T) gives(@(r === x)) { x }
        fn main() -> u32 { identity(37) }
    "#,
        |p, root| {
            let identity = signature(p, &format!("{root}::identity"));
            assert!(identity.type_params[0].maybe_linear);
            assert_eq!(identity.gives.len(), 1);
        },
    );
}

#[test]
fn a_generic_aggregate_is_checked_with_an_opaque_field_type() {
    inspect(
        r#"
        struct Wrap<T: ?Discard> { value: T }
        fn unwrap<T: ?Discard>(value: Wrap<T>) -> T { value.value }
        fn main() -> u32 { unwrap(Wrap { value: 42 }) }
    "#,
        |p, root| {
            let wrap = p
                .structs
                .iter()
                .find(|s| s.name == format!("{root}::Wrap"))
                .unwrap();
            assert!(wrap.type_params[0].maybe_linear);
        },
    );
}

#[test]
fn declared_copy_evidence_survives_elaboration() {
    inspect(
        r#"
        fn duplicate<T: Copy>(x: &T) -> T { x }
        fn main() -> u32 { let x = 12; duplicate(&x) }
    "#,
        |p, root| {
            assert!(signature(p, &format!("{root}::duplicate")).type_params[0].copy);
        },
    );
}

#[test]
fn generic_discard_is_explicit_on_each_branch_and_at_return() {
    inspect(
        r#"
        fn pick<T>(first: bool, x: T, y: T) -> T { if first { x } else { y } }
        fn copied<T: Copy>(x: T) -> T { x }
        fn main() -> u32 { copied(pick(true, 42, 7)) }
    "#,
        |p, root| {
            assert!(drops(p, &format!("{root}::pick")) >= 2);
        },
    );
}

#[test]
fn a_nonplain_local_is_dropped_only_on_the_path_that_retains_it() {
    // RFC 0074, values.open.join. Use a permission-free observer so a
    // missing Abort cannot mask the ownership outcome.
    let source = r#"
        fn consume<T>(x: T) { }
        fn observe() { }
        fn branch<T>(first: bool, x: T) {
            if first { consume(x); }
            observe();
        }
        fn main() { }
    "#;
    inspect(source, |p, root| {
        assert_eq!(drops(p, &format!("{root}::branch")), 1)
    });
    rejected(
        &source.replace("observe();", "observe(); consume(x);"),
        "not whole",
    );
}

#[test]
fn destructured_generic_values_drop_their_retained_fields() {
    accepted(
        r#"
        struct Wrap<T> { value: T }
        fn unpack<T: Copy>(w: Wrap<T>) -> T { let Wrap { value } = w; value }
        fn main() -> u32 { unpack(Wrap { value: 42 }) }
    "#,
    );
}

#[test]
fn explicit_function_and_method_type_arguments_are_retained() {
    accepted(
        r#"
        struct Holder<T: ?Discard> { value: T }
        impl<T: ?Discard> Holder<T> {
            fn choose<U: ?Discard>(&self, value: U) -> U { value }
        }
        fn identity<T: ?Discard>(x: T) -> T { x }
        fn main() -> u32 { let holder = Holder { value: true }; identity<u32>(holder.choose<u32>(42)) }
    "#,
    );
}

#[test]
fn generic_enum_match_cleans_only_the_selected_payload_and_fallback() {
    accepted(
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
}

#[test]
fn generic_loop_exits_retain_their_ownership_state() {
    accepted(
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
}

#[test]
fn nested_terminal_branches_keep_cleanup_on_return_edges() {
    accepted(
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
}

#[test]
fn source_trait_evidence_reaches_core_members_and_dispatch() {
    inspect(
        r#"
        trait Value { fn get(&self) -> u32; }
        struct Number { value: u32 }
        impl Value for Number { fn get(&self) -> u32 { self.value } }
        fn read_value<T: Value>(x: &T) -> u32 { x.get() }
        fn main() -> u32 { let x = Number { value: 42 }; read_value(&x) }
    "#,
        |p, root| {
            let name = format!("{root}::Value");
            assert!(p.traits.iter().any(|t| t.name == name));
            assert_eq!(p.impls.iter().filter(|i| i.r#trait == name).count(), 1);
        },
    );
}

#[test]
fn trait_contracts_are_checked_even_for_unused_implementations() {
    rejected(
        r#"
        trait Value { fn get(&self) -> (r: u32) gives(@(r === 42)); }
        struct Number { }
        impl Value for Number { fn get(&self) -> (r: u32) gives(@(r === 43)) { 43 } }
        fn main() { }
    "#,
        "the guarantee does not match the trait declaration",
    );
    accepted(
        r#"
        trait Value { fn get(&self) -> (r: u32) gives(@(r === 42)); }
        struct Number { }
        impl Value for Number { fn get(&self) -> (answer: u32) gives(@(answer === 42)) { 42 } }
        fn read_value<T: Value>(x: &T) -> (r: u32) gives(@(r === 42)) { x.get() }
        fn main() -> u32 { let value = Number { }; read_value(&value) }
    "#,
    );
}

#[test]
fn checked_default_and_member_type_parameters_reach_core() {
    accepted(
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
}

#[test]
fn qualification_selects_trait_arguments_and_keeps_the_public_contract() {
    accepted(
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
            let _ = <Number as Family<bool>>::keep(&n, true);
            <Number as Family<u32>>::keep(&n, select(&n))
        }
    "#,
    );
}

#[test]
fn short_associated_paths_keep_the_unique_declared_application() {
    accepted(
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
}

#[test]
fn standalone_logic_inherits_parameterized_supertraits() {
    use proverb_testkit::litmus;
    let source = r#"
        use std::logical::ModelOf;
        trait Read<I> {
            type Item;
            logic fn read(v: ModelOf<Self>, index: ModelOf<I>) -> ModelOf<Self::Item>;
        }
        trait Write<I>: Read<I> {}
        trait Access<I>: Write<I> {}
        logic fn observe<T: Access<I>, I>(v: ModelOf<T>, i: ModelOf<I>) -> ModelOf<T::Item> {
            T::read(v, i)
        }
        logic fn relay<T: Access<I>, I>(v: ModelOf<T>, i: ModelOf<I>) -> ModelOf<T::Item> {
            observe<T, I>(v, i)
        }
        fn main() -> u32 { 42 }
    "#;
    accepted(source);
    accepted(&source.replace("T::Item", "<T as Read<I>>::Item"));
    accepted(&source.replace("T: Access<I>", "T").replace(
        "ModelOf<T::Item> {",
        "ModelOf<T::Item> where T: Access<I> {",
    ));
    accepted(&source.replace("T: Access<I>", "T: Access<I> + Read<I>"));
    // A genuinely distinct application must not be merged with the inherited one.
    let ambiguous = source.replace("T: Access<I>", "T: Access<I> + Read<bool>");
    assert!(litmus::report(&ambiguous).all().any(|e| e.code == "P0219"));
}

#[test]
fn arguments_on_associated_paths_are_not_silently_erased() {
    for source in [
        "trait Family { type Out; } fn bad<T: Family>(x: T::Out(7)) -> T::Out(8) { x }",
        "trait Family { type Out; } fn bad<T: Family>(x: T<u32>::Out) -> T::Out { x }",
        "trait Family { type Out; fn bad(x: Self<u32>::Out) -> Self::Out { x } }",
    ] {
        // unsupported (P0300) at the written type; since M1-301 a
        // by-value parameter's type is read before its use, which names
        // the type itself
        let err = with_program(source, Target::host(), |_, _| ()).unwrap_err();
        assert!(
            err.contains("a type the compiler does not check") || err == "this type",
            "{source}\n{err}"
        );
    }
}

#[test]
fn associated_type_trait_requirements_are_preserved() {
    accepted(
        r#"
        trait Marker { }
        trait Family { type Out: Marker; }
        struct Number { }
        impl Marker for u32 { }
        impl Family for Number { type Out = u32; }
        fn main() { }
    "#,
    );
    rejected(
        r#"
        trait Marker { }
        trait Family { type Out: Marker; }
        struct Number { }
        impl Family for Number { type Out = u32; }
        fn main() { }
    "#,
        "P0225",
    );
}

#[test]
fn borrowed_alive_lookup_fixes_the_key_and_prefers_an_unnamed_match() {
    let source = r#"
        use std::lifetime::{Alive, Lifetime};
        fn touch<k: Lifetime>() needs(&Alive<k>) {}
        fn multiple<k: Lifetime>() needs(first: &Alive<k>, &Alive<k>, last: &Alive<k>) {
            touch<k>();
        }
        fn example(n: u32) {
            using<key> n.lend() as reference {
                multiple<key>();
            }
        }
    "#;
    for (requirements, index) in [
        ("first: &Alive<k>, &Alive<k>, last: &Alive<k>", 1),
        ("first: &Alive<k>, second: &Alive<k>, last: &Alive<k>", 2),
        ("&Alive<k>, &Alive<k>, last: &Alive<k>", 1),
    ] {
        let variant = source.replace("first: &Alive<k>, &Alive<k>, last: &Alive<k>", requirements);
        inspect(&variant, |p, root| {
            let name = format!("{root}::multiple");
            // `needs` entries are ordinary parameters (RFC 0080 D3), so
            // the lookup lends one of them as an ordinary argument.
            let selected = &signature(p, &name).params[index].0;
            let body = &p.bodies.iter().find(|(n, _)| n == &name).unwrap().1;
            let mut stmt = body;
            while let c::Stmt::Var { rest, .. } | c::Stmt::LetE { rest, .. } = stmt {
                stmt = rest;
            }
            let c::Stmt::Assign {
                r: c::RVal::Call { args, .. },
                ..
            } = stmt
            else {
                panic!("expected the call to touch, found {stmt:?}");
            };
            assert!(
                matches!(
                    args.as_slice(),
                    [c::Arg::Shr { p: c::Place::Loc { x } }] if x == selected
                ),
                "{args:?} should borrow {selected}"
            );
        });
    }
    let missing = source.replace("multiple<key>();", "multiple();");
    let report = proverb_testkit::litmus::report(&missing);
    assert_eq!(
        report.all().map(|d| d.code.as_str()).collect::<Vec<_>>(),
        ["P0321"]
    );
}

#[test]
fn a_reference_argument_determines_a_key_but_does_not_grant_permission() {
    let source = "use std::lifetime::{Alive, Lifetime, Ref};
        fn read<k: Lifetime>(r: Ref<k, u32>) -> u32 { r.get() }";
    let report = proverb_testkit::litmus::report(source);
    assert_eq!(
        report.all().map(|d| d.code.as_str()).collect::<Vec<_>>(),
        ["P0224"]
    );
    accepted(&source.replace("u32 { r.get()", "u32 needs(&Alive<k>) { r.get()"));
}

#[test]
fn an_expected_result_cannot_choose_the_lifetime_in_needs() {
    let source = r#"
        use std::lifetime::{Alive, Lifetime, Ref};
        fn keep<k: Lifetime>() -> Ref<k, u32> needs(&Alive<k>) { keep<k>() }
        fn caller<k: Lifetime>() -> Ref<k, u32> needs(&Alive<k>) { keep() }
    "#;
    rejected(source, "explicit argument for k");
    rejected(source, "P0201");
    accepted(&source.replace("{ keep() }", "{ keep<k>() }"));
}

#[test]
fn an_owned_permission_taken_on_every_path_is_no_longer_a_candidate() {
    let source = r#"
        use std::lifetime::{Alive, Lifetime};
        trait Sink { fn take<k: Lifetime>() needs(Alive<k>); }
        fn both<S: Sink, k: Lifetime>(choose: bool) needs(first: Alive<k>, last: Alive<k>) {
            if choose { <S as Sink>::take<k>(); } else { <S as Sink>::take<k>(); }
            <S as Sink>::take<k>();
        }
    "#;
    accepted(source);
    let missing = source.replace("first: Alive<k>, ", "");
    let report = proverb_testkit::litmus::report(&missing);
    assert_eq!(
        report.all().map(|d| d.code.as_str()).collect::<Vec<_>>(),
        ["P0224"]
    );
}

#[test]
fn returning_a_permission_requires_ownership_on_each_exit() {
    for definition in [
        "fn relay<k: Lifetime>(b: bool) -> u32 needs(own: Alive<k>) gives(Alive<k>) { if b { return 1; } 2 }",
        "#[attr(Erase)] fn relay<k: Lifetime>() needs(own: Alive<k>) gives(Alive<k>) {}",
    ] {
        let source = format!("use std::lifetime::{{Alive, Lifetime}};\n{definition}");
        accepted(&source);
        for invalid in [
            source.replace("own: Alive", "own: &Alive"),
            source.replace("gives(Alive<k>)", "gives(Alive<k>, Alive<k>)"),
        ] {
            let report = proverb_testkit::litmus::report(&invalid);
            assert_eq!(
                report.all().map(|d| d.code.as_str()).collect::<Vec<_>>(),
                ["P0224"],
                "{invalid}"
            );
        }
    }
}

#[test]
fn permissions_must_agree_only_on_paths_that_continue() {
    let source = r#"
        use std::lifetime::{Alive, Lifetime};
        trait Sink { fn take<k: Lifetime>() needs(Alive<k>); }
        fn branch<S: Sink, k: Lifetime>(b: bool) needs(Alive<k>) {
            if b { <S as Sink>::take<k>(); return; }
            <S as Sink>::take<k>();
        }
    "#;
    accepted(source);
    // P0322 retires with RFC 0080 (D23). An Alive left on one path only
    // would be dropped at the `if`'s join, and it is !Discard (P0311); a
    // later call finds no Alive available on every path (P0224).
    for (body, code) in [
        ("if b { <S as Sink>::take<k>(); }", "P0311"),
        ("while b { <S as Sink>::take<k>(); continue; }", "P0224"),
        (
            "loop { if b { break; } <S as Sink>::take<k>(); break; }",
            "P0224",
        ),
    ] {
        let variant = source.replace("if b { <S as Sink>::take<k>(); return; }", body);
        assert_ne!(variant, source);
        let report = proverb_testkit::litmus::report(&variant);
        assert_eq!(
            report.all().map(|d| d.code.as_str()).collect::<Vec<_>>(),
            [code],
            "{variant}"
        );
    }
}

#[test]
fn live_permissions_are_passed_through_nested_control_flow() {
    let source = r#"
        use std::lifetime::{Alive, Lifetime};
        fn read<k: Lifetime>() needs(&Alive<k>) {}
        fn preserve<k: Lifetime>(b: bool) needs(Alive<k>) gives(Alive<k>) {
            while b {
                if b { read<k>(); } else { read<k>(); }
                if b { continue; }
                break;
            }
            match b { true => read<k>(), false => read<k>() }
        }
    "#;
    accepted(source);
}

#[test]
fn a_permission_moved_through_a_step_keeps_its_index() {
    let source = r#"
        use std::lifetime::{Alive, Lifetime};
        #[attr(Erase)] fn relay<k: Lifetime>(own: Alive<k>) -> Alive<k> { own }
        fn example<k: Lifetime, j: Lifetime>() needs(own: Alive<k>) gives(Alive<k>) {
            let carried = relay(own);
        }
    "#;
    accepted(source);
    let wrong = source.replace("gives(Alive<k>)", "gives(Alive<j>)");
    let report = proverb_testkit::litmus::report(&wrong);
    assert_eq!(
        report.all().map(|d| d.code.as_str()).collect::<Vec<_>>(),
        ["P0224"]
    );
}

#[test]
fn steps_and_runtime_calls_transfer_named_and_unnamed_permissions() {
    let source = r#"
        use std::lifetime::{Alive, Lifetime};

        #[attr(Erase)] fn relay<k: Lifetime>() needs(own: Alive<k>) gives(Alive<k>) {}
        #[attr(Erase)] fn observe_mut<k: Lifetime>() needs(&mut Alive<k>) {}

        #[attr(Erase)] fn forward<k: Lifetime>() needs(own: Alive<k>) gives(Alive<k>) {
            let _ # mut returned = relay<k>() # (own);
            observe_mut<k>() # (&mut returned);
            relay<k>();
        }

        fn from_runtime<k: Lifetime>(value: u32) -> u32 needs(Alive<k>) gives(Alive<k>) {
            forward<k>();
            value
        }

        fn through_runtime<k: Lifetime>(value: u32) -> u32 needs(own: Alive<k>) gives(Alive<k>) {
            let result # (mut returned) = from_runtime<k>(value) # (own);
            observe_mut<k>() # (&mut returned);
            result
        }

        fn main() -> u32 { 42 }
    "#;
    accepted(source);
    let unnamed = source
        .replace("let _ # mut returned = relay<k>() # (own);", "relay<k>();")
        .replace("observe_mut<k>() # (&mut returned);", "observe_mut<k>();");
    accepted(&unnamed);
    let shared = source.replace(
        "fn through_runtime<k: Lifetime>(value: u32) -> u32 needs(own: Alive<k>)",
        "fn through_runtime<k: Lifetime>(value: u32) -> u32 needs(own: &Alive<k>)",
    );
    let report = proverb_testkit::litmus::report(&shared);
    assert!(report.all().any(|d| d.code == "P0224"));

    let stale = source.replace("&mut returned", "&mut own");
    let report = proverb_testkit::litmus::report(&stale);
    assert!(report.all().any(|d| d.code == "P0224"));

    // Owner decision 2026-12-16 (M1-137): an owned permission is lent by
    // `&mut` only if it is declared `mut`, in `needs` and after `#` as for
    // a `let`.
    let immutable = source.replace("# mut returned", "# returned");
    assert_ne!(immutable, source);
    let report = proverb_testkit::litmus::report(&immutable);
    assert!(
        report.all().any(|d| d.code == "P0224"
            && d.rendered.contains("not declared `mut`")
            && d.rendered.contains("mut returned")),
        "{immutable}"
    );
    let needs = source
        .replace(
            "#[attr(Erase)] fn forward<k: Lifetime>() needs(own: Alive<k>)",
            "#[attr(Erase)] fn forward<k: Lifetime>() needs(mut own: Alive<k>)",
        )
        .replace(
            "let _ # mut returned = relay<k>() # (own);\n            observe_mut<k>() # (&mut returned);",
            "observe_mut<k>() # (&mut own);",
        );
    assert!(needs.contains("needs(mut own") && needs.contains("# (&mut own)"));
    accepted(&needs);
    let report = proverb_testkit::litmus::report(&needs.replace("needs(mut own", "needs(own"));
    assert!(report.all().any(|d| d.code == "P0224"));
}

/// `types.class.copy.param`: an associated type that a bound fixes has the
/// class of the type it is fixed to, alone and as an argument.
#[test]
fn a_fixed_associated_type_is_copied_as_its_type_is() {
    let source = r#"
        trait Source { type Item; fn next(&mut self) -> Option<Self::Item>; }
        fn alone<S: Source<Item = u32>>(m: S::Item) -> (S::Item, u32) { (m, m) }
        fn dropped<S: Source<Item = u32>>(m: S::Item) { }
        fn once<S: Source<Item = u32>>(m: Option<S::Item>) -> Option<S::Item> { m }
        fn twice<S: Source<Item = u32>>(s: &mut S) -> (Option<u32>, Option<S::Item>) {
            let m = s.next();
            (m, m)
        }
        fn through<S: Source, T: Source<Item = S::Item>>(m: Option<T::Item>) -> Option<S::Item> { m }
        fn main() {}
    "#;
    accepted(source);
    let moved = |source: &str| {
        let report = proverb_testkit::litmus::report(source);
        assert!(report.all().any(|d| d.code == "P0310"), "{source}");
    };
    // the same uses, of a type that is moved
    moved(
        r#"
        struct Big { n: u32 }
        trait Source { type Item; }
        fn twice<S: Source<Item = Big>>(m: Option<S::Item>) -> (Option<Big>, Option<Big>) { (m, m) }
        fn main() {}
    "#,
    );
    // The outer option is moved, though both layers are declared `Copy`.
    moved(
        r#"
        fn twice<T>(m: Option<Option<T>>) -> (Option<Option<T>>, Option<Option<T>>) { (m, m) }
        fn main() {}
    "#,
    );
}

#[test]
fn a_generic_type_asks_for_what_its_parts_ask_for() {
    // through two declarations, and past a part whose class is not known
    let source = |bound: &str, last: &str| {
        format!(
            r#"
            struct Kept {{ n: u32 }}
            trait Source {{ type Item; }}
            #[derive(Copy)] struct Inner<S: Source, T> {{ a: S::Item, b: Option<T> }}
            #[derive(Copy)] struct Outer<S: Source, T> {{ a: Inner<S, u32>, b: (u32, T) }}
            fn twice<S: Source{bound}>(m: Outer<S, {last}>) -> (Outer<S, {last}>, Outer<S, {last}>) {{ (m, m) }}
            fn main() {{}}
        "#
        )
    };
    accepted(&source("<Item = u32>", "u64"));
    for (bound, last) in [
        ("", "u64"),
        ("<Item = Kept>", "u64"),
        ("<Item = u32>", "Kept"),
    ] {
        let report = proverb_testkit::litmus::report(&source(bound, last));
        assert!(report.all().any(|d| d.code == "P0310"), "{bound} {last}");
    }
}

#[test]
fn a_copy_type_that_contains_itself_is_reported() {
    for source in [
        "#[derive(Copy)] struct A { a: A } fn main() {}",
        "#[derive(Copy)] struct A<T> { a: Option<A<T>>, b: T } fn main() {}",
        "#[derive(Copy)] struct A<T> { a: B<T> } #[derive(Copy)] struct B<T> { b: A<T> } fn main() {}",
    ] {
        let report = proverb_testkit::litmus::report(source);
        assert!(report.all().any(|d| d.code == "P0248"), "{source}");
    }
}

#[test]
fn nested_copy_types_are_checked_once_each() {
    // walked field by field, the last type has 2^40 parts
    let mut source = "#[derive(Copy)] struct S0<T> { a: T }\n".to_string();
    for i in 1..=40 {
        let part = i - 1;
        source += &format!("#[derive(Copy)] struct S{i}<T> {{ a: S{part}<T>, b: S{part}<T> }}\n");
    }
    accepted(&(source + "fn main() {}"));
}

#[test]
fn explicit_permissions_are_reserved_before_implicit_lookup() {
    let source = r#"
        use std::lifetime::{Alive, Lifetime};
        trait Sink { fn pair<k: Lifetime>() needs(left: Alive<k>, right: Alive<k>); }
        fn both<S: Sink, k: Lifetime>() needs(first: Alive<k>, last: Alive<k>) {
            <S as Sink>::pair<k>() # {right: last};
        }
    "#;
    accepted(source);
    // Passing `last` twice moves it twice (P0310, RFC 0080 D23); `first`
    // is left out so that nothing else is wrong.
    let duplicate = source
        .replace(
            "needs(first: Alive<k>, last: Alive<k>)",
            "needs(last: Alive<k>)",
        )
        .replace("{right: last}", "(last, last)");
    assert!(duplicate.contains("needs(last: Alive<k>)"));
    let report = proverb_testkit::litmus::report(&duplicate);
    assert!(report.all().any(|d| d.code == "P0310"), "{duplicate}");
}

#[test]
fn an_accessor_reserves_its_permission_only_until_release() {
    let source = r#"
        use std::lifetime::{Alive, Lifetime, Ref};
        #[attr(Erase)] fn relay<k: Lifetime>() needs(Alive<k>) gives(Alive<k>) {}
        fn read<k: Lifetime>(r: Ref<k, u32>) -> u32 needs(Alive<k>) gives(Alive<k>) {
            let view = &r.deref();
            relay<k>();
            view
        }
    "#;
    // `view` holds the only Alive while `relay` needs it by value: a held
    // place is not available, so no eligible Alive is in scope and the
    // lookup fails (`fn.contract.find.choice`, RFC 0080).
    let report = proverb_testkit::litmus::report(source);
    assert_eq!(
        report.all().map(|d| d.code.as_str()).collect::<Vec<_>>(),
        ["P0224"]
    );
    accepted(&source.replace("let view = &r.deref();", "let view = r.deref();"));
    accepted(&source.replace(
        "needs(Alive<k>) gives(Alive<k>) {\n            let",
        "needs(Alive<k>, Alive<k>) gives(Alive<k>, Alive<k>) {\n            let",
    ));
}

#[test]
fn an_explicit_asset_cannot_be_inferred_from_a_different_deed() {
    let source = include_str!("../../elab/tests/charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("../../elab/tests/deed-charter-member.prvb"),
    );
    let two = source.replace(
        "let proof =",
        "let (unrelated, another) = Share::create(Piece::empty(), Piece::valid_empty());\n    let proof =",
    );
    assert_ne!(two, source);
    for (right, wrong) in [("key", "unrelated"), ("{key}", "{unrelated}")] {
        let call = |key: &str| {
            two.replace(
                "::observe<Piece, key, e>",
                &format!("::observe<Piece, {key}, e>"),
            )
        };
        accepted(&call(right));
        let program = call(wrong);
        let report = proverb_testkit::litmus::report(&program);
        let error = report
            .all()
            .next()
            .expect("different assets must not match");
        assert_eq!(error.code, "P0200", "{}", error.rendered);
        assert_eq!(
            error.line,
            program
                .lines()
                .position(|line| line.contains("let proof ="))
                .map(|i| i + 1),
            "{}",
            error.rendered
        );
    }
}

#[test]
fn permission_cycles_through_a_trait_member_report_the_source_helper() {
    let composed = include_str!("../../elab/tests/deed-charter-member.prvb").replace(
        "<bool as CertifyDeed>::observe<Piece, key, e>(&share)",
        "certify<bool, Piece, key, e>(&share)",
    ) + include_str!("../../elab/tests/deed-charter-relay.prvb");
    let source = include_str!("../../elab/tests/charter-laws.prvb")
        .replace("fn main() -> u32 { 42 }", &composed);
    assert_ne!(
        composed,
        include_str!("../../elab/tests/deed-charter-member.prvb")
    );
    accepted(&source);
    let cycle = source.replace(
        "Share::validate(&share)",
        "certify<bool, R, key, stake>(&share)",
    );
    assert_ne!(cycle, source);
    let report = proverb_testkit::litmus::report(&cycle);
    let error = report.core.expect("a permission cycle through an override");
    assert_eq!(error.code, "P0200", "{}", error.rendered);
    assert!(error.message.contains("cycle"), "{}", error.rendered);
    assert!(error.line.is_some(), "{}", error.rendered);
}

#[test]
fn owned_alive_must_be_consumed_or_returned_but_a_loan_can_end() {
    // An erased fn stands where a logic fn over Alive stood (RFC 0080 D22).
    for kind in ["fn", "#[attr(Erase)] fn"] {
        let source = format!(
            "use std::lifetime::{{Alive, Lifetime}};\n\
             {kind} relay<k: Lifetime>() needs(owned: Alive<k>) {{}}"
        );
        let report = proverb_testkit::litmus::report(&source);
        let error = report.all().next().expect("an owned Alive left at return");
        assert_eq!(error.code, "P0311", "{}", error.rendered);
        assert_eq!(error.line, Some(2), "{}", error.rendered);

        accepted(&source.replace("owned: Alive", "owned: &Alive"));
        accepted(&source.replace(" {}", " gives(Alive<k>) {}"));
    }
}

#[test]
fn a_model_capture_requires_a_place_before_elaboration() {
    let report = proverb_testkit::litmus::report(
        "fn temporary(x: u32) -> (r: u32) gives(@(r === model!(x + 0))) { x }",
    );
    assert_eq!(report.front_end.len(), 1);
    let error = &report.front_end[0];
    assert_eq!(error.code, "P0220", "{}", error.rendered);
    assert_eq!(error.line, Some(1));
    assert!(error.message.contains("place"));
}

#[test]
fn logical_indices_on_explicit_type_arguments_are_not_dropped() {
    let report = proverb_testkit::litmus::report(
        "logic fn identity<A: Logical + Copy>(value: A) -> A { value }\nlogic fn bad(n: Nat) -> Nat { identity<Nat(0)>(n) }",
    );
    assert_eq!(report.front_end.len(), 1);
    let error = &report.front_end[0];
    assert_eq!(error.code, "P0201", "{}", error.rendered);
    assert_eq!(error.line, Some(2));
    assert!(error.message.contains("does not take arguments"));
}

#[test]
fn slice_impl_inherits_the_element_type_from_its_supertrait() {
    accepted(
        r#"
        trait Read<I> { type Output; }
        trait Write<I>: Read<I> {
            fn pass(&self, x: <Self as Read<I>>::Output) -> <Self as Read<I>>::Output;
        }
        impl<T> Read<usize> for [T] { type Output = T; }
        impl<T> Write<usize> for [T] {
            fn pass(&self, x: T) -> <Self as Read<usize>>::Output { x }
        }
        fn main() -> u32 {
            let a = [0u32];
            <[u32] as Write<usize>>::pass(&a[..], 42u32)
        }
        "#,
    );
}

#[test]
fn users_cannot_select_the_std_element_projection() {
    let source = r#"
        fn get(a: &[u32], i: usize) -> &u32 needs(@(i < a.len())) {
            &a.project_element(i)
        }
        fn main() -> u32 { 0 }
    "#;
    accepted(&source.replace("a.project_element(i)", "a[i]"));
    assert!(with_program(source, Target::host(), |_, _| ()).is_err());
}

#[test]
fn default_method_gets_trait_and_method_argument_evidence() {
    accepted(
        r#"
        trait Value { fn read(&self) -> u32; }
        impl Value for u32 { fn read(&self) -> u32 { self } }
        trait Pick<A: Value> {
            fn pick<B: Value>(&self, a: A, b: B) -> u32 {
                if a.read() == 0 { b.read() } else { a.read() }
            }
        }
        struct K {}
        impl Pick<u32> for K {}
        fn via<A: Value, T: Pick<A>>(k: &T, a: A) -> u32 { k.pick(a, 42u32) }
        fn main() -> u32 { let k = K {}; k.pick(0u32, via(&k, 0u32)) }
        "#,
    );
}

#[test]
fn an_associated_bound_supplies_logical_member_evidence() {
    accepted(
        r#"
        use std::logical::ModelOf;
        trait Measure: Model {
            logic fn size(x: ModelOf<Self>) -> Nat;
        }
        logic fn measure<T: Measure>(x: ModelOf<T>) -> Nat { T::size(x) }
        trait Factory: Model {
            type Output: Measure;
            logic fn initial(x: ModelOf<Self>) -> ModelOf<Self::Output>;
            fn size(&self) -> (r: u32)
                gives(@(r === measure<Self::Output>(Self::initial(self))));
        }
        fn main() {}
        "#,
    );
}

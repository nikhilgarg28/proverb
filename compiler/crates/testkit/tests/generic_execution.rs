use proverb_core::generics::specialize::Specialized;
use proverb_testkit::{fixtures, run_program};

/// Compiler strategy and backend optimization are different controls. Every
/// release case must contain the rechecked specialized program, not merely an
/// optimized dictionary body.
struct ExecutionProfiles<'a> {
    original: &'a proverb_core::Program,
    specialized: Specialized<'a>,
}
impl<'a> ExecutionProfiles<'a> {
    fn new(original: &'a proverb_core::Program) -> Self {
        Self {
            original,
            specialized: Specialized::new(original).unwrap(),
        }
    }
    fn cases(&self) -> [(&proverb_core::Program, bool); 2] {
        let cases = [(self.original, false), (self.specialized.program(), true)];
        assert!(
            cases[1].0.generics.functions.is_empty()
                && cases[1].0.generics.traits.is_empty()
                && cases[1].0.generics.impls.is_empty(),
            "release coverage requires specialization of every callable"
        );
        cases
    }
}

#[test]
fn typed_charter_members_erase_in_both_profiles() {
    let all = fixtures();
    let programs = [
        "a typed charter member supplies checked evidence at a selected call",
        "a typed charter member can use its checked default",
        "a typed charter member supplies evidence through an abstract bound",
        "an erased helper dispatches to a typed charter override",
        "an erased helper dispatches to a typed charter default",
        "a typed charter member uses the selected trait index as its logical input",
        "an erased generic helper forwards checked evidence indexed by a logical input",
        "an erased permission head determines its associated output",
        "a permission law proves equality of two independently borrowed states",
        "erased permission evidence checks the declared carrier bound",
        "a packed nominal permission lends its checked field at the declared key",
        "a shared permission port carries one record and its dependent proof",
        "a grouped permission input keeps its checked logical index",
        "a shared generic permission port retains its checked Charter witness",
        "a shared indexed generic permission port carries its carrier and key",
    ]
    .into_iter()
    .map(|name| {
        &all.iter()
            .find(|(_, fixture)| fixture.name == name)
            .unwrap()
            .1
            .program
    });

    let text = include_str!("../../elab/tests/charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("../../elab/tests/deed-charter-member.prvb"),
    );
    let relay = text.replace(
        "<bool as CertifyDeed>::observe<Piece, key>(&deed)",
        "certify<bool, Piece, key>(&deed)",
    ) + include_str!("../../elab/tests/deed-charter-relay.prvb");
    let indexed_owner = include_str!("../../elab/tests/charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("../../elab/tests/deed-indexed-owner.prvb"),
    );
    let indexed_trait = include_str!("../../elab/tests/charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("../../elab/tests/deed-indexed-trait.prvb"),
    );
    let nominal_permission = include_str!("../../elab/tests/charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("../../elab/tests/deed-nominal-permission.prvb"),
    );
    let fungible = include_str!("../../elab/tests/charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("../../elab/tests/deed-fungible-record.prvb"),
    );
    let record_needs = fungible.replace(
        "    let repeated = CapturedRight::same(&value, &value);",
        "    let checked = checked_count() #{value: &value};\n    let omitted = checked_count<Piece, key>();\n    let (witnessed, recovered) = Deed<Piece>::create(Piece::empty(), omitted);",
    ) + include_str!("../../elab/tests/deed-record-need.prvb");
    let record_proof_needs = fungible.replace(
        "    let repeated = CapturedRight::same(&value, &value);",
        "    let supplied = count_at<Piece, key>(42) #{exact: count_is_42()};\n    let found = count_at<Piece, key>(42);\n    let replayed = count_at<Piece, key>(42) #{exact: found};",
    ) + include_str!("../../elab/tests/deed-record-proof-need.prvb");
    let runtime_record_needs = fungible
        .replace(
            "    let repeated = CapturedRight::same(&value, &value);",
            "    let observed = observe_right<key>(42);\n    let forwarded = relay_right(observed) #{value: &value};",
        )
        .replace("    42\n}", "    forwarded\n}")
        + include_str!("../../elab/tests/deed-runtime-record-need.prvb");
    let bounded_permission = include_str!("../../elab/tests/charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("../../elab/tests/deed-bounded-permission.prvb"),
    );
    let packed_permission = include_str!("../../elab/tests/charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("../../elab/tests/deed-packed-permission.prvb"),
    );
    let shared_permission = include_str!("../../elab/tests/charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("../../elab/tests/deed-shared-permission-port.prvb"),
    );
    let generic_permission = include_str!("../../elab/tests/charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("../../elab/tests/deed-generic-permission-port.prvb"),
    );
    let sources = [
        text,
        relay,
        indexed_owner,
        indexed_trait,
        nominal_permission,
        fungible,
        record_needs,
        record_proof_needs,
        runtime_record_needs,
        bounded_permission,
        packed_permission,
        shared_permission,
        generic_permission,
    ]
    .map(|text| {
        let resolved =
            proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&text));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let source = proverb_elab::elaborate(&resolved, &checked, 1);
        assert!(source.diags.is_empty(), "{}", source.render(&resolved));
        source.program
    });

    for original in programs.chain(&sources) {
        let profiles = ExecutionProfiles::new(original);
        for (program, release) in profiles.cases() {
            let checked = proverb_erase::Checked::new(program).unwrap();
            let erased = proverb_erase::erase(&checked, 1).unwrap();
            assert!(
                erased
                    .functions
                    .iter()
                    .all(|function| !function.name.contains("observe"))
            );
            assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
            assert_eq!(run_native(program, release).unwrap(), "returns 42");
            #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
            assert_eq!(
                proverb_testkit::run_llvm(program, release).unwrap(),
                "returns 42"
            );
        }
    }
}

#[test]
fn typed_runtime_members_execute_with_erased_permissions() {
    let all = fixtures();
    let (_, fixture) = all
        .iter()
        .find(|(_, fixture)| {
            fixture.name == "a typed runtime member returns data and a checked proof"
        })
        .unwrap();
    let direct = include_str!("../../elab/tests/charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("../../elab/tests/deed-runtime-member.prvb"),
    );
    let generic = direct
        .replace(
            "fn main() -> u32 {",
            "fn observe<S: ObserveRuntime>() -> u32 {",
        )
        .replace("<bool as ObserveRuntime>", "<S as ObserveRuntime>")
        + "\nfn main() -> u32 { observe<bool>() }";
    let fallback = direct.replace("<bool as ObserveRuntime>", "<u32 as ObserveRuntime>");
    let receiver = include_str!("../../elab/tests/charter-laws.prvb")
        .replace(
            "fn main() -> u32 { 42 }",
            include_str!("../../elab/tests/deed-runtime-receiver.prvb"),
        )
        .replace(
            "<bool as ObserveRuntime>::read<Piece, key>(&receiver, ",
            "receiver.read(",
        );
    let receiver_generic = receiver
        .replace(
            "fn main() -> u32 {",
            "fn observe<S: ObserveRuntime>(receiver: S) -> u32 {",
        )
        .replace("    let receiver = true;\n", "")
        + "\nfn main() -> u32 { observe<bool>(true) }";
    let exclusive = include_str!("../../elab/tests/charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("../../elab/tests/deed-runtime-mutable-receiver.prvb"),
    );
    let returned_permission = include_str!("../../elab/tests/charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("../../elab/tests/deed-generic-logical-wrapper.prvb"),
    );
    let sources = [
        direct,
        generic,
        fallback,
        receiver,
        receiver_generic,
        exclusive,
        returned_permission,
    ]
    .map(|text| {
        let resolved =
            proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&text));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let source = proverb_elab::elaborate(&resolved, &checked, 1);
        assert!(source.diags.is_empty(), "{}", source.render(&resolved));
        source.program
    });

    for original in std::iter::once(&fixture.program).chain(&sources) {
        for (program, release) in ExecutionProfiles::new(original).cases() {
            assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
            assert_eq!(run_native(program, release).unwrap(), "returns 42");
            #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
            assert_eq!(
                proverb_testkit::run_llvm(program, release).unwrap(),
                "returns 42"
            );
        }
    }
}

#[test]
fn independent_lifetime_keys_share_one_checked_runtime_layout() {
    let all = fixtures();
    for name in [
        "an indexed struct crosses a call with its key intact",
        "an indexed enum retains its ordinary payload",
        "a runtime generic function keeps its index at a call",
    ] {
        let (_, fixture) = all
            .iter()
            .find(|(_, fixture)| fixture.name == name)
            .unwrap();
        let profiles = ExecutionProfiles::new(&fixture.program);
        for (program, release) in profiles.cases() {
            let checked = proverb_erase::Checked::new(program).unwrap();
            let runtime = proverb_erase::erase(&checked, 1).unwrap();
            let values = runtime
                .structs
                .iter()
                .filter(|shape| shape.fields.len() == 1 && shape.fields[0].name == "value")
                .count();
            assert_eq!(values + runtime.enums.len(), 1);
            let runtime = serde_json::to_string(&runtime).unwrap();
            for key in ["left", "extra", "key", "call-key"] {
                assert!(!runtime.contains(&format!("\"{key}\"")));
            }
            assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
            assert_eq!(run_native(program, release).unwrap(), "returns 42");
        }
    }
}

#[test]
fn indexed_permission_fields_keep_outer_key_bindings() {
    let (_, fixture) = fixtures()
        .into_iter()
        .find(|(_, fixture)| {
            fixture.name == "packing an indexed permission field rejects a different key"
        })
        .unwrap();
    let mut program = fixture.program;
    let error = proverb_core::check_program(&program).unwrap_err();
    assert!(error.contains("pack box: field own holds"), "{error}");

    // Supply the same key as the enclosing type. The runtime field named
    // stamp must not capture the outer logical parameter of that name.
    let exchange = &mut program.fns[0];
    exchange.needs[0].ty = exchange.gives[0].1.clone();
    assert_eq!(proverb_core::check_program(&program), Ok(()));
    let error = Specialized::new(&program).err().unwrap();
    assert!(error.contains("dependent fields or invariants"), "{error}");
}

#[test]
fn owned_permission_transfers_execute_in_all_profiles() {
    let cases = fixtures();
    for name in [
        "a runtime function returns a permission transferred by an erased step",
        "an owned permission crosses a call in an aggregate field",
    ] {
        let (_, fixture) = cases.iter().find(|(_, f)| f.name == name).unwrap();
        for (program, release) in ExecutionProfiles::new(&fixture.program).cases() {
            assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
            assert_eq!(run_native(program, release).unwrap(), "returns 42");
        }
    }
}

#[test]
fn deed_helpers_with_logical_results_have_no_runtime_entries() {
    let (_, fixture) = fixtures()
        .into_iter()
        .find(|(_, f)| {
            f.name == "typed permission step call returns a value and its validity proof"
        })
        .unwrap();
    for (program, release) in ExecutionProfiles::new(&fixture.program).cases() {
        let checked = proverb_erase::Checked::new(program).unwrap();
        let runtime = proverb_erase::erase(&checked, 1).unwrap();
        let [main] = runtime.functions.as_slice() else {
            panic!("erased deed helpers emitted runtime functions");
        };
        assert_eq!(main.name, "main");
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn source_permission_transfer_survives_erasure() {
    use proverb_core::{Arg, CallTarget, LArg, Operand, Place, RVal, Stmt, Term, Ty};
    let source = String::from(include_str!("../../elab/tests/charter-laws.prvb"))
        + r#"
        use std::lifetime::{Alive, Lifetime};
        #[derive(!Discard)]
        struct Envelope<k: Lifetime> { data: u32, permission: Alive(k) }

        logic fn pass<R: ?Discard + Charter, k: Lifetime>(permission: Alive(k)) -> Alive(k) {
            permission
        }
        logic fn forward<R: ?Discard + Charter, k: Lifetime>(permission: Alive(k)) -> Alive(k) {
            pass<R, k>(permission)
        }
        fn pack<k: Lifetime>(data: u32, permission: Alive(k)) -> Envelope<k> {
            Envelope { data, permission }
        }

        fn relay<k: Lifetime>(data: u32) -> u32 needs(permission: Alive(k)) gives(Alive(k)) {
            loop {
                match data {
                    42 if data == 42u32 => {
                        let carried = forward<Piece, k>(permission);
                        let envelope = pack(data, carried);
                        let Envelope { data: answer, permission: returned } = envelope;
                        return answer;
                    }
                    _ => {}
                }
                break;
            }
            data
        }
    "#;
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let lowered = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(lowered.diags.is_empty(), "{}", lowered.render(&resolved));
    let mut program = lowered.program;
    let relay = program
        .fns
        .iter()
        .chain(program.generics.functions.iter().map(|f| &f.definition))
        .find(|f| f.name.ends_with("::relay") || f.name == "relay")
        .unwrap_or_else(|| {
            let ordinary: Vec<_> = program.fns.iter().map(|f| &f.name).collect();
            let generic: Vec<_> = program
                .generics
                .functions
                .iter()
                .map(|f| &f.definition.name)
                .collect();
            panic!("missing relay in {ordinary:?} and {generic:?}");
        })
        .name
        .clone();
    // Source currently introduces Alive via using, where the deed is pinned.
    // Supply an owned input with the existing model fixture's test adapters.
    let (_, fixture) = fixtures()
        .into_iter()
        .find(|(_, f)| f.name == "an owned permission crosses a call in an aggregate field")
        .unwrap();
    for name in ["mintEnvelope", "redeemEnvelope"] {
        program.fns.push(fixture.program.fn_(name).unwrap().clone());
    }
    for input in [42, 7] {
        let result = Place::Loc("answer".into());
        program
            .fns
            .iter_mut()
            .find(|f| f.name == "main")
            .unwrap()
            .body = Some(Stmt::Block(vec![
            Stmt::Step("mintEnvelope".into(), vec![], vec!["input".into()]),
            Stmt::Var("answer".into(), Ty::Int(32)),
            Stmt::Assign(
                result.clone(),
                RVal::Instance(
                    CallTarget::Function(
                        relay.clone(),
                        vec![],
                        vec![Term::Const("envelope key".into())],
                    ),
                    vec![Arg::Val(Operand::Nat(input))],
                    vec![LArg::Own("input".into())],
                    vec!["output".into()],
                ),
            ),
            Stmt::Step(
                "redeemEnvelope".into(),
                vec![LArg::Own("output".into())],
                vec![],
            ),
            Stmt::Ret(Operand::Move(result), vec![]),
        ]));
        let expected = format!("returns {input}");
        for (program, release) in ExecutionProfiles::new(&program).cases() {
            assert_eq!(run_program(program, release, true).unwrap(), expected);
            assert_eq!(run_native(program, release).unwrap(), expected);
        }
    }
}

#[test]
fn validated_shared_reference_bindings_execute_in_all_backends() {
    let (_, fixture) = fixtures()
        .into_iter()
        .find(|(_, f)| f.name == "a validated shared reference binding reads the held place")
        .unwrap();
    let profiles = ExecutionProfiles::new(&fixture.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
    let mut forged = fixture.program.clone();
    forged.fns[0].trusted = None;
    assert!(
        proverb_core::check_program(&forged)
            .unwrap_err()
            .contains("marked trusted")
    );
    forged.fns[0].trusted = Some("approved Lend held".into());
    forged.fns[2].needs[0].ty =
        proverb_core::intrinsics::alive(proverb_core::Term::Var("other".into()));
    assert!(
        proverb_core::check_program(&forged)
            .unwrap_err()
            .contains("invalid signature")
    );
}

#[test]
fn shared_lending_executes_from_source_in_every_profile_and_backend() {
    let text = r#"
        use std::lifetime::{Alive, Lifetime, Ref};
        struct Slot<T> { value: T }
        fn identity<T>(x: T) -> T { x }

        fn peek<k: Lifetime>(r: Ref<k, u32>) -> u32
            needs(&Alive(k))
        {
            let stored = Slot { value: identity(r) };
            stored.value.get()
        }

        fn scoped(n: u32, early: bool) -> u32 {
            using n.lend() as r {
                let copy = r;
                if early { return peek(copy); }
                let next = using n.lend() as nested { peek(nested) };
                if next == peek(r) { next } else { 0 }
            }
        }

        fn generic_lend<T: Copy>(place: &T) -> T {
            using<key> place.lend() as reference {
                identity<Ref<key, T>>(reference).get()
            }
        }

        fn repeat_scope<T>(_marker: &T, n: &u32) -> u32 {
            using n.lend() as reference {
                reference.get()
            }
        }

        fn through_loop(n: &u32) -> u32 {
            let mut another = true;
            let mut answer = 0u32;
            loop {
                using n.lend() as reference {
                    if another {
                        another = false;
                        continue;
                    }
                    answer = reference.get();
                    break;
                }
            }
            answer
        }

        fn main() -> u32 {
            let n = scoped(42, false);
            let shared = generic_lend(&n);
            let yes = true;
            let a = repeat_scope(&yes, &shared);
            let b = repeat_scope(&a, &shared);
            let result = scoped(b, true);
            through_loop(&result)
        }
    "#;
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(text));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let lowered = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(lowered.diags.is_empty(), "{}", lowered.render(&resolved));
    let profiles = ExecutionProfiles::new(&lowered.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn mutable_scopes_restore_the_referent_and_freezing_keeps_its_key() {
    let source = r#"
        use std::lifetime::{Alive, Lifetime, RefMut};

        fn replace<k: Lifetime, T: Copy>(r: &mut RefMut<k, T>, value: T)
            needs(&Alive(k))
        {
            let view = &mut r.deref_mut();
            view = value;
        }

        fn write_through<T: Copy>(x: &mut T, value: T) -> T {
            using x.lend_mut() as mut r {
                replace(&mut r, value);
                let shared = r.freeze();
                return shared.get();
            }
        }

        fn main() -> u32 {
            let mut x = 5u32;
            loop {
                using x.lend_mut() as mut y {
                    y.deref_mut() = 1u32;
                    y.deref_mut() = 2u32;
                    break;
                }
            }
            let seen = write_through(&mut x, 40u32);
            if x == seen { x + 2u32 } else { 0u32 }
        }
    "#;
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let lowered = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(lowered.diags.is_empty(), "{}", lowered.render(&resolved));
    assert!(proverb_elab::check_core(&resolved, &lowered).is_none());
    let profiles = ExecutionProfiles::new(&lowered.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn shared_accessors_borrow_generic_records_and_slices_in_both_profiles() {
    let source = r#"
        use std::lifetime::{Alive, Lifetime, Ref};

        struct Packet<T> { ready: bool, payload: T }

        fn load<k: Lifetime, T: Copy>(r: Ref<k, Packet<T>>) -> T
            needs(&Alive(k))
        {
            let view = &r.deref();
            if view.ready { view.payload } else { r.deref().payload }
        }

        fn head<k: Lifetime>(r: Ref<k, [u32]>) -> u32
            needs(&Alive(k))
        {
            let slice = &r.deref();
            let end = slice.len();
            using slice[end..end].lend() as tail {
                if tail.deref().len() == 0 {
                    if slice.len() > 0 { slice[0] } else { 0 }
                } else { 0 }
            }
        }

        fn selected<T: Copy>(values: &[T], index: usize) -> T
            needs(@(index < values.len()))
        {
            using values[index].lend() as r {
                r.get()
            }
        }

        fn selected_range<T: Copy>(values: &[T], lo: usize, hi: usize, fallback: T) -> T
            needs(@(lo <= hi && hi <= values.len()))
        {
            using values[lo..hi].lend() as r {
                using values[lo..lo].lend() as empty {
                    let view = &r.deref();
                    if empty.deref().len() > 0 { fallback }
                    else if view.len() > 0 { view[0] } else { fallback }
                }
            }
        }

        fn with_text<T: Copy>(yes: T, no: T) -> T {
            using "hello".lend() as text {
                if text.deref().len() > 0 { yes } else { no }
            }
        }

        fn through_slice(values: &[u32]) -> u32 {
            using values.lend() as r {
                head(r)
            }
        }

        fn main() -> u32 {
            let packet = Packet { ready: true, payload: 42u32 };
            using packet.lend() as r {
                using r.lend() as wrapped {
                    let through_two_lifetimes = wrapped.deref();
                    let values = [load(through_two_lifetimes), 7u32];
                    let chosen = selected(&values[0..2], 0);
                    let fallback = selected_range(&values[0..2], 2, 2, 9);
                    let pair = [fallback, chosen];
                    let result = selected_range(&pair[0..2], 1, 2, 0);
                    let one = [with_text(result, 0)];
                    through_slice(&one[0..1])
                }
            }
        }
    "#;
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let lowered = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(lowered.diags.is_empty(), "{}", lowered.render(&resolved));
    let profiles = ExecutionProfiles::new(&lowered.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }

    let bad = source.replace("let view = &r.deref()", "let view = &mut r.deref()");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&bad));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    let rendered = checked.render(&resolved);
    assert!(
        rendered.contains("P0210")
            && rendered.contains("a shared accessor yields a read-only place"),
        "{rendered}"
    );
}

#[test]
fn shared_reference_reads_export_the_captured_value_model() {
    let source = r#"
        use std::lifetime::{Alive, Lifetime, Ref};

        fn read<k: Lifetime, T: Copy>(r: Ref<k, T>) -> (value: T)
            needs(&Alive(k))
            gives(@(value === r))
        { r.get() }

        fn main() -> u32 {
            let n = 42u32;
            let other = 7u32;
            using n.lend() as r {
                using other.lend() as unrelated {
                    let copy = r;
                    using copy.lend() as wrapped {
                        let value = read(copy);
                        let view = &r.deref();
                        prove(value === view);
                        prove(model(wrapped) === model(n));
                        prove(model(value) === model(r));
                        value
                    }
                }
            }
        }
    "#;
    let compile = |text| {
        let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(text));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let lowered = proverb_elab::elaborate(&resolved, &checked, 1);
        assert!(lowered.diags.is_empty(), "{}", lowered.render(&resolved));
        (resolved, lowered)
    };
    let (resolved, lowered) = compile(source);
    assert!(proverb_elab::check_core(&resolved, &lowered).is_none());
    let profiles = ExecutionProfiles::new(&lowered.program);
    for (program, release) in profiles.cases() {
        let checked = proverb_erase::Checked::new(program).unwrap();
        let runtime = proverb_erase::erase(&checked, 1).unwrap();
        assert!(
            !serde_json::to_string(&runtime)
                .unwrap()
                .contains("$held referent")
        );
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }

    let wrong = source
        .replace("prove(value === view);", "")
        .replace("prove(model(wrapped) === model(n));", "")
        .replace(
            "model(value) === model(r)",
            "model(value) === model(unrelated)",
        );
    let (resolved, lowered) = compile(&wrong);
    let (file, diagnostic) = proverb_elab::check_core(&resolved, &lowered).unwrap();
    let found = resolved.world.file(file);
    let rendered = proverb_syntax::render_text(
        &proverb_syntax::Source::new(&found.path, &found.text),
        &diagnostic,
    );
    assert!(
        rendered.contains("P0312") && rendered.contains("model(unrelated)"),
        "{rendered}"
    );
}

#[test]
fn generic_range_capture_precedes_scope_entry() {
    let (_, fixture) = fixtures()
        .into_iter()
        .find(|(_, f)| f.name == "lending a generic slice range keeps the bound read at hold")
        .unwrap();
    let profiles = ExecutionProfiles::new(&fixture.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 1");
        assert_eq!(run_native(program, release).unwrap(), "returns 1");
    }
}

#[test]
fn reachable_standard_functions_compile_from_source_in_both_profiles() {
    use proverb_resolve::{PackageSource, resolve};
    let mut sources =
        PackageSource::from_example(include_str!("../../elab/tests/source-std-functions.prvb"));
    sources
        .iter_mut()
        .find(|p| p.name == "std")
        .unwrap()
        .standard = true;
    let resolved = resolve(sources);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let lowered = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(lowered.diags.is_empty(), "{}", lowered.render(&resolved));
    assert!(proverb_elab::check_core(&resolved, &lowered).is_none());
    assert!(
        lowered
            .program
            .fns
            .iter()
            .all(|f| !f.name.ends_with("::dormant"))
    );
    assert!(
        lowered
            .program
            .generics
            .functions
            .iter()
            .any(|f| f.definition.name.ends_with("::helper"))
    );
    let profiles = ExecutionProfiles::new(&lowered.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn recursive_propositions_erase_in_both_profiles_and_all_backends() {
    let source = include_str!("../../elab/tests/generic-recursive-proposition.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn declared_propositions_erase_in_both_profiles_and_all_backends() {
    let source = include_str!("../../elab/tests/generic-proposition-proofs.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn explicit_models_execute_in_both_profiles_and_all_backends() {
    let source = include_str!("../../elab/tests/generic-explicit-model.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

fn assert_source_returns_42(source: &str) {
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn concrete_entry_snapshots_erase_in_each_compile_profile() {
    assert_source_returns_42(include_str!("../../elab/tests/scalar-entry-snapshot.prvb"));
}

#[test]
fn a_shared_accessor_yields_the_chosen_move_only_field() {
    assert_source_returns_42(include_str!("../../elab/tests/shared-accessor-field.prvb"));
}

#[test]
fn a_shared_accessor_returns_the_element_chosen_before_the_caller_changes_its_index() {
    assert_source_returns_42(include_str!(
        "../../elab/tests/shared-accessor-element.prvb"
    ));
}

#[test]
fn a_shared_accessor_uses_its_slice_offset_and_extent() {
    assert_source_returns_42(include_str!(
        "../../elab/tests/shared-accessor-slice-element.prvb"
    ));
}

#[test]
fn checked_scalar_snapshot_reads_erase_in_both_profiles() {
    assert_source_returns_42(include_str!("../../elab/tests/snapshot-reads.prvb"));
}

#[test]
fn checked_snapshot_signatures_erase_in_both_profiles() {
    assert_source_returns_42(include_str!("../../elab/tests/snapshot-signatures.prvb"));
}

#[test]
fn biconditional_contracts_execute_in_both_profiles() {
    assert_source_returns_42(include_str!("../../elab/tests/biconditional-contract.prvb"));
}

#[test]
fn inherited_static_and_receiver_calls_execute_in_both_profiles() {
    assert_source_returns_42(include_str!(
        "../../types/tests/ui/inherited-qualifier/app/main.prvb"
    ));
}

#[test]
fn standard_aggregates_keep_generic_field_types_across_both_profiles() {
    assert_source_returns_42(include_str!(
        "../../elab/tests/standard-aggregate-fields.prvb"
    ));
}

#[test]
fn a_failed_guard_keeps_outer_writes_and_discards_mutations_to_its_binding() {
    assert_source_returns_42(include_str!(
        "../../elab/tests/guard-binding-isolation.prvb"
    ));
}

#[test]
fn nested_field_reborrows_update_the_original_storage_across_a_call() {
    assert_source_returns_42(include_str!("../../elab/tests/projected-storage.prvb"));
}

#[test]
fn generic_accessor_projections_dispatch_on_the_original_enum() {
    assert_source_returns_42(include_str!(
        "../../elab/tests/borrowed-array-projection.prvb"
    ));
    assert_source_returns_42(include_str!("../../elab/tests/borrowed-array-row.prvb"));
    let nested = include_str!("../../elab/tests/shared-nested-projection.prvb");
    assert_source_returns_42(nested);
    let direct = nested
        .replace("Ref<k, Envelope<T>>", "Ref<k, Packet<T>>")
        .replace("r.deref().packet.slot", "r.deref().slot")
        .replace("e.lend()", "e.packet.lend()");
    assert_source_returns_42(&direct);
}

#[test]
fn shared_payloads_keep_the_original_linear_value_across_guards_and_generic_calls() {
    assert_source_returns_42(include_str!("../../elab/tests/shared-payload.prvb"));
}

#[test]
fn a_nested_linear_match_preserves_the_whole_value_on_its_fallback() {
    assert_source_returns_42(include_str!("../../elab/tests/nested-linear-match.prvb"));
}

#[test]
fn scalar_match_arms_bind_the_captured_value() {
    assert_source_returns_42(include_str!("../../elab/tests/scalar-arm-bindings.prvb"));
    assert_source_returns_42(include_str!("../../elab/tests/borrowed-match-binding.prvb"));
    assert_source_returns_42(include_str!("../../elab/tests/ordered-borrow-binding.prvb"));
    assert_source_returns_42(include_str!("../../elab/tests/shared-match-field.prvb"));
    assert_source_returns_42(include_str!("../../elab/tests/generic-field-holds.prvb"));
    assert_source_returns_42(include_str!("../../elab/tests/indexed-match-holds.prvb"));
    assert_source_returns_42(include_str!("../../elab/tests/mutable-field-match.prvb"));
    assert_source_returns_42(include_str!("../../elab/tests/common-match-return.prvb"));
    assert_source_returns_42(include_str!("../../elab/tests/exclusive-field-model.prvb"));
}

#[test]
fn a_generic_field_decision_runs_with_both_checked_final_values() {
    assert_source_returns_42(include_str!("../../elab/tests/open-record-branch.prvb"));
}

#[test]
fn nested_constructor_tests_preserve_guard_order() {
    assert_source_returns_42(include_str!(
        "../../elab/tests/nested-constructor-match.prvb"
    ));
}

#[test]
fn divergence_and_erased_proof_inputs_execute_in_both_profiles_and_all_backends() {
    for source in [
        include_str!("../../elab/tests/generic-diverging-initializers.prvb"),
        include_str!("../../elab/tests/never-result.prvb"),
        include_str!("../../elab/tests/runtime-proof-input.prvb"),
        include_str!("../../elab/tests/explicit-call-witness.prvb"),
        include_str!("../../elab/tests/proof-argument-evaluation.prvb"),
        include_str!("../../elab/tests/transitive-proof-requirement.prvb"),
        include_str!("../../elab/tests/typed-model-final-requirements.prvb"),
    ] {
        assert_source_returns_42(source);
    }
}

#[test]
fn generic_overwrites_execute_in_both_profiles_and_all_backends() {
    let source = include_str!("../../elab/tests/generic-overwrite.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn quantified_proofs_execute_in_both_profiles_and_all_backends() {
    let source = include_str!("../../elab/tests/generic-logical-forall.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn logical_matches_execute_in_both_profiles_and_all_backends() {
    let source = include_str!("../../elab/tests/generic-logical-match.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn logical_conditionals_execute_in_both_profiles_and_all_backends() {
    let source = include_str!("../../elab/tests/generic-logical-if.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn bare_model_contracts_execute_in_both_profiles_and_all_backends() {
    let source = include_str!("../../elab/tests/generic-bare-model-contracts.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn enum_shared_joins_execute_in_both_profiles_and_all_backends() {
    let source = include_str!("../../elab/tests/generic-enum-joins.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn enum_loop_certificates_execute_or_reject_changes() {
    let mut accepted = 0;
    let mut rejected = 0;
    for (_, fixture) in fixtures()
        .into_iter()
        .filter(|(_, f)| f.name.starts_with("enum loop "))
    {
        let result = proverb_core::check_program(&fixture.program);
        assert_eq!(
            result.is_ok(),
            fixture.expect == "accept",
            "{}: {result:?}",
            fixture.name
        );
        if fixture.expect != "accept" {
            rejected += 1;
            continue;
        }
        let profiles = ExecutionProfiles::new(&fixture.program);
        for (program, release) in profiles.cases() {
            assert_eq!(
                run_program(program, release, true).unwrap(),
                fixture.lean.outcome,
                "{}: C",
                fixture.name
            );
            assert_eq!(
                run_native(program, release).unwrap(),
                fixture.lean.outcome,
                "{}: native",
                fixture.name
            );
        }
        accepted += 1;
    }
    assert_eq!((accepted, rejected), (6, 48));
}

#[test]
fn enum_loops_execute_with_dictionary_and_specialized_calls() {
    let source = include_str!("../../elab/tests/generic-enum-loops.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn enum_match_certificates_execute_or_reject_changes() {
    let mut accepted = 0;
    let mut rejected = 0;
    for (_, fixture) in fixtures()
        .into_iter()
        .filter(|(_, f)| f.name.starts_with("enum match "))
    {
        let result = proverb_core::check_program(&fixture.program);
        assert_eq!(
            result.is_ok(),
            fixture.expect == "accept",
            "{}: {result:?}",
            fixture.name
        );
        if fixture.expect != "accept" {
            rejected += 1;
            continue;
        }
        let profiles = ExecutionProfiles::new(&fixture.program);
        for (program, release) in profiles.cases() {
            assert_eq!(
                run_program(program, release, true).unwrap(),
                fixture.lean.outcome,
                "{}: C",
                fixture.name
            );
            assert_eq!(
                run_native(program, release).unwrap(),
                fixture.lean.outcome,
                "{}: native",
                fixture.name
            );
        }
        accepted += 1;
    }
    assert_eq!((accepted, rejected), (6, 48));
}

#[test]
fn enum_matches_execute_with_dictionary_and_specialized_calls() {
    let source = include_str!("../../elab/tests/generic-enum-matches.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn enum_core_certificates_preserve_tags_and_payloads() {
    let mut accepted = 0;
    let mut rejected = 0;
    for (_, fixture) in fixtures()
        .into_iter()
        .filter(|(_, f)| f.name.starts_with("enum model "))
    {
        let result = proverb_core::check_program(&fixture.program);
        assert_eq!(
            result.is_ok(),
            fixture.expect == "accept",
            "{}: {result:?}",
            fixture.name
        );
        if fixture.expect != "accept" {
            rejected += 1;
            continue;
        }
        let profiles = ExecutionProfiles::new(&fixture.program);
        for (program, release) in profiles.cases() {
            assert_eq!(
                run_program(program, release, true).unwrap(),
                fixture.lean.outcome,
                "{}: C",
                fixture.name
            );
            assert_eq!(
                run_native(program, release).unwrap(),
                fixture.lean.outcome,
                "{}: native",
                fixture.name
            );
        }
        accepted += 1;
    }
    assert_eq!((accepted, rejected), (4, 28));
}

#[test]
fn enum_generic_models_execute_with_dictionary_and_specialized_calls() {
    let source = include_str!("../../elab/tests/generic-enum-models.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn aggregate_core_certificates_preserve_fields_and_nominal_models() {
    let mut accepted = 0;
    let mut rejected = 0;
    for (_, fixture) in fixtures()
        .into_iter()
        .filter(|(_, f)| f.name.starts_with("aggregate model "))
    {
        let result = proverb_core::check_program(&fixture.program);
        assert_eq!(
            result.is_ok(),
            fixture.expect == "accept",
            "{}: {result:?}",
            fixture.name
        );
        if fixture.expect != "accept" {
            rejected += 1;
            continue;
        }
        let profiles = ExecutionProfiles::new(&fixture.program);
        for (program, release) in profiles.cases() {
            assert_eq!(
                run_program(program, release, true).unwrap(),
                fixture.lean.outcome,
                "{}: C",
                fixture.name
            );
            assert_eq!(
                run_native(program, release).unwrap(),
                fixture.lean.outcome,
                "{}: native",
                fixture.name
            );
        }
        accepted += 1;
    }
    assert_eq!((accepted, rejected), (4, 20));
}

#[test]
fn signed_core_certificates_preserve_exact_runtime_values() {
    let mut count = 0;
    for (_, fixture) in fixtures() {
        if fixture.expect != "accept"
            || !(fixture.name.starts_with("signed ") || fixture.name.starts_with("target signed "))
        {
            continue;
        }
        let profiles = ExecutionProfiles::new(&fixture.program);
        for (program, release) in profiles.cases() {
            assert_eq!(
                run_program(program, release, true).unwrap(),
                fixture.lean.outcome,
                "{}: C",
                fixture.name
            );
            assert_eq!(
                run_native(program, release).unwrap(),
                fixture.lean.outcome,
                "{}: native",
                fixture.name
            );
        }
        count += 1;
    }
    assert_eq!(count, 27, "every signed-model positive must execute");
}

#[test]
fn signed_generic_models_execute_in_both_profiles_and_all_backends() {
    let source = include_str!("../../elab/tests/generic-signed-models.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns -42");
        assert_eq!(run_native(program, release).unwrap(), "returns -42");
    }
}

#[test]
fn generic_core_matches_lean_in_both_profiles_and_backends() {
    let mut count = 0;
    for (_, fixture) in fixtures() {
        if !matches!(
            fixture.name.as_str(),
            "generic identity preserves its checked contract"
                | "generic enum branches retain their payload and fallback"
                | "a checked default supplies its promised generic result"
                | "generic struct fields substitute their ordinary parameter"
                | "generic trait call dispatches through declared evidence"
                | "function and implementation member retain distinct declaration identities"
                | "a concrete generic function address uses one callable entry"
                | "associated output bounds dispatch from abstract to concrete evidence"
                | "normalized declared bounds retain their dictionary evidence"
                | "a generic trait member call supplies its checked typed guarantee"
                | "a typed trait default proves its guarantee under abstract Self"
                | "member certificate binders retain Self trait and renamed method parameters"
                | "a required member has no body certificate to assume"
                | "private generic certificate retains the exact public trait predicate"
                | "private generic certificate uses its model dependent bound"
                | "recursive generic runtime contract uses its declared guarantee"
                | "typed comparison facts survive later operand overwrites"
                | "a generic logical witness passes its checked bound"
                | "generic witness models and dependent bounds retain their order"
                | "distinct witness bounds retain slots when their instances coincide"
                | "duplicate declared witness bounds share one slot"
                | "logical witnesses carry the type of their converted values"
        ) && !fixture.name.ends_with("dispatch retains source identity")
            && !fixture
                .name
                .ends_with("comparison supplies its exact relation")
        {
            continue;
        }
        let compiled = Specialized::new(&fixture.program).unwrap();
        assert!(compiled.program().generics.is_empty());
        assert_eq!(
            run_program(compiled.program(), true, true).unwrap(),
            fixture.lean.outcome,
            "{}: C",
            fixture.name
        );
        assert_eq!(
            run_native(compiled.program(), true).unwrap(),
            fixture.lean.outcome,
            "{}: Cranelift",
            fixture.name
        );
        assert_eq!(
            run_program(&fixture.program, false, true).unwrap(),
            fixture.lean.outcome,
            "{}: dictionary C",
            fixture.name
        );
        assert_eq!(
            run_native(&fixture.program, false).unwrap(),
            fixture.lean.outcome,
            "{}: dictionary Cranelift",
            fixture.name
        );
        count += 1;
    }
    assert_eq!(
        count, 32,
        "every selected generic behavioral case must execute"
    );
}

#[test]
fn generic_source_reaches_execution_in_both_profiles_and_backends() {
    use proverb_resolve::{PackageSource, resolve};
    let source = PackageSource {
        name: "generic_execution".into(),
        standard: false,
        shown_under: "generic_execution".into(),
        files: vec![(
            "main.prvb".into(),
            r#"
        trait Family<A> { fn same(&self, value: A) -> (r: A) gives(@(r === value)) { value } }
        impl Family<u32> for Number { }
        impl Family<bool> for Number { }
        fn select<T: Family<u32> + Family<bool>>(n: &T, value: u32) -> u32 {
            <T as Family<u32>>::same(&n, value)
        }
        trait Value { fn get(&self) -> (r: u32) gives(@(r === 42)); }
        trait Keeper {
            fn keep<U: ?Discard>(&self, value: U) -> U { value }
        }
        struct Number { value: u32 }
        impl Keeper for Number { }
        impl Keeper for u32 { }
        impl Keeper for bool { }
        impl Keeper for () { }
        fn keep_with<T: Keeper, U: ?Discard>(owner: &T, value: U) -> U { owner.keep<U>(value) }
        impl Value for Number { fn get(&self) -> (answer: u32) gives(@(answer === 42)) { 42 } }
        fn read_value<T: Value>(x: &T) -> (r: u32) gives(@(r === 42)) { x.get() }
        struct Wrap<T: ?Discard> { value: T }
        fn unwrap<T: ?Discard>(value: Wrap<T>) -> T { value.value }
        impl<T: ?Discard> Wrap<T> {
            fn choose<U: ?Discard>(&self, x: U) -> U { x }
        }
        fn identity<T: ?Discard>(x: T) -> (r: T) gives(@(r === x)) { x }
        fn forward<T: ?Discard>(x: T) -> T { identity<T>(x) }
        fn pick<T>(first: bool, x: T, y: T) -> T { if first { x } else { if first { x } else { y } } }
        fn copied<T: Copy>(x: T) -> T { x }
        enum Choice<T> { Empty, Value(T) }
        fn choose<T>(x: Choice<T>, fallback: T) -> T {
            match x { Choice::Empty => { loop { break; } fallback }, Choice::Value(value) => { loop { break; } value } }
        }
        fn ignore<T>(x: Choice<T>) { match x { Choice::Empty => (), Choice::Value(_) => () } }
        fn consume<T>(x: T) { }
        fn through_loop<T>(x: T, extra: T) -> T { loop { break; } loop { consume(extra); break; } x }

        fn main() -> u32 {
            let holder = Wrap { value: true };
            let number = Number { value: 42 };
            let fetched = <Number as Family<u32>>::same(&number, select(&number, number.keep<u32>(keep_with(&number, read_value(&number)))));
            <Number as Family<bool>>::same(&number, true);
            let unit = (); let yes = true; let scalar = 42u32;
            let fetched = unit.keep<u32>(yes.keep<u32>(scalar.keep<u32>(fetched)));
            let direct = number.get();
            assert(direct == 42);
            ignore(Choice::Value(true));
            let fallback: Choice<u32> = Choice::Empty;
            let n = through_loop(choose(fallback, choose(Choice::Value(holder.choose<u32>(fetched)), 7)), 8);
            copied(pick(false, 7, forward(identity<u32>(unwrap(Wrap { value: n })))))
        }
    "#
            .into(),
        )],
    };
    let resolved = resolve(vec![source]);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let compiled = Specialized::new(&elaborated.program).unwrap();
    assert_eq!(
        run_program(compiled.program(), true, true).unwrap(),
        "returns 42"
    );
    assert_eq!(run_native(compiled.program(), true).unwrap(), "returns 42");
    assert_eq!(
        run_program(&elaborated.program, false, true).unwrap(),
        "returns 42"
    );
    assert_eq!(
        run_native(&elaborated.program, false).unwrap(),
        "returns 42"
    );
}

#[test]
fn dictionary_bodies_are_shared_across_layouts_and_preserve_borrow_aliases() {
    use proverb_resolve::{PackageSource, resolve};
    let source = PackageSource {
        name: "generic_layouts".into(),
        standard: false,
        shown_under: "generic_layouts".into(),
        files: vec![(
            "main.prvb".into(),
            r#"
        #[derive(Copy)]
        struct Pair { left: u32, right: u32 }
        fn identity<T: ?Discard>(x: T) -> T { x }
        fn duplicate<T: Copy>(x: &T) -> T { x }
        fn replace<T: ?Discard>(x: &mut T, value: T) -> T { let old = x; x = value; old }
        fn calculate<T: ?Discard>(x: T, n: u32) -> T {
            let a = n + 1;
            let b = a * 2;
            assert(b != 0);
            x
        }
        fn main() -> u32 {
            identity(());
            let enabled = calculate(identity(true), 3);
            let scalar = identity(7);
            let mut pair = calculate(identity(Pair { left: scalar, right: 41 }), 4);
            pair = duplicate(&pair);
            let previous = replace(&mut pair, Pair { left: 0, right: 42 });
            if enabled { pair.right } else { previous.right }
        }
    "#
            .into(),
        )],
    };
    let resolved = resolve(vec![source]);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let checked = proverb_erase::Checked::new(&elaborated.program).unwrap();
    let runtime = proverb_erase::erase(&checked, 1).unwrap();
    assert_eq!(
        runtime
            .functions
            .iter()
            .filter(|f| f.name.ends_with("shared body"))
            .count(),
        4,
        "one shared body per declaration across all instances"
    );
    assert_eq!(
        runtime
            .functions
            .iter()
            .filter(|f| f.name.ends_with("dictionary entry"))
            .count(),
        4,
        "copy/move callbacks are shared by layout across declarations and use sites; scalar arithmetic adds no per-instance helper"
    );
    let arithmetic = runtime
        .functions
        .iter()
        .flat_map(|f| &f.statements)
        .filter(|s| {
            matches!(
                s,
                proverb_erase::Stmt::Assign(
                    _,
                    proverb_erase::Value::Prim(
                        proverb_erase::Op::Add | proverb_erase::Op::Mul,
                        _,
                        _,
                        _
                    )
                )
            )
        })
        .count();
    assert_eq!(
        arithmetic, 2,
        "calculate's add and multiply are each compiled once across its two layouts"
    );
    assert_eq!(
        run_program(&elaborated.program, false, true).unwrap(),
        "returns 42"
    );
    assert_eq!(
        run_native(&elaborated.program, false).unwrap(),
        "returns 42"
    );
    let compiled = Specialized::new(&elaborated.program).unwrap();
    assert_eq!(
        run_program(compiled.program(), true, true).unwrap(),
        "returns 42"
    );
    assert_eq!(run_native(compiled.program(), true).unwrap(), "returns 42");
}

#[test]
fn associated_output_dispatch_executes_in_both_profiles_and_backends() {
    use proverb_resolve::{PackageSource, resolve};
    let source = PackageSource::from_example(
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
    let resolved = resolve(source);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    for release in [false, true] {
        let specialized = if release {
            Some(Specialized::new(&elaborated.program).unwrap())
        } else {
            None
        };
        let program = specialized
            .as_ref()
            .map_or(&elaborated.program, |s| s.program());
        let c = run_program(program, release, true).unwrap();
        let native = run_native(program, release).unwrap();
        assert_eq!(c, "returns 42");
        assert_eq!(c, native);
    }
}

#[test]
fn conditional_associated_outputs_normalize_from_source_to_execution() {
    use proverb_resolve::{PackageSource, resolve};
    let source = PackageSource {
        name: "associated_execution".into(),
        standard: false,
        shown_under: "associated_execution".into(),
        files: vec![(
            "main.prvb".into(),
            r#"
            trait Source { type Item; fn get(&self) -> Self::Item; }
            struct Const { }
            impl Source for Const { type Item = u32; fn get(&self) -> Self::Item { 42 } }
            struct Wrap<T> { value: T }
            impl<T: Source> Source for Wrap<T> {
                type Item = T::Item;
                fn get(&self) -> Self::Item { self.value.get() }
            }
            fn read<T: Source>(value: &T) -> T::Item { value.get() }
            fn main() -> u32 { let value = Wrap { value: Wrap { value: Const { } } }; read(&value) }
        "#
            .into(),
        )],
    };
    let resolved = resolve(vec![source]);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let compiled = Specialized::new(&elaborated.program).unwrap();
    for (profile, program, release) in [
        ("release", compiled.program(), true),
        ("dev", &elaborated.program, false),
    ] {
        assert_eq!(
            run_program(program, release, true).unwrap(),
            "returns 42",
            "{profile} C"
        );
        assert_eq!(
            run_native(program, release).unwrap(),
            "returns 42",
            "{profile} Cranelift"
        );
    }
}

#[test]
fn pointer_sized_and_fixed_width_instances_dispatch_independently() {
    use proverb_resolve::{PackageSource, resolve};
    for width in [
        proverb_target::PointerWidth::W32,
        proverb_target::PointerWidth::W64,
    ] {
        let fixed = format!("u{}", width.bits());
        let signed = format!("i{}", width.bits());
        let source = PackageSource {
            name: "primitive_identity".into(),
            standard: false,
            shown_under: "primitive_identity".into(),
            files: vec![(
                "main.prvb".into(),
                format!(
                    r#"
                trait Flag {{ fn value(&self) -> u32; }}
                impl Flag for usize {{ fn value(&self) -> u32 {{ 42 }} }}
                impl Flag for {fixed} {{ fn value(&self) -> u32 {{ 7 }} }}
                impl Flag for isize {{ fn value(&self) -> u32 {{ 42 }} }}
                impl Flag for {signed} {{ fn value(&self) -> u32 {{ 7 }} }}
                fn read<T: Flag>(x: &T) -> u32 {{ x.value() }}
                fn main() -> u32 {{
                    let x = 1usize; let y = 1{fixed}; let z = -1isize; let w = -1{signed};
                    assert(read(&y) == 7); assert(read(&z) == 42); assert(read(&w) == 7); read(&x)
                }}
            "#
                ),
            )],
        };
        let resolved = resolve(vec![source]);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let target = proverb_target::Target {
            pointer_width: width,
            ..proverb_target::Target::host()
        };
        let checked = proverb_types::check_for_target(&resolved, 1, true, target);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let core = proverb_elab::elaborate(&resolved, &checked, 1);
        assert!(core.diags.is_empty(), "{}", core.render(&resolved));
        let compiled = Specialized::new(&core.program).unwrap();
        for (profile, program, release) in [
            ("dev", &core.program, false),
            ("release", compiled.program(), true),
        ] {
            let checked = proverb_erase::Checked::new(program).unwrap();
            let ir = proverb_erase::erase(&checked, 1).unwrap();
            let c = proverb_backend_c::emit(&ir, &Default::default()).unwrap();
            assert!(c.contains(&format!("CHAR_BIT == {}", width.bits())));
            assert!(c.contains(&format!("uint{}_t", width.bits())));
            // Native execution is only available for the host target. The
            // other target is checked through IR and C emission, with its
            // architecture guard retained, rather than silently retargeted.
            if target != proverb_target::Target::host() {
                continue;
            }
            assert_eq!(
                run_program(program, release, true).unwrap(),
                "returns 42",
                "{fixed} {profile} C"
            );
            assert_eq!(
                run_native(program, release).unwrap(),
                "returns 42",
                "{fixed} {profile} Cranelift"
            );
        }
    }
}

#[test]
fn normalized_declared_bounds_retain_evidence_through_execution() {
    use proverb_resolve::{PackageSource, resolve};
    let source = r#"
        trait Family { type Out; }
        impl Family for bool { type Out = u32; }
        trait Read<A> { fn read(&self) -> u32; }
        impl Read<u32> for bool { fn read(&self) -> u32 { 42 } }
        fn need<T: Read<u32>>(value: &T) -> u32 { value.read() }
        fn forward<T: Read<<bool as Family>::Out>>(value: &T) -> u32 { need(&value) }
        trait Factory { type Out: Read<<bool as Family>::Out>; fn make() -> Self::Out; }
        impl Factory for () { type Out = bool; fn make() -> Self::Out { true } }
        fn make_and_read<F: Factory>() -> u32 { let value = <F as Factory>::make(); need(&value) }
        fn short_make_and_read<F: Factory>() -> u32 { let value = F::make(); need(&value) }
        fn main() -> u32 { let value = true; let answer = forward(&value); assert(answer == 42); assert(make_and_read<()>() == 42); short_make_and_read<()>() }
    "#;
    let resolved = resolve(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let compiled = Specialized::new(&elaborated.program).unwrap();
    for (program, release) in [(compiled.program(), true), (&elaborated.program, false)] {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn self_member_calls_keep_the_implementation_receiver() {
    use proverb_resolve::{PackageSource, resolve};
    let source = r#"
        trait Make<A> { fn make(value: A) -> A { value } }
        struct Wrap<T> { value: T }
        impl<T> Make<T> for Wrap<T> { }
        impl<T> Wrap<T> {
            fn twice(value: T) -> T { Self::make(value) }
            fn own(value: T) -> T { value }
            fn again(value: T) -> T { Self::own(value) }
        }
        trait Constant { fn value() -> u32; fn from_self() -> u32; }
        impl Constant for u32 { fn value() -> u32 { 42 } fn from_self() -> u32 { Self::value() } }
        fn main() -> u32 {
            let x = Wrap::twice(42u32);
            let y = Wrap::again(x);
            assert(y == 42);
            u32::from_self()
        }
    "#;
    let resolved = resolve(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let specialized = Specialized::new(&elaborated.program).unwrap();
    for (program, release) in [(specialized.program(), true), (&elaborated.program, false)] {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn checked_logical_files_erase_in_both_profiles_and_backends() {
    let source = include_str!("../../elab/tests/logical-source.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    assert!(!elaborated.program.logical_definitions.is_empty());
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn abstract_model_certificates_execute_in_both_profiles_and_backends() {
    let source = include_str!("../../elab/tests/generic-proofs.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn model_dependent_trait_evidence_erases_in_both_profiles_and_backends() {
    for source in [
        include_str!("../../elab/tests/generic-logical-models.prvb"),
        include_str!("../../elab/tests/generic-concrete-certificates.prvb"),
        include_str!("../../elab/tests/generic-member-certificates.prvb"),
        include_str!("../../elab/tests/generic-own-operation-contracts.prvb"),
        include_str!("../../elab/tests/generic-max.prvb"),
        include_str!("../../elab/tests/generic-max-u32.prvb"),
        include_str!("../../elab/tests/generic-implementation-laws.prvb"),
        include_str!("../../elab/tests/generic-implementation-contracts.prvb"),
        include_str!("../../elab/tests/generic-implementation-member-contracts.prvb"),
        include_str!("../../elab/tests/generic-implementation-runtime-default.prvb"),
        include_str!("../../elab/tests/generic-implementation-defaults.prvb"),
        include_str!("../../elab/tests/primitive-comparison-contracts.prvb"),
        include_str!("../../elab/tests/generic-recursive-contracts.prvb"),
        include_str!("../../elab/tests/generic-recursive-member.prvb"),
        include_str!("../../elab/tests/generic-mutual-contracts.prvb"),
        include_str!("../../elab/tests/generic-max-method.prvb"),
        include_str!("../../elab/tests/generic-unfold-equations.prvb"),
        include_str!("../../elab/tests/generic-proof-sequence.prvb"),
    ] {
        let resolved =
            proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
        assert!(
            elaborated.diags.is_empty(),
            "{}",
            elaborated.render(&resolved)
        );
        assert!(!elaborated.program.logical_definitions.is_empty());
        let profiles = ExecutionProfiles::new(&elaborated.program);
        for (program, release) in profiles.cases() {
            assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
            assert_eq!(run_native(program, release).unwrap(), "returns 42");
        }
    }
}

#[test]
fn scoped_generic_proofs_execute_with_dictionary_and_specialized_calls() {
    let source = include_str!("../../elab/tests/generic-proof-control.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn joined_generic_proofs_execute_with_dictionary_and_specialized_calls() {
    let source = include_str!("../../elab/tests/generic-proof-join.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn runtime_certificates_use_trait_laws_in_both_profiles_and_backends() {
    let mut count = 0;
    for (_, fixture) in fixtures() {
        if !matches!(
            fixture.name.as_str(),
            "a generic runtime certificate uses its declared logical trait law"
                | "a generic call uses its actual logical witness and callee guarantee"
                | "a concrete runtime certificate selects a checked logical witness"
                | "a concrete-looking logical bound stays abstract in a generic body"
                | "two logical witnesses with the same Nat model retain separate binders"
                | "a typed call after a branch retains its logical evidence binder"
        ) {
            continue;
        }
        let specialized = Specialized::new(&fixture.program).unwrap();
        assert!(specialized.program().generics.is_empty());
        assert!(specialized.program().fns.iter().all(|f| {
            f.typed_postcondition
                .as_ref()
                .is_none_or(|p| p.evidence.is_empty())
        }));
        for (program, release) in [(&fixture.program, false), (specialized.program(), true)] {
            assert_eq!(
                run_program(program, release, true).unwrap(),
                fixture.lean.outcome,
                "{}: C",
                fixture.name
            );
            assert_eq!(
                run_native(program, release).unwrap(),
                fixture.lean.outcome,
                "{}: Cranelift",
                fixture.name
            );
        }
        count += 1;
    }
    assert_eq!(count, 6);
}

#[test]
fn concrete_short_associated_source_executes_in_both_profiles_and_backends() {
    let source = include_str!("../../elab/tests/generic-short-associated.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

// Every generic test compares both LLVM optimization pipelines, independently
// of whether the input used specialization or shared dictionary bodies.
fn run_native(p: &proverb_core::Program, optimized: bool) -> proverb_testkit::Result<String> {
    let cranelift = proverb_testkit::run_cranelift(p, optimized)?;
    for optimize in [false, true] {
        let llvm = proverb_testkit::run_llvm(p, optimize)?;
        assert_eq!(llvm, cranelift, "LLVM optimize={optimize}");
    }
    Ok(cranelift)
}

#[test]
fn nested_generic_proofs_execute_with_dictionary_and_specialized_calls() {
    let source = include_str!("../../elab/tests/generic-proof-forks.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn kept_generic_proofs_execute_with_dictionary_and_specialized_calls() {
    let source = include_str!("../../elab/tests/generic-kept-proofs.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn kept_generic_join_proofs_execute_with_dictionary_and_specialized_calls() {
    let source = include_str!("../../elab/tests/generic-kept-joins.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn historical_generic_proofs_execute_with_dictionary_and_specialized_calls() {
    let source = include_str!("../../elab/tests/generic-historical-proofs.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn generic_kept_loops_execute_with_dictionary_and_specialized_calls() {
    let source = include_str!("../../elab/tests/generic-kept-loops.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn generic_while_conditions_execute_with_dictionary_and_specialized_calls() {
    let source = include_str!("../../elab/tests/generic-while-conditions.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn generic_proof_exports_execute_with_dictionary_and_specialized_calls() {
    let source = include_str!("../../elab/tests/generic-proof-exports.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn generic_compound_captures_execute_with_dictionary_and_specialized_calls() {
    let source = include_str!("../../elab/tests/generic-compound-captures.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn conditional_generic_proofs_execute_with_dictionary_and_specialized_calls() {
    let source = include_str!("../../elab/tests/generic-conditional-proofs.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn compound_generic_conditions_execute_with_dictionary_and_specialized_calls() {
    let source = include_str!("../../elab/tests/generic-compound-conditions.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn aggregate_generic_models_execute_with_dictionary_and_specialized_calls() {
    let source = include_str!("../../elab/tests/generic-struct-models.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn explicit_model_observers_execute_after_checked_unfolding() {
    let source = include_str!("../../elab/tests/logical-struct-models.prvb");
    let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );
    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn ordered_match_arms_execute_the_first_successful_body() {
    for source in [
        include_str!("../../elab/tests/guarded-bool-match.prvb"),
        include_str!("../../elab/tests/guarded-enum-match.prvb"),
        include_str!("../../elab/tests/borrowed-enum-match.prvb"),
        include_str!("../../elab/tests/shared-accessor-payload.prvb"),
        include_str!("../../elab/tests/generic-shared-accessor-payload.prvb"),
        include_str!("../../elab/tests/shared-enum-extraction.prvb"),
        include_str!("../../elab/tests/borrowed-enum-proofs.prvb"),
        include_str!("../../elab/tests/enum-arm-move.prvb"),
        include_str!("../../elab/tests/enum-library-contracts.prvb"),
        include_str!("../../elab/tests/enum-tag-keeps-place.prvb"),
        include_str!("../../elab/tests/ordered-enum-wildcard.prvb"),
    ] {
        let resolved =
            proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
        assert!(
            elaborated.diags.is_empty(),
            "{}",
            elaborated.render(&resolved)
        );
        let profiles = ExecutionProfiles::new(&elaborated.program);
        for (program, release) in profiles.cases() {
            assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
            assert_eq!(run_native(program, release).unwrap(), "returns 42");
        }
    }
}

#[test]
fn generic_field_write_preserves_a_linear_sibling_in_both_profiles() {
    assert_source_returns_42(include_str!("../../elab/tests/generic-record-edit.prvb"));
}

#[test]
fn shared_permission_tuples_erase_in_both_profiles() {
    assert_source_returns_42(include_str!(
        "../../elab/tests/shared-permission-tuples.prvb"
    ));
}

#[test]
fn character_models_and_arm_proofs_erase_in_both_profiles() {
    assert_source_returns_42(include_str!("../../elab/tests/character-match-proofs.prvb"));
}

#[test]
fn using_blocks_keep_their_effects_and_return_values() {
    assert_source_returns_42(include_str!("../../elab/tests/using-block-results.prvb"));
}

#[test]
fn block_conditions_are_distinct_from_their_branches() {
    assert_source_returns_42(include_str!("../../elab/tests/block-conditions.prvb"));
}

#[test]
fn comparisons_and_guarded_matches_run_while_record_fields_are_held() {
    assert_source_returns_42(include_str!("../../elab/tests/open-record-comparison.prvb"));
}

#[test]
fn generic_exchange_and_swap_restore_linear_places() {
    assert_source_returns_42(include_str!(
        "../../elab/tests/generic-linear-exchange.prvb"
    ));
}

#[test]
fn consuming_a_generic_record_proves_the_extracted_field() {
    assert_source_returns_42(include_str!("../../elab/tests/typed-linear-destruct.prvb"));
}

#[test]
fn sibling_tag_matches_keep_guard_order_across_payloads() {
    assert_source_returns_42(include_str!("../../elab/tests/sibling-tag-match.prvb"));
}

#[test]
fn mutable_payload_bindings_edit_the_original_enum() {
    assert_source_returns_42(include_str!("../../elab/tests/mutable-enum-binding.prvb"));
}

#[test]
fn mutable_payload_accessor_can_replace_a_linear_ticket() {
    assert_source_returns_42(include_str!(
        "../../elab/tests/mutable-accessor-payload.prvb"
    ));
}

#[test]
fn mutable_accessor_yield_fact_is_available_before_the_write() {
    assert_source_returns_42(include_str!("../../elab/tests/mutable-accessor-yield.prvb"));
}

#[test]
fn accessor_replaces_parent_with_owned_input_before_yielding() {
    assert_source_returns_42(include_str!("../../elab/tests/accessor-owned-input.prvb"));
}

#[test]
fn accessor_exposes_the_value_inserted_before_yield() {
    assert_source_returns_42(include_str!(
        "../../elab/tests/accessor-inserted-value.prvb"
    ));
}

#[test]
fn conditional_accessor_retains_or_inserts_the_payload() {
    assert_source_returns_42(include_str!(
        "../../elab/tests/accessor-conditional-initialization.prvb"
    ));
}

#[test]
fn boolean_payload_patterns_capture_both_fields_before_a_guard_changes_the_parent() {
    assert_source_returns_42(include_str!("../../elab/tests/sibling-bool-match.prvb"));
}

#[test]
fn guarded_ticket_moves_only_on_success() {
    assert_source_returns_42(include_str!("../../elab/tests/guarded-place-transfer.prvb"));
}

#[test]
fn generic_delivery_runs_only_its_own_guard_before_transfer() {
    assert_source_returns_42(include_str!(
        "../../elab/tests/guarded-generic-transfer.prvb"
    ));
}

#[test]
fn repeated_payload_guards_commit_the_first_successful_arm() {
    assert_source_returns_42(include_str!("../../elab/tests/ordered-guard-transfer.prvb"));
}

#[test]
fn named_guard_checks_the_linear_parent_before_transfer() {
    assert_source_returns_42(include_str!("../../elab/tests/guarded-place-evidence.prvb"));
}

#[test]
fn successful_arm_can_mutate_a_payload_inspected_by_its_guard() {
    assert_source_returns_42(include_str!("../../elab/tests/mutable-after-guard.prvb"));
}

#[test]
fn a_failed_mutating_guard_leaves_the_next_arm_its_own_copy() {
    assert_source_returns_42(include_str!("../../elab/tests/private-guard-copy.prvb"));
}

#[test]
fn same_variant_fallback_binds_its_own_proof_after_a_failed_guard() {
    assert_source_returns_42(include_str!(
        "../../elab/tests/named-guard-fallthrough.prvb"
    ));
}

#[test]
fn a_guard_keeps_the_sign_bits_of_its_private_float_copies() {
    assert_source_returns_42(include_str!("../../elab/tests/float-guard-copy.prvb"));
}

#[test]
fn guards_keep_private_copies_of_generic_and_concrete_aggregates() {
    assert_source_returns_42(include_str!(
        "../../elab/tests/generic-private-guard-copy.prvb"
    ));
}

#[test]
fn bounded_equality_dispatches_to_the_selected_standard_trait() {
    assert_comparison_package_returns_42(include_str!("../../elab/tests/partial-eq-dispatch.prvb"));
}

#[test]
fn concrete_equality_loads_conditional_implementations_from_std() {
    assert_comparison_package_returns_42(include_str!(
        "../../elab/tests/conditional-eq-dispatch.prvb"
    ));
}

fn assert_comparison_package_returns_42(source: &str) {
    use proverb_resolve::{PackageSource, resolve};

    let mut packages = PackageSource::from_example(source);
    packages
        .iter_mut()
        .find(|p| p.name == "std")
        .unwrap()
        .standard = true;
    let resolved = resolve(packages);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(
        elaborated.diags.is_empty(),
        "{}",
        elaborated.render(&resolved)
    );

    let profiles = ExecutionProfiles::new(&elaborated.program);
    for (program, release) in profiles.cases() {
        assert_eq!(run_program(program, release, true).unwrap(), "returns 42");
        assert_eq!(run_native(program, release).unwrap(), "returns 42");
    }
}

#[test]
fn generic_trait_models_follow_each_parameter_at_concrete_calls() {
    assert_source_returns_42(include_str!(
        "../../elab/tests/parametric-implementation-model.prvb"
    ));
}

#[test]
fn associated_runtime_outputs_and_proofs_use_the_selected_implementation() {
    assert_source_returns_42(include_str!(
        "../../elab/tests/mixed-associated-witness.prvb"
    ));
}

#[test]
fn logical_associated_types_erase_after_source_witnesses_are_checked() {
    assert_source_returns_42(include_str!(
        "../../elab/tests/logical-associated-witness.prvb"
    ));
}

#[test]
fn scalar_receiver_snapshots_survive_source_checking_and_erase() {
    assert_source_returns_42(include_str!("../../elab/tests/snapshot-self-witness.prvb"));
}

#[test]
fn record_snapshots_and_enum_snapshot_signatures_erase() {
    assert_source_returns_42(include_str!(
        "../../elab/tests/aggregate-snapshot-witness.prvb"
    ));
}

#[test]
fn enum_snapshot_observers_erase() {
    assert_source_returns_42(include_str!("../../elab/tests/enum-snapshot-observer.prvb"));
}

#[test]
fn enum_snapshot_converts_a_known_payload_without_runtime_code() {
    assert_source_returns_42(include_str!("../../elab/tests/enum-snapshot-capture.prvb"));
}

#[test]
fn enum_snapshot_converts_every_variant_with_checked_evidence() {
    assert_source_returns_42(include_str!("../../elab/tests/opaque-enum-snapshot.prvb"));
}

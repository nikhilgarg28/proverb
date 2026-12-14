use proverb_core::proof_kernel::{CheckedLogicEnv, Term};
use proverb_resolve::{PackageSource, resolve};

#[test]
fn opaque_enum_snapshots_need_evidence_for_each_payload() {
    let source = include_str!("opaque-enum-snapshot.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    for variant in ["Read", "Write"] {
        let weak = source.replace(
            &format!("Packet::{variant}(byte) => byte <= 255"),
            &format!("Packet::{variant}(byte) => byte <= 256"),
        );
        let (_, diagnostics) = elaborate(&weak);
        assert!(
            diagnostics.contains("snapshot without range evidence"),
            "{variant}: {diagnostics}"
        );
    }
    let unrelated = source
        .replace(
            "fn snapshot(packet: &Packet<u8>) needs(@(match packet",
            "fn snapshot(packet: &Packet<u8>, other: &Packet<u8>) needs(@(match other",
        )
        .replace("snapshot(&read);", "snapshot(&read, &read);")
        .replace("snapshot(&write);", "snapshot(&write, &write);")
        .replace("snapshot(&empty);", "snapshot(&empty, &empty);");
    let (_, diagnostics) = elaborate(&unrelated);
    assert!(
        diagnostics.contains("snapshot without range evidence"),
        "{diagnostics}"
    );
}

#[test]
fn concrete_parameter_ranges_are_available_in_typed_bodies() {
    let source = include_str!("scalar-entry-snapshot.prvb");
    let resolved = resolve(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    for width in [32, 64] {
        let target = proverb_target::Target {
            pointer_width: proverb_target::PointerWidth::from_bits(width).unwrap(),
            ..proverb_target::Target::host()
        };
        let checked = proverb_types::check_for_target(&resolved, 1, true, target);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let core = proverb_elab::elaborate(&resolved, &checked, 1);
        assert!(core.diags.is_empty(), "{}", core.render(&resolved));
        proverb_core::check_program(&core.program).unwrap();
    }

    for (invalid, reason) in [
        (
            source.replace("unsigned(snap!(byte));", "prove(byte <= 254);"),
            "byte <= 254",
        ),
        (source.replace("0usize, true)", "0usize, false)"), "P0312"),
    ] {
        let (_, diagnostics) = elaborate(&invalid);
        assert!(diagnostics.contains(reason), "{diagnostics}");
    }
}

#[test]
fn enum_capture_converts_the_known_payload_and_preserves_its_tag() {
    let source = include_str!("enum-snapshot-capture.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let wrong_tag = source.replace(
        "let command = Command::Start",
        "let command = Command::Stop",
    );
    let (_, diagnostics) = elaborate(&wrong_tag);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("is_start(captured)"),
        "{diagnostics}"
    );
    let wrong_value = source.replace("Command::Start(byte)", "Command::Start(0u8)");
    let (_, diagnostics) = elaborate(&wrong_value);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("argument(captured,"),
        "{diagnostics}"
    );
    let stale = source.replace("prove(after === place)", "prove(after === before)");
    let (_, diagnostics) = elaborate(&stale);
    assert!(
        (diagnostics.contains("P0200") || diagnostics.contains("P0312"))
            && diagnostics.contains("after === before"),
        "{diagnostics}"
    );
}

#[test]
fn a_snapshot_binding_cannot_supply_a_runtime_result() {
    let source = "fn f(x: bool) -> bool { let erased = snap!(x); erased }";
    let resolved = resolve(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    let diagnostics = if checked.errors() == 0 {
        let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
        elaborated.render(&resolved)
    } else {
        checked.render(&resolved)
    };
    assert!(
        diagnostics.contains("error[") && diagnostics.contains("erased"),
        "{diagnostics}"
    );
}

#[test]
fn enum_snapshot_matches_keep_payload_types_and_tags() {
    let source = include_str!("enum-snapshot-observer.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let (_, diagnostics) = elaborate(&source.replace("-> Snap<u8>", "-> Snap<u16>"));
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("reading.code"),
        "{diagnostics}"
    );
    let (_, diagnostics) = elaborate(&source.replace("Tagged::Right(true)", "Tagged::Left(true)"));
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("has_left(snap!(other))"),
        "{diagnostics}"
    );
}

#[test]
fn record_snapshots_keep_field_ranges_and_the_version_captured() {
    let source = include_str!("aggregate-snapshot-witness.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let looped = source.replace(
        "    tag;",
        "    tag;\n    loop { let captured = snap!(row); break; }",
    );
    let (checked, diagnostics) = elaborate(&looped);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let wider_field = source.replace(
        "Snap<Row<Leaf>>) -> Snap<u8>",
        "Snap<Row<Leaf>>) -> Snap<u16>",
    );
    let (_, diagnostics) = elaborate(&wider_field);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("s.item.code"),
        "{diagnostics}"
    );

    let (_, diagnostics) =
        elaborate(&source.replace("    tag;", "    tag;\n    prove(row.item.code <= 254);"));
    assert!(
        diagnostics.contains("row.item.code <= 254"),
        "{diagnostics}"
    );

    let stale = source
        .replace("let row = Row", "let mut row = Row")
        .replace(
            "    42\n}",
            r#"
        let old = prove(snap!(row) === snap!(row));
        let previous = Row { item: Leaf { code: 255u8 }, enabled: true };
        row = Row { item: Leaf { code: 255u8 }, enabled: false };
        prove(snap!(row) === snap!(previous)) by old;
        42
    }"#,
        );
    let (_, diagnostics) = elaborate(&stale);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("by old"),
        "{diagnostics}"
    );
}

#[test]
fn record_snapshot_fields_keep_the_source_visibility() {
    let source = "// file: library/store/row.prvb\n\
        pub struct Row { secret: bool }\n\
        // file: library/client.prvb\n\
        use library::store::Row;\n\
        logic fn reveal(s: Snap<Row>) -> bool { s.secret }";
    let (_, diagnostics) = elaborate(source);
    assert!(
        diagnostics.contains("the field `secret` of `Row` is visible only in"),
        "{diagnostics}"
    );
}

#[test]
fn snapshot_annotations_keep_source_type_requirements() {
    let (_, diagnostics) = elaborate(
        "struct Checked<T: Copy> { value: T } struct NonCopy { value: u8 }
         logic fn bad(x: Snap<Checked<NonCopy>>) -> Snap<Checked<NonCopy>> { x }",
    );
    assert!(
        diagnostics.contains("P0225") && diagnostics.contains("does not satisfy `Copy`"),
        "{diagnostics}"
    );
}

#[test]
fn snapshot_receiver_binders_preserve_width_signedness_and_range() {
    let source = include_str!("snapshot-self-witness.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let interface = checked
        .program
        .generics
        .traits
        .iter()
        .find(|t| t.name == "View")
        .unwrap();
    assert!(interface.logical_self_snapshot);
    assert_eq!(interface.logical_models, ["Self"]);
    proverb_core::check_program(&checked.program).unwrap();

    for wrong in ["Snap<u8>", "Snap<i16>", "Int"] {
        let (_, diagnostics) =
            elaborate(&source.replace("image(s: Snap<i8>)", &format!("image(s: {wrong})")));
        assert!(diagnostics.contains("P0200"), "{diagnostics}");
    }
}

#[test]
fn logical_associated_outputs_follow_the_selected_witness() {
    let source = include_str!("logical-associated-witness.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let wrong_output = source.replace(
        "logic fn lift(a: Nat) -> Self::Out { true }",
        "logic fn lift(a: Nat) -> Nat { a }",
    );
    let (_, diagnostics) = elaborate(&wrong_output);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("returns `Nat` here, and `bool`"),
        "{diagnostics}"
    );

    let wrong_witness = source.replace(
        "<u32 as Family>::same(convert<u32>(n))",
        "<u64 as Family>::same(convert<u32>(n))",
    );
    let (_, diagnostics) = elaborate(&wrong_witness);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("convert<u32>(n)"),
        "{diagnostics}"
    );

    // the calls of `convert` that pass its result as an output are the
    // type checker's to reject
    let wrong_abstract_type = source.replace("-> <T as Family>::Out", "-> Nat");
    let diagnostics = rejected(&wrong_abstract_type);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("convert<u32>(n)"),
        "{diagnostics}"
    );
}

#[test]
fn associated_runtime_outputs_keep_their_checked_logical_witness() {
    let source = include_str!("mixed-associated-witness.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let mut invalid = core.program;
    let implementation = invalid
        .generics
        .impls
        .iter_mut()
        .find(|d| {
            d.associated
                .iter()
                .any(|a| a.name == "Out" && a.value == proverb_core::Ty::Bool)
        })
        .unwrap();
    assert!(implementation.logical_witness.is_some());
    implementation.logical_witness = Some(Term::Nat { value: "42".into() });
    assert!(proverb_core::check_program(&invalid).is_err());

    let (_, diagnostics) = elaborate(&source.replace("a.value === a.value", "a.value === 0"));
    assert!(
        diagnostics.contains("P0312") && diagnostics.contains("Self::valid(a)"),
        "{diagnostics}"
    );
}

#[test]
fn source_charter_laws_are_checked_and_available_to_generic_code() {
    let source = include_str!("charter-laws.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let definitions = &core.program.logical_definitions;
    assert!(
        definitions
            .iter()
            .any(|law| law.name == "$source logical concrete")
    );
    assert!(
        definitions
            .iter()
            .any(|law| law.name.starts_with("$source logical witness"))
    );

    // Making valid false keeps the implication law provable from its proof
    // parameter. The otherwise complete implementation fails just at empty.
    let invalid = source
        .lines()
        .filter(|line| !line.starts_with("logic fn concrete()"))
        .collect::<Vec<_>>()
        .join("\n")
        .replace("(0 === 0)", "(0 === 1)");
    let (_, diagnostics) = elaborate(&invalid);
    assert_eq!(diagnostics.matches("error[").count(), 1, "{diagnostics}");
    assert!(
        diagnostics.contains("P0312") && diagnostics.contains("Self::valid(Self::empty())"),
        "{diagnostics}"
    );
}

#[test]
fn standard_lifetime_charter_creates_and_ends_the_same_asset() {
    let app = "use std::lifetime::exercise_charter; fn main() -> u32 { exercise_charter(42) }";
    let body = r#"
pub fn exercise_charter(value: u32) -> u32 {
    let (key, live) = new_live();
    let ended = end_live(key, live);
    let _valid = Deed<State>::validate(&ended);
    value
}
"#;
    let run = |body| elaborate_lifetime_extension(app, body);
    let (program, diagnostics) = run(body);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&program).unwrap();
    assert!(program.generics.impls.iter().any(|implementation| {
        implementation.logical_witness.is_some()
            && implementation
                .application
                .receiver
                .decl_name()
                .is_some_and(|name| name.ends_with("::State"))
    }));

    let (_, diagnostics) = run(&body.replace("validate(&ended)", "validate(&live)"));
    assert!(
        diagnostics.contains("this function uses a deed after transferring it"),
        "{diagnostics}"
    );
}

fn elaborate_lifetime_extension(app: &str, body: &str) -> (proverb_core::Program, String) {
    let mut packages = proverb_resolve::with_std(PackageSource::from_example(app));
    let std = packages.iter_mut().find(|p| p.standard).unwrap();
    let (_, text) = std
        .files
        .iter_mut()
        .find(|(path, _)| path == "lifetime/lifetime.prvb")
        .unwrap();
    text.push('\n');
    text.push_str(body);
    let resolved = resolve(packages);
    let checked = proverb_types::check_with_locals(&resolved, 1);
    let mut diagnostics = format!("{}{}", resolved.render(), checked.render(&resolved));
    let compiled = proverb_elab::elaborate(&resolved, &checked, 1);
    diagnostics.push_str(&compiled.render(&resolved));
    (compiled.program, diagnostics)
}

#[test]
fn standard_lifetime_contract_moves_a_checked_live_stake() {
    let app = "
        use std::lifetime::exercise_checked_lifetime;
        fn main() -> u32 { exercise_checked_lifetime(42) }
    ";
    let body = include_str!("std-lifetime-charter-contract.prvb");
    let (mut program, diagnostics) = elaborate_lifetime_extension(app, body);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&program).unwrap();
    let end = program
        .fns
        .iter()
        .position(|function| function.name.ends_with("::certify_death"))
        .expect("the selected End declaration is emitted");
    let finish_end = &mut program.fns[end];
    assert!(finish_end.body.is_none());
    let reason = finish_end
        .trusted
        .take()
        .expect("End has a recorded reason");
    let missing_trust = proverb_core::check_program(&program).unwrap_err();
    assert!(
        missing_trust.contains("must be marked trusted")
            || missing_trust.contains("invalid typed deed signature"),
        "{missing_trust}"
    );
    let finish_end = &mut program.fns[end];
    finish_end.trusted = Some(reason);
    finish_end.deed_contract.as_mut().unwrap().results[0] =
        proverb_core::proof_kernel::Term::Nat { value: "1".into() };
    let wrong_result = proverb_core::check_program(&program).unwrap_err();
    assert!(wrong_result.contains("certify_death"), "{wrong_result}");

    let end_call = "    let death = end_checked<key>() # {held: alive};";
    let twice = body.replace(
        end_call,
        &format!("{end_call}\n    let second = end_checked<key>() # {{held: alive}};"),
    );
    let (_, diagnostics) = elaborate_lifetime_extension(app, &twice);
    assert!(diagnostics.contains("P0200"), "{diagnostics}");

    let wrong_index = body.replace(
        end_call,
        "    let other # {held: spare} = issue_checked();\n    let death = end_checked<other>() # {held: alive};",
    );
    let (_, diagnostics) = elaborate_lifetime_extension(app, &wrong_index);
    assert!(
        diagnostics.contains("P0224")
            && diagnostics.contains("end_checked<other>()")
            && diagnostics.contains("this argument supplies a different index"),
        "{diagnostics}"
    );

    let same_index = body.replace(
        end_call,
        "    let alias = key;\n    let death = end_checked<alias>() # {held: alive};",
    );
    let (program, diagnostics) = elaborate_lifetime_extension(app, &same_index);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&program).unwrap();

    let wrong = body.replace(
        "    forward_death(key, death)",
        "    let (other, fresh) = new_live();\n    forward_death(other, death)",
    );
    let (_, diagnostics) = elaborate_lifetime_extension(app, &wrong);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("forward_death(other, death)"),
        "{diagnostics}"
    );
}

#[test]
fn a_runtime_record_with_a_lifetime_index_has_a_structural_model() {
    let source = r#"
        use std::lifetime::Lifetime;

        struct Indexed<key: Lifetime> { data: u32 }

        fn take<key: Lifetime>(value: Indexed<key>) -> (out: u32)
            gives(@(model!(out) === 42))
        {
            if value.data == 0u32 { 42u32 } else { 42u32 }
        }

        fn main() -> u32 {
            let n = 0u32;
            using<key> n.lend() as reference {
                let wrapped: Indexed<key> = Indexed { data: reference.get() };
                take(wrapped)
            }
        }
    "#;
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let take = core
        .program
        .generics
        .functions
        .iter()
        .find(|function| function.definition.name == "take")
        .expect("the indexed body is checked");
    assert_eq!(take.definition.lparams, ["key"]);
    assert!(take.definition.typed_postcondition.is_some());
    proverb_core::check_program(&core.program).unwrap();

    let wrong = source.replace("else { 42u32 }", "else { 41u32 }");
    let (_, diagnostics) = elaborate(&wrong);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");

    let wrong_key = source
        .replace(
            "fn main()",
            "fn same<key: Lifetime>(a: Indexed<key>, b: Indexed<key>) -> u32 { take(a) } fn main()",
        )
        .replace(
            "take(wrapped)",
            "let other = 1u32;
         using<different> other.lend() as r {
             let second: Indexed<different> = Indexed { data: r.get() };
             same(wrapped, second)
         }",
        );
    let resolved = resolve(PackageSource::from_example(&wrong_key));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    let diagnostics = checked.render(&resolved);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("same(wrapped, second)"),
        "{diagnostics}"
    );
}

#[test]
fn a_runtime_contract_can_project_a_field_of_an_indexed_record() {
    let source = r#"
        use std::lifetime::Lifetime;

        #[derive(!Discard)]
        struct Indexed<key: Lifetime, T: ?Discard> { data: T }

        fn take<key: Lifetime, T: ?Discard>(value: Indexed<key, T>) -> (out: T)
            gives(@(model!(out) === model!(value).data))
        { let Indexed { data } = value; data }

        fn checked_take<key: Lifetime>(value: Indexed<key, u32>) -> (out: u32)
            needs(@(model!(value).data === 42))
            gives(@(model!(out) === 42))
        { let Indexed { data } = value; data }

        fn forward<key: Lifetime>(value: Indexed<key, u32>) -> u32
            needs(@(model!(value).data === 42))
        { checked_take(value) }

        fn main() -> u32 {
            let n = 42u32;
            using<key> n.lend() as reference {
                let wrapped: Indexed<key, u32> = Indexed {data: n};
                take(wrapped)
            }
        }
    "#;
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let bad = source.replace(
        "{ let Indexed { data } = value; data }\n\n        fn forward",
        "{ let Indexed { data } = value; 41u32 }\n\n        fn forward",
    );
    let (_, diagnostics) = elaborate(&bad);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");

    let bad_requirement = source.replace(
        "needs(@(model!(value).data === 42))\n        { checked_take(value) }",
        "needs(@(model!(value).data === 41))\n        { checked_take(value) }",
    );
    let (_, diagnostics) = elaborate(&bad_requirement);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn a_runtime_contract_checks_a_proof_for_its_lifetime_index() {
    let app = "
        use std::lifetime::{exercise_checked_lifetime, Lifetime, Dead};

        #[derive(!Discard)]
        struct Backing<key: Lifetime, B: ?Discard> { stored: B }

        fn reclaim<key: Lifetime, B: ?Discard>(loan: Backing<key, B>) -> (out: B)
            needs(death: @Dead(key))
            gives(@(model!(out) === model!(loan).stored))
        { let Backing { stored } = loan; stored }

        fn forward<key: Lifetime, B: ?Discard>(loan: Backing<key, B>) -> B
            needs(dead: @Dead(key))
        { reclaim<key, B>(loan) # {death: dead} }

        fn main() -> u32 { exercise_checked_lifetime(42) }
    ";
    let source = include_str!("std-lifetime-charter-contract.prvb").replace(
        "    value\n}",
        "    recover<key>(value) # {death: death}\n}",
    ) + "
        fn recover<key: Lifetime>(value: u32) -> (out: u32)
            needs(death: @Dead(key))
            gives(@(model!(out) === model!(value)))
        { value }
    ";
    let (core, diagnostics) = elaborate_lifetime_extension(app, &source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core).unwrap();
    for name in ["reclaim", "forward"] {
        let f = &core
            .generics
            .functions
            .iter()
            .find(|f| f.definition.name == name)
            .unwrap()
            .definition;
        assert_eq!(f.deed_contract.as_ref().unwrap().index_inputs, ["key"]);
    }
    let wrong = source.replace(
        "    recover<key>(value) # {death: death}",
        "    let other # {held: spare} = issue_checked();
         let other_death = end_checked<other>() # {held: spare};
         recover<key>(value) # {death: other_death}",
    );
    let (_, diagnostics) = elaborate_lifetime_extension(app, &wrong);
    assert!(diagnostics.contains("P0200"), "{diagnostics}");

    let isolated = app
        .replace("exercise_checked_lifetime, ", "")
        .replace("exercise_checked_lifetime(42)", "42");
    let (isolated, diagnostics) = elaborate(&isolated);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&isolated.program).unwrap();
}

#[test]
fn a_runtime_backing_uses_a_returned_logical_index() {
    let app = "use std::lifetime::exercise_checked_lifetime;
        fn main() -> u32 { exercise_checked_lifetime(42) }";
    let source = include_str!("std-lifetime-charter-contract.prvb").replace(
        "    value\n}",
        "    recover<key, u32>(ProofBacking { stored: value }) # {death: death}\n}",
    ) + "
        #[derive(!Discard)]
        struct ProofBacking<key: Lifetime, B: ?Discard> { stored: B }

        fn recover<key: Lifetime, B: ?Discard>(loan: ProofBacking<key, B>) -> (out: B)
            needs(death: @Dead(key))
            gives(@(model!(out) === model!(loan).stored))
        { let ProofBacking { stored } = loan; stored }
    ";
    let (core, diagnostics) = elaborate_lifetime_extension(app, &source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core).unwrap();
}

#[test]
fn exclusive_deed_record_arguments_give_temporary_access_to_their_fields() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-erased-record-exclusive.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let overlap = source
        .replace(
            "fn relay<R: ?Discard + Charter, key: Asset<R>>(right: &mut Right<R>(key))",
            "fn relay<R: ?Discard + Charter, key: Asset<R>>(right: &mut Right<R>(key), shared: &Right<R>(key))",
        )
        .replace("relay<Piece, asset>(&mut right)", "relay<Piece, asset>(&mut right, &right)");
    let (_, diagnostics) = elaborate(&overlap);
    assert!(
        diagnostics.contains("same deed to overlapping arguments"),
        "{diagnostics}"
    );

    let immutable = source.replace("let mut right", "let right");
    let resolved = resolve(PackageSource::from_example(&immutable));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    let diagnostics = checked.render(&resolved);
    assert!(diagnostics.contains("P0210"), "{diagnostics}");
}

#[test]
fn exclusive_deed_arguments_reborrow_and_restore_the_original_stake() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-exclusive-reborrow.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let immutable = source.replace("let (key, mut deed)", "let (key, deed)");
    let resolved = resolve(PackageSource::from_example(&immutable));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    let diagnostics = checked.render(&resolved);
    assert!(diagnostics.contains("P0210"), "{diagnostics}");

    let overlap = source
        .replace(
            "deed: &mut Deed<R>(key, R::empty())",
            "deed: &mut Deed<R>(key, R::empty()), other: &Deed<R>(key, R::empty())",
        )
        .replace(
            "relay<Piece, key>(&mut deed)",
            "relay<Piece, key>(&mut deed, &deed)",
        )
        .replace(
            "validate_loan<R, key>(&mut deed)",
            "validate_loan<R, key>(&mut deed, &deed)",
        );
    let (_, diagnostics) = elaborate(&overlap);
    assert!(
        diagnostics.contains("same deed to overlapping arguments"),
        "{diagnostics}"
    );
}

#[test]
fn typed_source_deed_helpers_borrow_and_forward() {
    let source = r#"
        use std::perm::{Asset, Charter, Deed as Permission};

        logic fn observe<R: ?Discard + Charter>(asset: Asset<R>, value: R)
            needs(deed: &Permission<R>(asset, value)) {}

        logic fn reflexive<R: ?Discard + Charter>(
            asset: Asset<R>, value: R, deed: &Permission<R>(asset, value)
        ) -> @(value === value) { _ }

        logic fn echo<R: ?Discard + Charter>(asset: Asset<R>, value: R, deed: Permission<R>(asset, value))
            -> Permission<R>(asset, value) { deed }

        logic fn forward<R: ?Discard + Charter>(
            asset: Asset<R>, other: Asset<R>, value: R, deed: Permission<R>(asset, value)
        ) -> Permission<R>(asset, value) {
            observe<R>(asset, value) # (&deed);
            echo<R>(asset, value, deed)
        }

        fn main() -> u32 { 42 }
    "#;
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let forward = core
        .program
        .generics
        .functions
        .iter()
        .find(|f| f.definition.name == "forward")
        .unwrap();
    let signature = forward.definition.deed_contract.as_ref().unwrap();
    assert_eq!(signature.needs.len(), 1);
    assert_eq!(signature.gives.len(), 1);
    assert_eq!(signature.needs[0].ty, signature.gives[0]);
    let reflexive = core
        .program
        .generics
        .functions
        .iter()
        .find(|f| f.definition.name == "reflexive")
        .unwrap();
    assert_eq!(
        reflexive
            .definition
            .deed_contract
            .as_ref()
            .unwrap()
            .results
            .len(),
        1
    );
    proverb_core::check_program(&core.program).unwrap();

    let binding = source.replace(
        "echo<R>(asset, value, deed)",
        "let give_back = echo<R>(asset, value, deed); return give_back;",
    );
    let (core, diagnostics) = elaborate(&binding);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let concrete = include_str!("charter-laws.prvb").replace("fn main() -> u32 { 42 }", "")
        + &source.replace("Asset, Charter, Deed", "Asset, Deed")
        + r#"
        logic fn concrete_forward(asset: Asset<Piece>, value: Piece, deed: Permission<Piece>(asset, value))
            -> Permission<Piece>(asset, value) {
            forward<Piece>(asset, asset, value, deed)
        }
        "#;
    let (core, diagnostics) = elaborate(&concrete);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let changed = source.replace("observe<R>(asset, value)", "observe<R>(other, value)");
    let (_, diagnostics) = elaborate(&changed);
    assert!(
        diagnostics.contains("cannot satisfy its deed contract"),
        "{diagnostics}"
    );

    let moved = source.replace(
        "echo<R>(asset, value, deed)",
        "echo<R>(asset, value, deed); deed",
    );
    let (_, diagnostics) = elaborate(&moved);
    assert!(
        diagnostics.contains("uses a deed after transferring it"),
        "{diagnostics}"
    );

    let legacy = source.replace("logic fn observe<R:", "fn observe<R:");
    let (_, diagnostics) = elaborate(&legacy);
    assert!(
        diagnostics.contains("a runtime call inside an erased permission step"),
        "{diagnostics}"
    );
}

#[test]
fn source_deed_calls_bind_checked_logical_results() {
    let source =
        include_str!("charter-laws.prvb").to_string() + include_str!("deed-call-results.prvb");
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    for (invalid, reason) in [
        (
            source.replace("read_proof<R>(asset, value, &deed, same_proof)", "n"),
            "expected `@(..)`, found `Nat`",
        ),
        (
            source.replace(
                "let proof = read_proof<R>(asset, value, &deed, valid);",
                "read_proof<R>(asset, value, &deed, valid); let proof = read_proof<R>(asset, value, &deed, valid);",
            ),
            "discarded logical charter result",
        ),
        (
            source.replace("&deed, 7, seven()", "&deed, n, seven()"),
            "cannot satisfy its deed contract",
        ),
    ] {
        let diagnostics = rejected(&invalid);
        assert!(diagnostics.contains(reason), "{diagnostics}");
    }
}

#[test]
fn source_charter_result_tuples_preserve_logical_dependencies() {
    let source = include_str!("deed-call-tuples.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let stale = source.replace(
        "(saved_asset, n, saved_deed, proof)\n}",
        "(asset, n, saved_deed, proof)\n}",
    );
    let (_, diagnostics) = elaborate(&stale);
    assert!(
        diagnostics.contains("cannot satisfy its deed contract"),
        "{diagnostics}"
    );

    let stale = source.replace(
        "(saved_asset, n, saved_deed, proof)\n}",
        "(saved_asset, 8, saved_deed, proof)\n}",
    );
    let (_, diagnostics) = elaborate(&stale);
    assert!(diagnostics.contains("type does not match"), "{diagnostics}");

    let fabricated = source.to_owned()
        + r#"
        logic fn fabricate<R: ?Discard + Charter>(asset: Asset<R>, value: R)
            -> (at: Asset<R>, share: Permission<R>(at, value)) { (asset, _) }
        "#;
    let (_, diagnostics) = elaborate(&fabricated);
    assert!(
        diagnostics.contains("deed argument other than a named binding"),
        "{diagnostics}"
    );
}

#[test]
fn source_deed_create_checks_the_witness_and_binds_a_fresh_asset() {
    let source = include_str!("deed-create.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let direct = core
        .program
        .generics
        .functions
        .iter()
        .find(|f| f.definition.name == "create_direct")
        .unwrap();
    assert!(
        matches!(&direct.definition.body, Some(proverb_core::Stmt::Block(body))
        if matches!(&body[0], proverb_core::Stmt::DeedStep(step)
            if matches!(step.as_ref(), proverb_core::DeedStep::Create(..))))
    );

    let wrong_carrier = source.replace("Permission<R>::create", "Permission<u32>::create");
    let resolved = resolve(PackageSource::from_example(&wrong_carrier));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    let diagnostic = checked.render(&resolved);
    assert!(diagnostic.contains("expected `u32`"), "{diagnostic}");

    let wrong_asset = source.replace(
        "\n    (second, second_deed)\n",
        "\n    (first, second_deed)\n",
    );
    let (_, diagnostics) = elaborate(&wrong_asset);
    assert!(
        diagnostics.contains("cannot satisfy its deed contract"),
        "{diagnostics}"
    );

    let wrong_proof = source.replace(
        "Permission::create(value, valid)",
        "Permission::create(value, distinct())",
    ) + "logic fn distinct() -> @(0 === 0) { _ }";
    let (_, diagnostics) = elaborate(&wrong_proof);
    assert!(
        diagnostics.contains("does not have the required type"),
        "{diagnostics}"
    );

    let concrete = include_str!("charter-laws.prvb").replace("fn main() -> u32 { 42 }", "")
        + &source.replace("Asset, Charter, Deed", "Asset, Deed")
        + r#"
        logic fn create_concrete() -> (at: Asset<Piece>, deed: Permission<Piece>(at, Piece::empty())) {
            Permission::create(Piece::empty(), concrete())
        }
        "#;
    let (core, diagnostics) = elaborate(&concrete);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn source_deed_primitives_track_the_selected_stake() {
    let source = include_str!("deed-primitives.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    for (wrong, label) in [
        (
            source.replace("&joined, pair_valid", "&joined, left_valid"),
            "unrelated validity",
        ),
        (
            source.replace(
                "Permission::join(left, right)",
                "Permission::join(left, left)",
            ),
            "duplicate owned deed",
        ),
        (
            source.replace(
                "Permission::validate(&revised)",
                "Permission::validate(&joined)",
            ),
            "moved deed",
        ),
        (
            source.replace(
                "Permission::update(joined, c, frame)",
                "Permission::update(joined, c, pair_valid)",
            ),
            "wrong frame proof",
        ),
        (
            source.replace("&left, &right, distinct", "&left, &left, distinct"),
            "wrong disjointness proof",
        ),
    ] {
        let (_, diagnostics) = elaborate(&wrong);
        assert!(diagnostics.contains("P0200"), "{label}: {diagnostics}");
    }
    for extra in [
        r#"
        logic fn unrelated<R: ?Discard + Charter>(
            at: Asset<R>, other: Asset<R>, a: R, b: R,
            left: Permission<R>(at, a), right: Permission<R>(other, b)
        ) -> Permission<R>(at, R::join(a,b)) { Permission::join(left, right) }
        "#,
        r#"
        logic fn wrong_split<R: ?Discard + Charter>(
            at: Asset<R>, a: R, b: R, whole: Permission<R>(at, R::join(a,b))
        ) -> (left: Permission<R>(at, b), right: Permission<R>(at, b)) {
            Permission::split(b, b, whole)
        }
        "#,
        r#"
        logic fn unrelated<R: ?Discard + Charter>(
            at: Asset<R>, other: Asset<R>, a: R, b: R,
            left: &Permission<R>(at, a), right: &Permission<R>(other, b), distinct: @(a !== b)
        ) -> @(R::valid(R::join(a,b))) { Permission::validate_two(&left, &right, distinct) }
        "#,
    ] {
        let (_, diagnostics) = elaborate(&(source.to_owned() + extra));
        assert!(
            diagnostics.contains("cannot satisfy its deed contract"),
            "{diagnostics}"
        );
    }
}

#[test]
fn runtime_source_passes_a_deed_alongside_data() {
    use proverb_core::{DeedStep, Stmt, Ty};

    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-runtime-transfer.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let relay = core.program.fn_("relay_deed").unwrap();
    assert_eq!(relay.params.len(), 1);
    assert_eq!(relay.params[0].ty, Ty::Int(32));
    assert_eq!(relay.ret, Ty::Int(32));
    let contract = relay.deed_contract.as_ref().unwrap();
    assert_eq!(contract.domains.len(), 2);
    assert_eq!(contract.needs[0].ty, contract.gives[0]);

    let Some(Stmt::Block(body)) = &core.program.fn_("main").unwrap().body else {
        panic!("missing runtime caller body");
    };
    assert!(body.iter().any(|statement| matches!(
        statement,
        Stmt::DeedStep(step) if matches!(step.as_ref(), DeedStep::RuntimeCall(..))
    )));

    let generic_caller = source.replace("fn main() -> u32 {", "fn worker<T>() -> u32 {")
        + "\nfn main() -> u32 { worker<u32>() }\n";
    let (core, diagnostics) = elaborate(&generic_caller);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    for (invalid, message) in [
        (
            source.replace("validate(&carried)", "validate(&original)"),
            "uses a deed after transferring it",
        ),
        (
            source.replace(
                "    let (carried, answer) = relay_deed(42, place,",
                "    let (other, second) = Permission<Piece>::create(Piece::empty(), Piece::valid_empty());\n    let (carried, answer) = relay_deed(42, other,",
            ),
            "cannot satisfy a deed call",
        ),
    ] {
        let (_, diagnostics) = elaborate(&invalid);
        assert!(diagnostics.contains(message), "{diagnostics}");
    }
}

#[test]
fn runtime_source_instantiates_a_deed_call_with_data() {
    use proverb_core::{CallTarget, DeedStep, Stmt};

    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-runtime-generic-transfer.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let worker = core
        .program
        .generics
        .functions
        .iter()
        .find(|function| function.definition.name == "worker")
        .unwrap();
    let Some(Stmt::Block(body)) = &worker.definition.body else {
        panic!("missing generic caller body");
    };
    assert!(body.iter().any(|statement| matches!(
        statement,
        Stmt::DeedStep(step) if matches!(
            step.as_ref(),
            DeedStep::RuntimeCallInstance(_, CallTarget::Function(name, types, _), ..)
                if name == "relay_deed" && types.len() == 2
        )
    )));
    proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();

    let old = source.replace("validate(&carried)", "validate(&original)");
    let (_, diagnostics) = elaborate(&old);
    assert!(
        diagnostics.contains("uses a deed after transferring it"),
        "{diagnostics}"
    );
}

#[test]
fn runtime_deed_helpers_check_data_requirements_and_guarantees() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-runtime-contracts.prvb"),
    );
    let (checked, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();
    proverb_core::generics::specialize::Specialized::new(&checked.program).unwrap();

    for invalid in [
        source.replace(
            "forward<Piece>(asset, owned, 42)",
            "forward<Piece>(asset, owned, 7)",
        ),
        source.replace("(n, zero_is_zero(), owned)", "(7, zero_is_zero(), owned)"),
    ] {
        assert_ne!(invalid, source);
        let (_, diagnostics) = elaborate(&invalid);
        assert!(diagnostics.contains("P0312"), "{diagnostics}");
    }
}

#[test]
fn a_runtime_deed_call_returns_named_evidence_for_an_ordinary_proof() {
    let source = include_str!("charter-laws.prvb")
        .replace(
            "fn main() -> u32 { 42 }",
            include_str!("deed-runtime-contracts.prvb"),
        )
        .replace(
            "    let wrapped = Wrapped",
            "    prove(0 === 0) by witness;\n    let wrapped = Wrapped",
        );
    let (checked, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();
    proverb_core::generics::specialize::Specialized::new(&checked.program).unwrap();

    let wrong = source.replace("prove(0 === 0) by witness", "prove(0 === 1) by witness");
    assert_ne!(wrong, source);
    let (_, diagnostics) = elaborate(&wrong);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("witness"),
        "{diagnostics}"
    );
}

#[test]
fn a_runtime_deed_call_shares_the_logical_value_in_its_result_proof() {
    let source = include_str!("charter-laws.prvb")
        .replace(
            "fn main() -> u32 { 42 }",
            include_str!("deed-runtime-contracts.prvb"),
        )
        .replace(
            "r: u32, witness: @(0 === 0), back:",
            "r: u32, index: Nat, other: Nat, witness: @(index === 0), back:",
        )
        .replace(
            "(n, zero_is_zero(), owned)",
            "(n, 0, 1, zero_is_zero(), owned)",
        )
        .replace(
            "let (result, witness, back)",
            "let (result, index, other, witness, back)",
        )
        .replace(
            "    let wrapped = Wrapped",
            "    prove(index === 0) by witness;\n    let wrapped = Wrapped",
        );
    let (checked, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();
    proverb_core::generics::specialize::Specialized::new(&checked.program).unwrap();

    let wrong = source.replace(
        "prove(index === 0) by witness",
        "prove(other === 0) by witness",
    );
    assert_ne!(wrong, source);
    let (_, diagnostics) = elaborate(&wrong);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("witness"),
        "{diagnostics}"
    );
}

#[test]
fn a_runtime_deed_call_accepts_an_ordinary_named_proof_argument() {
    let source = include_str!("charter-laws.prvb")
        .replace(
            "fn main() -> u32 { 42 }",
            include_str!("deed-runtime-contracts.prvb"),
        )
        .replace(
            "owned: Deed<R>(asset, R::empty()), n: u32",
            "owned: Deed<R>(asset, R::empty()), n: u32, proof: @(0 === 0)",
        )
        .replace(
            "let (result, witness, back) = forward<Piece>(asset, owned, 42);",
            "let provided = prove(0 === 0);\n    \
             let (result, witness, back) = forward<Piece>(asset, owned, 42, provided);",
        );
    let (checked, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();
    proverb_core::generics::specialize::Specialized::new(&checked.program).unwrap();

    let wrong = source.replace(
        "let provided = prove(0 === 0)",
        "let provided = prove(1 === 1)",
    );
    assert_ne!(wrong, source);
    let (_, diagnostics) = elaborate(&wrong);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("provided"),
        "{diagnostics}"
    );
}

#[test]
fn a_runtime_function_with_deeds_imports_its_own_checked_proof() {
    let relay = r#"
fn relay<R: ?Discard + Charter>(
    asset: Asset<R>, owned: Deed<R>(asset, R::empty()), n: u32
) -> (r: u32, h: @(0 === 0), back: Deed<R>(asset, R::empty()))
    needs(@(model!(n) === 42))
    gives(@(r === 42))
{
    let provided = prove(0 === 0);
    let (data, proof, deed) = forward<R>(asset, owned, n, provided);
    (data, proof, deed)
}

fn main() -> u32 {
"#;
    let source = include_str!("charter-laws.prvb")
        .replace(
            "fn main() -> u32 { 42 }",
            include_str!("deed-runtime-contracts.prvb"),
        )
        .replace(
            "owned: Deed<R>(asset, R::empty()), n: u32",
            "owned: Deed<R>(asset, R::empty()), n: u32, proof: @(0 === 0)",
        )
        .replace("fn main() -> u32 {", relay)
        .replace(
            "forward<Piece>(asset, owned, 42)",
            "relay<Piece>(asset, owned, 42)",
        );
    let (checked, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();
    proverb_core::generics::specialize::Specialized::new(&checked.program).unwrap();

    let wrong = source.replace(
        "let provided = prove(0 === 0)",
        "let provided = prove(1 === 1)",
    );
    assert_ne!(wrong, source);
    let (_, diagnostics) = elaborate(&wrong);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("provided"),
        "{diagnostics}"
    );
}

#[test]
fn a_deed_helper_passes_its_logical_generic_index_through_the_ledger() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-logical-index.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let observe = core
        .program
        .fns
        .iter()
        .find(|f| f.name == "observe")
        .unwrap();
    assert!(observe.params.is_empty());
    assert!(observe.lparams.is_empty());
    assert_eq!(observe.deed_contract.as_ref().unwrap().domains.len(), 1);
    proverb_core::check_program(&core.program).unwrap();
    proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();

    let wrong = source.replace(
        "    let (answer, carried) = relay<Piece, place>(42, original);",
        "    let (other, spare) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());\n    let (answer, carried) = relay<Piece, other>(42, original);",
    );
    assert_ne!(wrong, source);
    let (_, diagnostics) = elaborate(&wrong);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("cannot satisfy a deed call"),
        "{diagnostics}"
    );
}

#[test]
fn a_logical_wrapper_retains_the_index_in_its_declared_type() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-indexed-wrapper.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    assert!(core.program.structs.iter().all(|decl| decl.name != "Right"));
    for name in ["forward", "observe"] {
        let function = core.program.fns.iter().find(|f| f.name == name).unwrap();
        assert!(function.params.is_empty());
        assert_eq!(function.deed_contract.as_ref().unwrap().domains.len(), 1);
    }
    proverb_core::check_program(&core.program).unwrap();
    proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();

    let other_index = source.replace(
        "    let right: Right(k)",
        "    let (other, spare) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());\n    let right: Right(k)",
    );
    let wrong_result = other_index
        .replace(
            "forward<k: Asset<Piece>>",
            "forward<k: Asset<Piece>, j: Asset<Piece>>",
        )
        .replace("out: Right(k)", "out: Right(j)")
        .replace("forward<k>(right)", "forward<k, other>(right)");
    for (wrong, reason) in [
        (
            other_index.replace("let right: Right(k)", "let right: Right(other)"),
            "cannot prove the deed asset required here",
        ),
        (
            other_index.replace("forward<k>(right)", "forward<other>(right)"),
            "cannot satisfy a deed call",
        ),
        (wrong_result, "cannot satisfy a deed call"),
        (
            other_index.replace(
                "let right = forward<k>(right);",
                "let right: Right(other) = forward<k>(right);",
            ),
            "an explicit type annotation on an existing indexed deed record",
        ),
        (
            other_index.replace(
                "let right = forward<k>(right);",
                "let moved: Right(other) = right; let right = forward<other>(moved);",
            ),
            "cannot prove the deed asset required here",
        ),
    ] {
        assert_ne!(wrong, other_index);
        let (_, diagnostics) = elaborate(&wrong);
        assert!(diagnostics.contains(reason), "{diagnostics}");
    }

    let moved = source.replace(
        "let right = forward<k>(right);",
        "let moved: Right(k) = right; let right = forward<k>(moved);",
    );
    assert_ne!(moved, source);
    let (core, diagnostics) = elaborate(&moved);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let mut through_equality = moved.replace(
        "    observe<k>(right)",
        "    let right = reindex<k, k>(right, same_key(k));\n    observe<k>(right)",
    );
    through_equality.push_str(
        r#"
logic fn same_key(k: Asset<Piece>) -> @(k === k) { _ }

fn reindex<k: Asset<Piece>, j: Asset<Piece>>(right: Right(k), same: @(k === j)) -> Right(j) {
    let moved: Right(j) = right;
    moved
}
"#,
    );
    let (core, diagnostics) = elaborate(&through_equality);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let unrelated = through_equality.replace("same: @(k === j)", "same: @(k === k)");
    assert_ne!(unrelated, through_equality);
    let (_, diagnostics) = elaborate(&unrelated);
    assert!(
        diagnostics.contains("cannot prove the deed asset required here"),
        "{diagnostics}"
    );

    let generic = source
        .replace(
            "perm Right(k: Asset<Piece>)",
            "perm Right<R: ?Discard + Charter>(k: Asset<R>)",
        )
        .replace(
            "owned: Deed<Piece>(k, Piece::empty())",
            "owned: Deed<R>(k, R::empty())",
        )
        .replace("<k: Asset<Piece>>", "<R: ?Discard + Charter, k: Asset<R>>")
        .replace("right: Right(k))", "right: Right<R>(k))")
        .replace("out: Right(k)", "out: Right<R>(k)")
        .replace("let right: Right(k)", "let right: Right<Piece>(k)")
        .replace("Deed<Piece>::validate", "Deed<R>::validate")
        .replace("<k>(right)", "<Piece, k>(right)");
    let (core, diagnostics) = elaborate(&generic);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();
}

#[test]
fn a_runtime_deed_contract_returns_a_live_owned_permission() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-contract-gives.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();

    let borrowed = source
        .replace("needs(held: Deed<R>", "needs(held: &Deed<R>")
        .replace("        let carried = held;\n", "")
        .replace("validate(&carried)", "validate(&held)")
        .replace("# (original)", "# (&original)");
    let (_, diagnostics) = elaborate(&borrowed);
    assert!(
        diagnostics.contains("this return needs a live owned deed"),
        "{diagnostics}"
    );
    let inconsistent = source.replace("        return data;\n", "");
    assert_ne!(inconsistent, source);
    let (_, diagnostics) = elaborate(&inconsistent);
    assert!(
        diagnostics.contains("paths that merge must agree on which deeds are still held"),
        "{diagnostics}"
    );
    let wrong = source.replace(
        "    let data # returned = relay<Piece, key>(42) # (original);",
        "    let (other, unused) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());\n    let data # returned = relay<Piece, other>(42) # (original);",
    );
    assert_ne!(wrong, source);
    let (_, diagnostics) = elaborate(&wrong);
    assert!(
        diagnostics.contains("cannot satisfy a deed call"),
        "{diagnostics}"
    );

    let mut several = source.clone();
    several.push_str(
        r#"
fn choose<k: Asset<Piece>>(data: u32) -> u32
    needs(first: Deed<Piece>(k, Piece::empty()), second: Deed<Piece>(k, Piece::empty()))
    gives(Deed<Piece>(k, Piece::empty()))
{
    data
}
"#,
    );
    let (core, diagnostics) = elaborate(&several);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let choose = core
        .program
        .fns
        .iter()
        .chain(
            core.program
                .generics
                .functions
                .iter()
                .map(|f| &f.definition),
        )
        .find(|f| f.name.ends_with("choose"))
        .expect("lowered choose function");
    assert!(
        matches!(choose.body.as_ref(), Some(proverb_core::Stmt::Block(statements))
        if matches!(statements.last(), Some(proverb_core::Stmt::Ret(_, names)) if names == &["second"]))
    );
}

#[test]
fn runtime_deed_contracts_preserve_owned_permissions_across_loops() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-contract-loops.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();

    for (changed, expected) in [
        (
            source.replace(
                "        continue;",
                "        let carried = held;\n        continue;",
            ),
            "a loop iteration must preserve the deeds held at its start",
        ),
        (
            source.replace("        return data;", "        break;"),
            "exits from a loop must agree on which deeds are still held",
        ),
    ] {
        assert_ne!(changed, source);
        let (_, diagnostics) = elaborate(&changed);
        assert!(diagnostics.contains(expected), "{diagnostics}");
    }
}

#[test]
fn an_unnamed_deed_contract_output_can_satisfy_the_callers_gives() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-contract-unnamed.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();

    let placeholder = source.replace(
        "let value = relay<R, k>(data) # (held);",
        "let value # _ = relay<R, k>(data) # (held);",
    );
    assert_ne!(placeholder, source);
    let (_, diagnostics) = elaborate(&placeholder);
    assert!(diagnostics.is_empty(), "{diagnostics}");

    let escaped = source.replace(
        "    let value = relay<R, k>(data) # (held);",
        "    let value = { let inner = relay<R, k>(data) # (held); inner };",
    );
    assert_ne!(escaped, source);
    let (_, diagnostics) = elaborate(&escaped);
    assert!(
        diagnostics.contains("this return needs a live owned deed"),
        "{diagnostics}"
    );
}

#[test]
fn a_deed_contract_can_find_implicit_inputs_by_exact_type() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-contract-implicit.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();

    let mut consumed = source.replace(
        "    let data = forward<Piece, key>(42);",
        "    let discarded = spend<key>(0);\n    let data = forward<Piece, key>(42);",
    );
    assert_ne!(consumed, source);
    consumed.push_str("\nfn spend<k: Asset<Piece>>(value: u32) -> u32 needs(Deed<Piece>(k, Piece::empty())) { value }\n");
    let borrowed = source.replace("needs(Deed<R>", "needs(&Deed<R>");
    for changed in [consumed, borrowed] {
        assert_ne!(changed, source);
        let (_, diagnostics) = elaborate(&changed);
        assert!(
            diagnostics.contains("no live deed matches this call's required permission"),
            "{diagnostics}"
        );
    }
}

#[test]
fn primitive_contract_lookup_prefers_unnamed_then_newest_without_retry() {
    let fixture = include_str!("deed-contract-selection.prvb");
    let source = include_str!("charter-laws.prvb").replace("fn main() -> u32 { 42 }", fixture);
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let mut no_retry = source.clone();
    no_retry.push_str(
        r#"
fn require_two<k: Asset<Piece>>(data: u32) -> u32
    needs(read: &Deed<Piece>(k, Piece::empty()), take: Deed<Piece>(k, Piece::empty()))
{ data }

fn competing<k: Asset<Piece>>(data: u32) -> u32
    needs(older: &Deed<Piece>(k, Piece::empty()), newer: Deed<Piece>(k, Piece::empty()))
{
    let value = require_two<k>(data);
    value
}
"#,
    );
    let (_, diagnostics) = elaborate(&no_retry);
    assert!(
        diagnostics.contains("no live deed matches this call's required permission"),
        "{diagnostics}"
    );

    let reserved = no_retry.replace(
        "require_two<k>(data)",
        "require_two<k>(data) # (&older, newer)",
    );
    assert_ne!(reserved, no_retry);
    let (_, diagnostics) = elaborate(&reserved);
    assert!(diagnostics.is_empty(), "{diagnostics}");
}

#[test]
fn mutable_primitive_requirements_respect_mutability_and_reserve_explicit_places() {
    let base = include_str!("charter-laws.prvb");
    let relay = base.replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-mutable-contract-reborrow.prvb"),
    );
    let reserved = base.replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-mutable-contract-reserved.prvb"),
    );
    let runtime = base.replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-mutable-runtime-contract.prvb"),
    );
    for source in [&relay, &reserved, &runtime] {
        let (core, diagnostics) = elaborate(source);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }

    for unavailable in [
        relay.replace("let (key, mut deed)", "let (key, deed)"),
        runtime.replace("let (key, mut deed)", "let (key, deed)"),
        reserved.replace(" # { write: &mut later }", ""),
    ] {
        let (_, diagnostics) = elaborate(&unavailable);
        assert!(
            diagnostics.contains("no live deed matches this call's required permission"),
            "{diagnostics}"
        );
    }

    let immutable = reserved.replace("let (older, mut later)", "let (older, later)");
    let (_, diagnostics) = elaborate(&immutable);
    assert!(
        diagnostics.contains("P0210") && diagnostics.contains("borrowed exclusively"),
        "{diagnostics}"
    );
}

#[test]
fn primitive_contracts_use_sparse_named_inputs_and_outputs() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-contract-named.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    for (changed, expected) in [
        (
            source.replace("{take: newer}", "{unknown: newer}"),
            "no contract entry of this name",
        ),
        (
            source.replace("{take: newer}", "{take: newer, take: newer}"),
            "same contract entry is supplied twice",
        ),
        (
            source.replace("{out: returned}", "{unknown: returned}"),
            "no contract entry of this name",
        ),
        (
            source.replace("{second: kept}", "{second: kept, second: other}"),
            "same contract entry is supplied twice",
        ),
    ] {
        assert_ne!(changed, source);
        let (_, diagnostics) = elaborate(&changed);
        assert!(diagnostics.contains(expected), "{diagnostics}");
    }
}

#[test]
fn primitive_contract_indices_come_from_written_deeds() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-contract-named.prvb"),
    );
    let inferred = source
        .replace("retain<k>(data)", "retain(data)")
        .replace("pair<key>(value)", "pair(value)")
        .replace(
            "fn main() -> u32 {",
            r#"
logic fn inspect<k: Asset<Piece>, v: Piece>(t: &Deed<Piece>(k, v))
    -> @(Piece::valid(v)) { Deed<Piece>::validate(&t) }

fn main() -> u32 {"#,
        )
        .replace("Deed<Piece>::validate(&kept)", "inspect(&kept)");
    assert_ne!(source, inferred);
    let (core, diagnostics) = elaborate(&inferred);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let omitted = inferred.replace("retain(data) # {take: newer}", "retain(data)");
    let (_, diagnostics) = elaborate(&omitted);
    assert!(
        diagnostics.contains("does not determine logical parameter `k`"),
        "{diagnostics}"
    );

    let disagreement = inferred.replace(
        "    let result # {second: kept} = pair(value) # {right: older, left: returned};",
        r#"    let (other_key, other) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());
    let result # {second: kept} = pair(value) # {right: other, left: returned};"#,
    );
    assert_ne!(disagreement, inferred);
    let (_, diagnostics) = elaborate(&disagreement);
    assert!(
        diagnostics.contains("written deed arguments disagree on a logical parameter"),
        "{diagnostics}"
    );
}

#[test]
fn erased_deed_helpers_select_and_return_primitive_permissions() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-contract-erased.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();

    let named = source.replace(
        "    forward<Piece, key>();",
        "    let _ # returned = forward<Piece, key>();\n    let proof = Deed<Piece>::validate(&returned);",
    );
    assert_ne!(named, source);
    let (_, diagnostics) = elaborate(&named);
    assert!(diagnostics.is_empty(), "{diagnostics}");

    let borrowed = source.replace("needs(held: Deed<R>", "needs(held: &Deed<R>");
    assert_ne!(borrowed, source);
    let (_, diagnostics) = elaborate(&borrowed);
    assert!(
        diagnostics.contains("this return needs a live owned deed"),
        "{diagnostics}"
    );
}

#[test]
fn an_erased_helper_can_compare_shared_primitive_deed_snapshots() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-unit-snapshot.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let mut moved = source.replace(
        "    let equality = snapshots_agree<Piece, key>(&deed, &deed);",
        "    let spent = spend<key>(0) # (deed);\n    let equality = snapshots_agree<Piece, key>(&deed, &deed);",
    );
    assert_ne!(moved, source);
    moved.push_str("\nfn spend<k: Asset<Piece>>(value: u32) -> u32 needs(Deed<Piece>(k, Piece::empty())) { value }\n");
    let (_, diagnostics) = elaborate(&moved);
    assert!(
        diagnostics.contains("uses a deed after transferring it"),
        "{diagnostics}"
    );

    let false_snapshot = source.replacen("-> @(snap!(a) === ())", "-> @(snap!(a) !== ())", 1);
    assert_ne!(false_snapshot, source);
    let (_, diagnostics) = elaborate(&false_snapshot);
    assert!(diagnostics.contains("cannot prove"), "{diagnostics}");
}

#[test]
fn primitive_deed_snapshot_types_check_their_indices_and_erase() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-snapshot-type.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let wrong_key = source.replacen(
        "Snap<Deed<R>(k, R::empty())>",
        "Snap<Deed<R>(0, R::empty())>",
        1,
    );
    // the type checker types a deed's indices (`perm.deed`)
    let (_, diagnostics) = elaborate(&wrong_key);
    assert!(
        diagnostics.contains("expected `Asset<R>`, found `{integer}`"),
        "{diagnostics}"
    );

    let wrong_value = source.replace("(snap!(a), _)", "(0, _)");
    let (_, diagnostics) = elaborate(&wrong_value);
    assert!(!diagnostics.is_empty());
}

#[test]
fn pure_logic_can_read_shared_copy_logical_inputs() {
    let source = include_str!("pure-shared-logical.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let missing = format!(
        "{source}\nlogic fn missing<T: Logical + Copy>(a: &T, b: &T) -> @(snap!(a) === snap!(b)) {{ _ }}\n"
    );
    let (_, diagnostics) = elaborate(&missing);
    assert!(diagnostics.contains("cannot prove"), "{diagnostics}");

    for (call, error) in [
        ("compare_shared<Nat>(n, n, _)", "P0202"),
        ("compare_shared<Nat>(&mut n, &n, _)", "P0202"),
        ("compare_shared<Nat>(&(n + 0), &n, _)", "P0220"),
    ] {
        let source = source.replace("compare_shared<Nat>(&n, &n, _)", call);
        let (_, diagnostics) = elaborate(&source);
        assert!(diagnostics.contains(error), "{diagnostics}");
    }
}

#[test]
fn a_logical_wrapper_checks_an_index_separate_from_its_deed_asset() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-separate-index.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();

    for wrong in [
        source.replace("forward<7>(right)", "forward<8>(right)"),
        source.replace("observe<7>(right)", "observe<8>(right)"),
        source.replace("check_borrow<7>(&right)", "check_borrow<8>(&right)"),
        source.replace("-> Right(k) {", "-> Right(k + 1) {"),
    ] {
        assert_ne!(wrong, source);
        let (_, diagnostics) = elaborate(&wrong);
        assert!(
            diagnostics.contains("cannot prove the permission index required here"),
            "{diagnostics}"
        );
    }

    let generic = source
        .replace(
            "perm Right(key: Nat)",
            "perm Right<R: ?Discard + Charter>(key: Nat)",
        )
        .replace("asset: Asset<Piece>", "asset: Asset<R>")
        .replace(
            "owned: Deed<Piece>(asset, Piece::empty())",
            "owned: Deed<R>(asset, R::empty())",
        )
        .replace("<k: Nat>", "<R: ?Discard + Charter, k: Nat>")
        .replace("Right(k)", "Right<R>(k)")
        .replace("let right: Right(7)", "let right: Right<Piece>(7)")
        .replace("Deed<Piece>::validate", "Deed<R>::validate")
        .replace("<7>(", "<Piece, 7>(");
    let (core, diagnostics) = elaborate(&generic);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();
}

#[test]
fn an_owned_logical_permission_wrapper_erases_and_retains_its_identity() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-logical-wrapper.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    assert!(core.program.structs.iter().all(|decl| decl.name != "Right"));
    for name in ["establish", "observe"] {
        let function = core.program.fns.iter().find(|f| f.name == name).unwrap();
        assert!(function.params.is_empty());
        assert_eq!(function.ret, proverb_core::Ty::Int(32));
        assert!(function.deed_contract.is_some());
    }
    proverb_core::check_program(&core.program).unwrap();
    proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();

    let lost = source.replace("    observe(right)\n", "    data\n");
    assert_ne!(lost, source);
    let (_, diagnostics) = elaborate(&lost);
    assert!(
        diagnostics.contains("leaves a linear permission unconsumed"),
        "{diagnostics}"
    );
    let leaves_scope = source.replace(
        "    let (data, right) = establish();\n    observe(right)",
        "    { let (data, right) = establish(); }\n    abort!();",
    );
    assert_ne!(leaves_scope, source);
    let (_, diagnostics) = elaborate(&leaves_scope);
    assert!(
        diagnostics.contains("leaves a linear permission unconsumed"),
        "{diagnostics}"
    );

    let duplicate = source
        .split_once("#[derive(Logical, !Discard)]")
        .unwrap()
        .1
        .split_once("fn establish")
        .unwrap()
        .0
        .replace("struct Right", "struct Other");
    let other = source
        .replace(
            "fn observe(right: Right)",
            &format!("#[derive(Logical, !Discard)]{duplicate}fn observe(right: Other)"),
        )
        .replace("let Right { asset, owned }", "let Other { asset, owned }");
    let resolved = resolve(PackageSource::from_example(&other));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let diagnostics = proverb_types::check_with_locals(&resolved, 1).render(&resolved);
    assert!(
        diagnostics.contains("expected `Other`, found `Right`"),
        "{diagnostics}"
    );
}

#[test]
fn a_generic_logical_permission_wrapper_uses_the_declared_charter_witness() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-generic-logical-wrapper.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();
}

#[test]
fn owned_deed_record_storage_preserves_source_proof_boundaries() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-runtime-contracts.prvb"),
    );
    let owned = source
        .replace("record: &Wrapped<R>", "record: Wrapped<R>")
        .replace(
            "    let held = &record.owned;\n    let valid = Deed<R>::validate(&held);",
            "    let mut stored = false;\n    stored = true;\n    \
             let actual = prove(model!(stored) === true);\n    let data = unpack<R>(record);",
        )
        .replace(
            "known<Piece>(&wrapped, result);\n    let consumed = unpack<Piece>(wrapped);",
            "known<Piece>(wrapped, result);",
        );
    let (checked, diagnostics) = elaborate(&owned);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let stale = owned.replace("stored = true;", "stored = false;");
    assert_ne!(stale, owned);
    let (_, diagnostics) = elaborate(&stale);
    assert!(
        diagnostics.contains("model!(stored) === true") && diagnostics.contains("cannot"),
        "{diagnostics}"
    );
}

#[test]
fn runtime_source_checks_charter_calls_before_erasure() {
    use proverb_core::{DeedStep, Stmt};

    let source = include_str!("charter-laws.prvb")
        .replace("fn main() -> u32 { 42 }", include_str!("deed-runtime.prvb"));
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let invoke = core
        .program
        .generics
        .functions
        .iter()
        .find(|f| f.definition.name == "invoke")
        .expect("source runtime function");
    let Some(Stmt::Block(body)) = &invoke.definition.body else {
        panic!("missing runtime function body");
    };
    assert!(matches!(
        body.as_slice(),
        [Stmt::DeedStep(create), Stmt::Var(..), Stmt::Assign(..), Stmt::DeedStep(validate), ..]
            if matches!(create.as_ref(), DeedStep::Create(..))
                && matches!(validate.as_ref(), DeedStep::Validate(..))
    ));

    for (wrong, message) in [
        (
            source.replace("validate(&carried)", "validate(&original)"),
            "uses a deed after transferring it",
        ),
        (
            source.replace("observe<R>(carried_at,", "observe<R>(place,"),
            "cannot satisfy a deed call",
        ),
        (
            source.replace(
                "Permission<R>::create(R::empty(), inspected)",
                "Permission<R>::create(R::empty(), carried_at)",
            ),
            "P0200",
        ),
    ] {
        let (_, diagnostics) = elaborate(&wrong);
        assert!(diagnostics.contains(message), "{diagnostics}");
    }
}

#[test]
fn runtime_snapshots_coexist_with_checked_charter_actions() {
    use proverb_core::Stmt;

    let source = format!(
        "use std::perm::Charter;\n{}",
        include_str!("deed-runtime.prvb")
            .replace("invoke<Piece>(42)", "42")
            .replace(
                "    let saved = value;",
                "    let mut saved = value;\n    let frozen = snap!(saved);",
            )
            .replace(
                "    saved\n",
                "    saved = 42;\n    prove(frozen === snap!(value));\n    saved\n",
            ),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let invoke = core
        .program
        .generics
        .functions
        .iter()
        .find(|f| f.definition.name == "invoke")
        .expect("source runtime function");
    assert!(invoke.definition.typed_postcondition.is_some());
    let Some(Stmt::Block(body)) = &invoke.definition.body else {
        panic!("missing runtime function body");
    };
    assert!(body.iter().any(|s| matches!(s, Stmt::DeedStep(_))));

    let stale = source.replace("frozen === snap!(value)", "frozen === snap!(saved)");
    let (_, diagnostics) = elaborate(&stale);
    assert!(
        diagnostics.contains("P0312") && diagnostics.contains("frozen === snap!(saved)"),
        "{diagnostics}"
    );

    let moved = source.replace("validate(&carried)", "validate(&original)");
    let (_, diagnostics) = elaborate(&moved);
    assert!(
        diagnostics.contains("uses a deed after transferring it"),
        "{diagnostics}"
    );
}

#[test]
fn deed_operands_can_read_scalar_snapshots_at_the_call() {
    use proverb_core::{DeedStep, Stmt};

    let source = format!(
        "use std::perm::Charter;\n{}",
        include_str!("deed-runtime.prvb")
            .replace("invoke<Piece>(42)", "42")
            .replace(
                "fn invoke<R: ?Discard + Charter>(value: u32) -> u32 {",
                "logic fn valid_at<R: ?Discard + Charter>(a: Snap<u32>, b: Snap<u32>, same: @(a === b)) -> @(R::valid(R::empty())) { R::valid_empty() }\n\
                fn invoke<R: ?Discard + Charter>(value: u32, other: u32) -> u32 {",
            )
            .replace(
                "Permission<R>::create(R::empty(), R::valid_empty())",
                "Permission<R>::create(R::empty(), valid_at<R>(snap!(value), snap!((value)), _))",
            ),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let invoke = core
        .program
        .generics
        .functions
        .iter()
        .find(|f| f.definition.name == "invoke")
        .expect("source runtime function");
    let Some(Stmt::Block(body)) = &invoke.definition.body else {
        panic!("missing runtime function body");
    };
    let [Stmt::DeedStep(snapshot), Stmt::DeedStep(create), ..] = body.as_slice() else {
        panic!("missing permission step call with its snapshot: {body:?}");
    };
    assert!(
        matches!(snapshot.as_ref(), DeedStep::Snapshot(name, proverb_core::Ty::Int(32)) if name == "value")
    );
    assert!(matches!(create.as_ref(), DeedStep::Create(..)));

    let different = source.replace("snap!((value))", "snap!(other)");
    let (_, diagnostics) = elaborate(&different);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn permission_step_calls_can_use_a_locally_bound_snapshot_after_assignment() {
    use proverb_core::{DeedStep, Place, Stmt};

    let source = r#"
        use std::perm::{Asset, Charter, Deed};
        logic fn valid_at<R: ?Discard + Charter>(
            a: Snap<u32>, b: Snap<u32>, same: @(a === b)
        ) -> @(R::valid(R::empty())) { R::valid_empty() }

        fn worker<R: ?Discard + Charter>(entry: u32, replacement: u32) -> u32 {
            let mut current = entry;
            let frozen = snap!(current);
            current = replacement;
            let (at, deed) = Deed<R>::create(R::empty(), valid_at<R>(frozen, frozen, _));
            prove(frozen === snap!(entry));
            current
        }
        fn main() -> u32 { 42 }
    "#;
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let worker = core
        .program
        .generics
        .functions
        .iter()
        .find(|f| f.definition.name == "worker")
        .expect("source runtime function");
    let Some(Stmt::Block(body)) = &worker.definition.body else {
        panic!("missing runtime function body");
    };
    let read = body
        .iter()
        .position(|stmt| {
            matches!(stmt, Stmt::DeedStep(step)
        if matches!(step.as_ref(), DeedStep::Snapshot(name, _) if name == "current"))
        })
        .unwrap();
    let replace = body
        .iter()
        .rposition(|stmt| {
            matches!(stmt, Stmt::Assign(Place::Loc(name), _)
        if name == "current")
        })
        .unwrap();
    assert!(read < replace, "the snapshot must precede the replacement");

    let changed = source.replace("frozen, frozen, _", "frozen, snap!(current), _");
    let (_, diagnostics) = elaborate(&changed);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn a_deed_validation_result_is_an_ordinary_proof() {
    use proverb_core::{DeedStep, Stmt};

    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-proof-runtime.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let worker = &core
        .program
        .generics
        .functions
        .iter()
        .find(|f| f.definition.name == "worker")
        .unwrap()
        .definition;
    assert!(worker.typed_postcondition.is_some());
    let Some(Stmt::Block(body)) = &worker.body else {
        panic!("missing worker body");
    };
    assert!(body.iter().any(|stmt| matches!(stmt, Stmt::DeedStep(step)
        if matches!(step.as_ref(), DeedStep::ValidateProof(..)))));
    let specialized = proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();
    assert!(specialized.retains_charter_proofs());
    let error = proverb_core::check_program(specialized.program()).unwrap_err();
    assert!(
        error.contains("requires a checked Charter interface"),
        "{error}"
    );

    let wrong = source.replace("prove(R::valid(R::empty()))", "prove(0 === 1)");
    let (_, diagnostics) = elaborate(&wrong);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("the expression is `valid`"),
        "{diagnostics}"
    );
}

#[test]
fn a_combined_validation_result_is_an_ordinary_proof() {
    use proverb_core::{DeedStep, Stmt};

    let source = include_str!("deed-pair-proof-runtime.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let main = core.program.fns.iter().find(|f| f.name == "main").unwrap();
    let Some(Stmt::Block(body)) = &main.body else {
        panic!("missing main body");
    };
    assert!(body.iter().any(|stmt| matches!(stmt, Stmt::DeedStep(step)
        if matches!(step.as_ref(), DeedStep::ValidateTwoProof(..)))));
    let specialized = proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();
    assert!(specialized.retains_charter_proofs());

    let forged = source.replace(
        "prove(Flag::valid(Flag::join(Flag::Off, Flag::On)))",
        "prove(0 === 1)",
    );
    let (_, diagnostics) = elaborate(&forged);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("the expression is `valid`"),
        "{diagnostics}"
    );
}

#[test]
fn charter_validation_proofs_keep_the_snapshot_at_the_read() {
    use proverb_core::{DeedProof, DeedStep, Stmt};

    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-captured-proof-runtime.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();
    let worker = &core
        .program
        .generics
        .functions
        .iter()
        .find(|f| f.definition.name == "worker")
        .unwrap()
        .definition;
    let Some(Stmt::Block(body)) = &worker.body else {
        panic!("missing worker body");
    };
    let captured = body
        .iter()
        .find_map(|statement| match statement {
            Stmt::DeedStep(step) => match step.as_ref() {
                DeedStep::CaptureSnapshot(place, _, capture) if place == "current" => Some(capture),
                _ => None,
            },
            _ => None,
        })
        .expect("the snapshot is tied to its source read");
    assert!(body.iter().any(|statement| matches!(statement, Stmt::DeedStep(step)
        if matches!(step.as_ref(), DeedStep::ValidateProof(_, _, DeedProof::Captured{ captures, .. })
            if captures.as_slice() == [captured.clone()]))));

    let stale = source.replace(
        "stake<R>(frozen))) by valid",
        "stake<R>(snap!(current)))) by valid",
    );
    let (_, diagnostics) = elaborate(&stale);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("`valid`"),
        "{diagnostics}"
    );
}

#[test]
fn charter_creation_uses_an_ordinary_checked_proof() {
    use proverb_core::{DeedProof, DeedStep, Stmt};

    let fixture = include_str!("deed-captured-proof-runtime.prvb").replace(
        "    let (at, deed) = Deed<R>::create(stake<R>(frozen), valid_at<R>(frozen));\n    current = replacement;",
        "    let established = prove(R::valid(stake<R>(frozen))) by valid_at<R>(frozen);\n    current = replacement;\n    let (at, deed) = Deed<R>::create(stake<R>(frozen), established);",
    );
    assert!(fixture.contains("let established"));
    let source = include_str!("charter-laws.prvb").replace("fn main() -> u32 { 42 }", &fixture);
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let specialized = proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();
    assert!(specialized.retains_charter_proofs());
    let worker = &core
        .program
        .generics
        .functions
        .iter()
        .find(|f| f.definition.name == "worker")
        .unwrap()
        .definition;
    let Some(Stmt::Block(body)) = &worker.body else {
        panic!("missing worker body");
    };
    let expected = body
        .iter()
        .find_map(|stmt| match stmt {
            Stmt::DeedStep(step) => match step.as_ref() {
                DeedStep::CaptureSnapshot(place, _, name) if place == "current" => Some(name),
                _ => None,
            },
            _ => None,
        })
        .expect("the original snapshot was retained");
    assert!(
        body.iter()
            .any(|statement| matches!(statement, Stmt::DeedStep(step)
        if matches!(step.required_proof(), Some((_, DeedProof::Captured { captures, .. }))
            if captures.as_slice() == [expected.clone()])))
    );

    let stale = source.replace(
        "stake<R>(frozen), established",
        "stake<R>(snap!(current)), established",
    );
    let (_, diagnostics) = elaborate(&stale);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("`established`"),
        "{diagnostics}"
    );

    let unrelated = source.replace(
        "prove(R::valid(stake<R>(frozen))) by valid_at<R>(frozen)",
        "prove(0 === 0)",
    );
    let (_, diagnostics) = elaborate(&unrelated);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("`established`"),
        "{diagnostics}"
    );
}

#[test]
fn charter_proofs_follow_branch_local_bindings_and_joined_captures() {
    let fixture = include_str!("deed-branch-proof-runtime.prvb");
    let source = include_str!("charter-laws.prvb").replace("fn main() -> u32 { 42 }", fixture);
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let specialized = proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();
    assert!(specialized.retains_charter_proofs());

    // The pure proof and its capture can also cross an explicit proof-value
    // join before the ledger derives the requirement at the deed operation.
    let joined = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-joined-proof-runtime.prvb"),
    );
    let (core, diagnostics) = elaborate(&joined);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let stale = source.replace(
        "stake<R>(frozen), established",
        "stake<R>(snap!(current)), established",
    );
    let (_, diagnostics) = elaborate(&stale);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("`established`"),
        "{diagnostics}"
    );

    let sibling = source.replace(
        "    } else {\n        current",
        "    } else {\n        prove(R::valid(stake<R>(frozen)));\n        current",
    );
    let (_, diagnostics) = elaborate(&sibling);
    assert!(
        diagnostics.contains("P0312") && diagnostics.contains("R::valid(stake<R>(frozen))"),
        "{diagnostics}"
    );
}

#[test]
fn typed_deed_bindings_require_equal_indices_and_consume_the_source() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-transfer.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();

    let missing = source.replace(
        "same_asset: @(asset === other)",
        "same_asset: @(asset === asset)",
    );
    let (_, diagnostics) = elaborate(&missing);
    assert!(
        diagnostics.contains("P0312") && diagnostics.contains("deed asset"),
        "{diagnostics}"
    );

    let reused = source.replace("(forwarded, data)", "(renamed, data)");
    let (_, diagnostics) = elaborate(&reused);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("after transferring"),
        "{diagnostics}"
    );
}

#[test]
fn runtime_deed_calls_return_checked_dependent_logical_results() {
    let fixture = include_str!("deed-call-logical-results.prvb");
    let source = include_str!("charter-laws.prvb").replace("fn main() -> u32 { 42 }", fixture);
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();

    let wrong = source.replace(
        "(value, valid, owned, number)",
        "(R::empty(), valid, owned, number)",
    );
    let (_, diagnostics) = elaborate(&wrong);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("`valid`"),
        "{diagnostics}"
    );
}

#[test]
fn runtime_deed_calls_replay_their_data_effects_in_certified_bodies() {
    let fixture = include_str!("deed-call-proof-replay.prvb");
    let source = include_str!("charter-laws.prvb").replace("fn main() -> u32 { 42 }", fixture);
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let specialized = proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();
    assert!(specialized.retains_charter_proofs());

    let stale = source.replace(
        "snap!(current) === snap!(current)",
        "snap!(current) === before",
    );
    let (_, diagnostics) = elaborate(&stale);
    assert!(
        diagnostics.contains("P0312") && diagnostics.contains("snap!(current) === before"),
        "{diagnostics}"
    );

    let straight_line = source
        .replace("    let mut repeat = true;\n    loop {\n", "")
        .replace(
            "        if repeat { repeat = false; continue; }\n        break;\n    }\n",
            "",
        )
        .replace("        prove(R::valid(R::empty())) by valid;\n", "");
    let (core, diagnostics) = elaborate(&straight_line);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn a_certified_loop_uses_the_proof_for_each_deed_operation() {
    let fixture = include_str!("deed-loop-proof-runtime.prvb");
    let source = include_str!("charter-laws.prvb").replace("fn main() -> u32 { 42 }", fixture);
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let specialized = proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();
    assert!(specialized.retains_charter_proofs());

    let stale = source.replace(
        "stake<R>(frozen), established",
        "stake<R>(snap!(current)), established",
    );
    let (_, diagnostics) = elaborate(&stale);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("`established`"),
        "{diagnostics}"
    );

    let escaped = source
        .replace(
            "    loop {\n        let frozen = snap!(current);",
            "    let frozen = snap!(current);\n    loop {",
        )
        .replace(
            "    current\n}",
            "    prove(R::valid(stake<R>(frozen)));\n    current\n}",
        );
    let (_, diagnostics) = elaborate(&escaped);
    assert!(
        diagnostics.contains("P0312") && diagnostics.contains("R::valid(stake<R>(frozen))"),
        "{diagnostics}"
    );

    let ledger_proof = source
        .replace(
            "        let established = prove(R::valid(stake<R>(frozen))) by valid_at<R>(frozen);\n",
            "",
        )
        .replace("frozen), established", "frozen), valid_at<R>(frozen)")
        .replace("        prove(R::valid(stake<R>(frozen))) by valid;\n", "");
    let (core, diagnostics) = elaborate(&ledger_proof);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn local_deed_records_pack_proved_indices_and_return_their_fields() {
    use proverb_core::Ty;

    let source = include_str!("charter-laws.prvb")
        .replace("fn main() -> u32 { 42 }", include_str!("deed-record.prvb"));
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let record = core
        .program
        .structs
        .iter()
        .find(|shape| shape.name == "Wrapped")
        .unwrap();
    assert_eq!(record.fields, [("number".to_owned(), Ty::Int(32))]);
    assert!(record.linear);

    let wrong_index = source.replace("same: @(asset === requested)", "same: @(asset === asset)");
    let (_, diagnostics) = elaborate(&wrong_index);
    assert!(
        diagnostics.contains("P0312") && diagnostics.contains("asset of `owned`"),
        "{diagnostics}"
    );

    let moved = source.replace(
        "    let Wrapped { asset: saved_asset",
        "    let stale = Deed<Piece>::validate(&owned);\n    let Wrapped { asset: saved_asset",
    );
    let (_, diagnostics) = elaborate(&moved);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("after transferring"),
        "{diagnostics}"
    );
}

#[test]
fn owned_deed_records_move_with_their_fields() {
    let source = include_str!("charter-laws.prvb")
        .replace("fn main() -> u32 { 42 }", include_str!("deed-record.prvb"))
        .replace(
            "    let Wrapped { asset: saved_asset, owned: saved, number } = wrapped;",
            "    let forwarded = wrapped;\n    let Wrapped { asset: saved_asset, owned: saved, number } = forwarded;",
        );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let reused = source.replace(
        "    let forwarded = wrapped;",
        "    let forwarded = wrapped;\n    let stale = wrapped;",
    );
    let (_, diagnostics) = elaborate(&reused);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("unavailable deed record"),
        "{diagnostics}"
    );
}

#[test]
fn ordinary_calls_pass_and_return_owned_deed_records() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-record-call.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let reused = source.replace(
        "    let replaced = replace_record(forwarded, 42);",
        "    let stale = forward_record(wrapped);\n    let replaced = replace_record(forwarded, 42);",
    );
    let (_, diagnostics) = elaborate(&reused);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("unavailable deed record"),
        "{diagnostics}"
    );

    let wrong_asset = source.replace(
        "asset: fresh, owned: new_deed",
        "asset: fresh, owned: old_deed",
    );
    let (_, diagnostics) = elaborate(&wrong_asset);
    assert!(
        diagnostics.contains("P0312") && diagnostics.contains("asset of `old_deed`"),
        "{diagnostics}"
    );
}

#[test]
fn generic_payload_deed_records_move_and_check_their_fields() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-record-generic.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let reused = source.replace(
        "    let forwarded = forward<bool, Payload>(moved, false);",
        "    let forwarded = forward<bool, Payload>(moved, false);\n    let reused = forward<bool, Payload>(moved, false);",
    );
    let (_, diagnostics) = elaborate(&reused);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("unavailable deed record"),
        "{diagnostics}"
    );

    let wrong_asset = source.replace(
        "    let wrapped = Wrapped { stake: Piece::empty(), asset, owned, value };",
        "    let (other, unused) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());\n    let wrapped = Wrapped { stake: Piece::empty(), asset: other, owned, value };",
    );
    let (_, diagnostics) = elaborate(&wrong_asset);
    assert!(
        diagnostics.contains("P0312") && diagnostics.contains("asset of `owned`"),
        "{diagnostics}"
    );
}

#[test]
fn generic_charter_deed_records_keep_the_selected_witness_and_asset() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-record-generic-carrier.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let wrong_asset = source.replace(
        "    let wrapped = Wrapped { asset, owned, value };",
        "    let (other, unused) = Deed<R>::create(R::empty(), R::valid_empty());\n    let wrapped = Wrapped { asset: other, owned, value };",
    );
    let (_, diagnostics) = elaborate(&wrong_asset);
    assert!(
        diagnostics.contains("P0312") && diagnostics.contains("asset of `owned`"),
        "{diagnostics}"
    );
}

#[test]
fn mixed_results_transfer_the_record_and_independent_proof_and_deed() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-record-mixed-result.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let unrelated = source
        .replace(
            "fn bundle<",
            "logic fn unrelated() -> @(0 === 0) { _ }\n\nfn bundle<",
        )
        .replace(
            "(origin, extra, wrapped, R::valid_empty())",
            "(origin, extra, wrapped, unrelated())",
        );
    let (_, diagnostics) = elaborate(&unrelated);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("unrelated()"),
        "{diagnostics}"
    );
}

#[test]
fn erased_charter_steps_can_borrow_logical_records() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-erased-record-borrow.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let bad_mode = source.replace("certify<R>(&right)", "certify<R>(right)");
    let resolved = resolve(PackageSource::from_example(&bad_mode));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let diagnostics = proverb_types::check_with_locals(&resolved, 1).render(&resolved);
    assert!(diagnostics.contains("P0202"), "{diagnostics}");

    let used_as_term = source.replace(
        "-> @(R::valid(R::empty())) { certify<R>(&right) }",
        "-> @(certify<R>(&right) === certify<R>(&right)) { _ }",
    );
    assert_ne!(used_as_term, source);
    let (_, diagnostics) = elaborate(&used_as_term);
    assert!(
        diagnostics.contains("is a permission step"),
        "{diagnostics}"
    );

    let indexed = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-indexed-wrapper.prvb"),
    );
    let indexed = indexed
        .replace(
            "fn main() -> u32 {",
            r#"logic fn certify<k: Asset<Piece>>(right: &Right(k)) -> @(Piece::valid(Piece::empty())) {
    Deed<Piece>::validate(&right.owned)
}

fn main() -> u32 {"#,
        )
        .replace("    observe<k>(right)", "    let valid = certify<k>(&right);\n    observe<k>(right)");
    let (core, diagnostics) = elaborate(&indexed);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let wrong_index = indexed.replace(
        "    let valid = certify<k>(&right);",
        "    let (other, unused) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());\n    let valid = certify<other>(&right);",
    );
    let (_, diagnostics) = elaborate(&wrong_index);
    assert!(diagnostics.contains("P0200"), "{diagnostics}");
}

#[test]
fn erased_charter_steps_transfer_owned_logical_records() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-erased-record-owned.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let reused = source.replace(
        "    let checked = relay<Piece>(returned);",
        "    let checked = relay<Piece>(returned);\n    let repeated = relay<Piece>(right);",
    );
    assert_ne!(reused, source);
    let (_, diagnostics) = elaborate(&reused);
    assert!(
        diagnostics.contains("uses an unavailable deed record"),
        "{diagnostics}"
    );

    let indexed = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-indexed-wrapper.prvb"),
    );
    let indexed = indexed.replace("fn forward<k:", "logic fn forward<k:");
    let (core, diagnostics) = elaborate(&indexed);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let different_result = indexed
        .replace("logic fn forward<k: Asset<Piece>>(right: Right(k)) -> (out: Right(k))",
            "logic fn forward<k: Asset<Piece>, other: Asset<Piece>>(right: Right(k)) -> (out: Right(other))")
        .replace("let right = forward<k>(right);", "let right = forward<k, k>(right);");
    assert_ne!(different_result, indexed);
    let (_, diagnostics) = elaborate(&different_result);
    assert!(
        diagnostics.contains("this helper cannot satisfy its deed contract"),
        "{diagnostics}"
    );
}

#[test]
fn erased_charter_steps_construct_indexed_permission_records() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-erased-record-construct.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let different_asset = source.replace(
        "    let right: Right<R>(key) = Right { owned };",
        "    let (other, borrowed) = Deed<R>::create(R::empty(), R::valid_empty());\n    let right: Right<R>(key) = Right { owned: borrowed };",
    );
    assert_ne!(different_asset, source);
    let (_, diagnostics) = elaborate(&different_asset);
    assert!(
        diagnostics.contains("cannot prove the deed asset"),
        "{diagnostics}"
    );
}

#[test]
fn erased_charter_steps_check_proof_requirements() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-erased-proof-needs.prvb"),
    );
    let call = "confirm<key, 42>() # {held: &deed, evidence: answer()}";
    for source in [
        source.clone(),
        source.replace(call, "confirm<key, 42>() # (answer(), &deed)"),
    ] {
        let (core, diagnostics) = elaborate(&source);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }

    let wrong_explicit = source.replace("confirm<key, 42>()", "confirm<key, 41>()");
    let (_, diagnostics) = elaborate(&wrong_explicit);
    assert!(diagnostics.contains("type does not match"), "{diagnostics}");

    let missing = source.replace(call, "confirm<key, 41>() # {held: &deed}");
    assert_ne!(missing, source);
    let (_, diagnostics) = elaborate(&missing);
    assert!(
        diagnostics.contains("cannot prove this permission step call's requirement"),
        "{diagnostics}"
    );
}

#[test]
fn erased_charter_steps_supply_checked_proof_contract_results() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-erased-proof-gives.prvb"),
    );
    let named = source
        .replace(
            "let _ # {returned: owned}",
            "let _ # {valid: certified, returned: owned}",
        )
        .replace(
            "replay<k>() # {held: &owned}",
            "replay<k>() # {held: &owned, valid: certified}",
        );
    let positional = source.replace("let _ # {returned: owned}", "let _ # (_, owned)");
    for source in [&source, &named, &positional] {
        let (core, diagnostics) = elaborate(source);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }

    let false_result = source.replace(
        "gives(valid: @(Piece::valid(Piece::empty()))",
        "gives(valid: @(0 === 1)",
    );
    assert_ne!(false_result, source);
    let (_, diagnostics) = elaborate(&false_result);
    assert!(
        diagnostics.contains("cannot prove this permission step's result contract"),
        "{diagnostics}"
    );

    let visible = source
        .replace(
            "fn main() -> u32 {",
            r#"logic fn inspect<k: Asset<Piece>>(held: &Deed<Piece>(k, Piece::empty()))
    gives(valid: @(Piece::valid(Piece::empty())))
{
    let checked = Deed<Piece>::validate(&held);
}

fn main() -> u32 {"#,
        )
        .replace(
            "    let checked = relay<key>() # {held: deed};",
            "    inspect<key>(&deed);\n    let checked = replay<key>() # {held: &deed};",
        );
    let (core, diagnostics) = elaborate(&visible);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let runtime_proof = source.replace(
        "    let checked = relay<key>() # {held: deed};",
        "    let _ # {valid: certified, returned: back} = carry<key>() # {held: deed};\n    prove(Piece::valid(Piece::empty())) by certified;\n    let checked = relay<key>() # {held: back};",
    );
    assert_ne!(runtime_proof, source);
    let (core, diagnostics) = elaborate(&runtime_proof);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let hidden = visible.replace("    inspect<key>(&deed);", "    { inspect<key>(&deed); }");
    assert_ne!(hidden, visible);
    let (_, diagnostics) = elaborate(&hidden);
    assert!(
        diagnostics.contains("cannot prove this permission step call's requirement"),
        "{diagnostics}"
    );
}

#[test]
fn erased_charter_steps_read_shared_permission_state() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-erased-record-state.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let wrong_state = source.replace("    right.count\n", "    right.count + 1\n");
    assert_ne!(wrong_state, source);
    let (_, diagnostics) = elaborate(&wrong_state);
    assert!(
        diagnostics.contains("cannot prove this permission step's result contract"),
        "{diagnostics}"
    );

    let needs_state = source
        .replace("(right: &Right<R>(key))", "(right: &Right<R>(key), expected: Nat)")
        .replace(
            "-> (value: Nat) gives(",
            "-> (value: Nat) needs(@(right.count === expected)) gives(",
        )
        .replace(
            "    let (key, right) = make<Piece>(42);",
            "    let (key, owned) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());\n    let right: Right<Piece>(key) = Right { count: 42, owned };",
        )
        .replace("read<Piece, key>(&right)", "read<Piece, key>(&right, 42)");
    let (core, diagnostics) = elaborate(&needs_state);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let wrong_needs = needs_state.replace(
        "read<Piece, key>(&right, 42)",
        "read<Piece, key>(&right, 41)",
    );
    let (_, diagnostics) = elaborate(&wrong_needs);
    assert!(
        diagnostics.contains("cannot prove this permission step call's requirement"),
        "{diagnostics}"
    );

    let proof_field = source
        .replace("    count: Nat,\n", "    count: Nat,\n    evidence: @(count === 42),\n")
        .replace("(count: Nat) -> (key:", "(count: Nat, evidence: @(count === 42)) -> (key:")
        .replace("Right { count, owned }", "Right { count, evidence, owned }")
        .replace(
            "fn main() -> u32 {",
            r#"logic fn answer() -> @(42 === 42) { _ }

logic fn certify<R: ?Discard + Charter, key: Asset<R>>(right: &Right<R>(key))
    -> @(right.count === 42) { right.evidence }

fn main() -> u32 {"#,
        )
        .replace("make<Piece>(42)", "make<Piece>(42, answer())")
        .replace("    let observed = read<Piece, key>(&right);", "    let checked = certify<Piece, key>(&right);\n    let observed = read<Piece, key>(&right);");
    let (core, diagnostics) = elaborate(&proof_field);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn an_erased_record_snapshot_keeps_checked_logical_fields() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-erased-record-snapshot.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let unrelated = source
        .replace("evidence: @(count === 42)", "evidence: @(count === count)")
        .replace(
            "snap!(value) === snap!(value)",
            "snap!(value) === snap!(other)",
        );
    let (_, diagnostics) = elaborate(&unrelated);
    assert!(diagnostics.contains("cannot prove"), "{diagnostics}");

    let other_index = source
        .replace("key: Asset<R>>(", "key: Asset<R>, other_key: Asset<R>>(")
        .replace(
            "other: &CapturedRight<R>(key)",
            "other: &CapturedRight<R>(other_key)",
        )
        .replace(
            "snap!(value) === snap!(value)",
            "snap!(value) === snap!(other)",
        )
        .replace(
            "inspect<Piece, key>(&value, &value)",
            "inspect<Piece, key, key>(&value, &value)",
        );
    let (_, diagnostics) = elaborate(&other_index);
    assert!(
        diagnostics.contains("does not have the required type"),
        "{diagnostics}"
    );
}

#[test]
fn a_snapshot_rewrite_keeps_dependent_proof_fields_well_typed() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-erased-record-snapshot.prvb"),
    );
    let source = source
        .replace("snap!(value) === snap!(value)", "snap!(value) === snap!(other)")
        .replace(
            "    _\n}\n\nfn main()",
            "    rewrite value.count => 42 using value.evidence;\n    rewrite other.count => 42 using other.evidence;\n    _\n}\n\nfn main()",
        );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let source = source.replace("other.count => 42", "other.count => 43");
    let (_, diagnostics) = elaborate(&source);
    assert!(diagnostics.contains("P0200"), "{diagnostics}");
}

#[test]
fn an_erased_charter_body_can_bind_snapshots_and_proofs() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-erased-record-snapshot.prvb"),
    );
    let with_bindings = source.replace(
        "    _\n}\n\nfn main()",
        "    let saved = snap!(value);\n    let valid = Deed<R>::validate(&value.owned);\n    let unused = count_is_42();\n    let checked = prove(saved === snap!(value));\n    checked\n}\n\nfn main()",
    );
    assert_ne!(source, with_bindings);
    let (core, diagnostics) = elaborate(&with_bindings);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let inspect = core
        .program
        .generics
        .functions
        .iter()
        .find(|f| f.definition.name == "inspect")
        .expect("checked deed helper");
    let Some(proverb_core::Stmt::Block(steps)) = &inspect.definition.body else {
        panic!("expected the checked charter body");
    };
    assert_eq!(
        steps
            .iter()
            .filter(|step| matches!(step,
                proverb_core::Stmt::DeedStep(operation)
                    if matches!(operation.as_ref(), proverb_core::DeedStep::ExportProof(..))
            ))
            .count(),
        3
    );

    let invalid =
        with_bindings.replace("let unused = count_is_42();", "let unused = prove(false);");
    let (_, diagnostics) = elaborate(&invalid);
    assert!(diagnostics.contains("cannot prove"), "{diagnostics}");
}

#[test]
fn a_terminal_erased_conditional_checks_both_charter_arms() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-erased-conditional.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let non_boolean = source.replace("if flag {", "if 0 {");
    assert_ne!(non_boolean, source);
    let resolved = resolve(PackageSource::from_example(&non_boolean));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    let diagnostics = checked.render(&resolved);
    assert!(diagnostics.contains("expected `bool`"), "{diagnostics}");
}

#[test]
fn an_inherent_charter_function_checks_its_selected_contract() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-erased-associated.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    assert!(core.program.generics.functions.iter().any(|function| {
        function.definition.name.starts_with("Reader::inspect#")
            && function.definition.permission_step
            && function.definition.deed_contract.is_some()
    }));
    proverb_core::check_program(&core.program).unwrap();

    let wrong_owner = source.replace("Reader<Piece>::inspect", "Reader<bool>::inspect");
    let resolved = resolve(PackageSource::from_example(&wrong_owner));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    let diagnostics = checked.render(&resolved);
    assert_eq!(checked.errors(), 2, "{diagnostics}");
    assert!(
        diagnostics.contains("expected `Deed<bool>`, found `Deed<Piece>`")
            && diagnostics.contains("Reader<bool>::inspect"),
        "{diagnostics}"
    );

    let wrong_key = source.replace(
        "let written = Reader<Piece>::inspect<{key}>",
        "let (different, spare) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());\n    let written = Reader<Piece>::inspect<{different}>",
    );
    let (_, diagnostics) = elaborate(&wrong_key);
    assert!(
        diagnostics.contains("cannot satisfy a deed call") && diagnostics.contains("deed assets"),
        "{diagnostics}"
    );

    let other = source
        .replace(
            "fn main() -> u32 {",
            r#"struct OtherReader<R: ?Discard> { marker: bool }
impl<R: ?Discard + Charter> OtherReader<R> {
    pub logic fn inspect<key: Asset<R>>(held: &Deed<R>(key, R::empty()))
        -> @(R::valid(R::empty())) needs(@(0 === 1))
    {
        Deed<R>::validate(&held)
    }
}

fn main() -> u32 {"#,
        )
        .replace(
            "Reader<Piece>::inspect(&held)",
            "OtherReader<Piece>::inspect(&held)",
        );
    let (_, diagnostics) = elaborate(&other);
    assert!(
        diagnostics.contains("cannot prove this permission step call's requirement"),
        "{diagnostics}"
    );
}

#[test]
fn the_standard_unit_fungible_witness_is_checked() {
    let source = include_str!("unit-fungible.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    assert!(core.program.generics.impls.iter().any(|implementation| {
        implementation.application.receiver == proverb_core::Ty::Unit
            && implementation.application.name.ends_with("::Fungible")
            && implementation.logical_witness.is_some()
    }));
    proverb_core::check_program(&core.program).unwrap();

    let bad_borrow = source.replace("same(&left, &right)", "same(left, &right)");
    let (_, diagnostics) = elaborate(&bad_borrow);
    assert!(diagnostics.contains("takes `a` by `&`"), "{diagnostics}");
}

#[test]
fn a_pure_fungible_implementation_proves_snapshot_equality() {
    let source = include_str!("pure-fungible.prvb");
    let aliased = source
        .replace("Fungible;", "Fungible as EqualViews;")
        .replace("impl Fungible", "impl EqualViews")
        .replace("+ Fungible>", "+ EqualViews>")
        .replace("as Fungible>", "as EqualViews>");
    for source in [source, aliased.as_str()] {
        let (core, diagnostics) = elaborate(source);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }

    let without_proof = source
        .replace("enum Marker { Only }", "enum Marker { Only, Other }")
        .replace(
            "match a { Marker::Only => match b { Marker::Only => _ } }",
            "_",
        );
    let (_, diagnostics) = elaborate(&without_proof);
    assert!(diagnostics.contains("cannot prove"), "{diagnostics}");

    let wrong_mode = source.replace("a: &Self", "a: Self");
    let (_, diagnostics) = elaborate(&wrong_mode);
    assert!(
        diagnostics.contains("takes `a` by value here, and by `&`"),
        "{diagnostics}"
    );

    let omitted_borrow = source.replace("same(&m, &m)", "same(m, &m)");
    let (_, diagnostics) = elaborate(&omitted_borrow);
    assert!(diagnostics.contains("takes `a` by `&`"), "{diagnostics}");
}

#[test]
fn shared_deed_record_arguments_keep_their_owned_fields() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-record-shared.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let moved = source.replace(
        "    let held = &record.owned;\n    let good = Deed<R>::validate(&held);\n    record.value",
        "    unpack<R>(record)",
    );
    let (_, diagnostics) = elaborate(&moved);
    assert!(
        diagnostics.contains("P0202") && diagnostics.contains("cannot move a shared deed record"),
        "{diagnostics}"
    );
    let held = source.replace(
        "        let other = &view;",
        "        let other = &view;\n        let taken = unpack<Piece>(wrapped);",
    );
    let (_, diagnostics) = elaborate(&held);
    assert!(
        diagnostics.contains("P0307") && diagnostics.contains("view"),
        "{diagnostics}"
    );
    let held_field = source.replace(
        "        let valid = Deed<R>::validate(&held);",
        "        let taken = unpack<R>(record);",
    );
    let (_, diagnostics) = elaborate(&held_field);
    assert!(
        diagnostics.contains("P0307") && diagnostics.contains("held"),
        "{diagnostics}"
    );
}

#[test]
fn charter_update_and_combined_validation_use_checked_proofs() {
    use proverb_core::{DeedStep, Stmt};

    let frame_goal = "forall |f: Flag| Flag::valid(Flag::join(Flag::On, f)) ==> Flag::valid(Flag::join(Flag::On, f))";
    let frame_proof = format!("prove({frame_goal}) by unchanged()");
    let source = include_str!("deed-pair-proof-runtime.prvb")
        .replace(
            "fn main()",
            &format!("logic fn unchanged() -> @({frame_goal}) {{ |f, proof| proof }}\nfn main()"),
        )
        .replace(
            "    let valid = Deed<Flag>::validate_two(&left, &right, distinct);",
            "    let different = prove(Flag::Off !== Flag::On) by distinct;\n    \
             let valid = Deed<Flag>::validate_two(&left, &right, different);",
        )
        .replace(
            "    42\n}",
            &format!(
                "    let frame = {frame_proof};\n    \
                 let updated = Deed<Flag>::update(right, Flag::On, frame);\n    \
                 let joined = Deed<Flag>::join(left, updated);\n    42\n}}"
            ),
        );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let specialized = proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();
    assert!(specialized.retains_charter_proofs());
    let main = core.program.fns.iter().find(|f| f.name == "main").unwrap();
    let Some(Stmt::Block(body)) = &main.body else {
        panic!("missing main body");
    };
    let required: Vec<_> = body
        .iter()
        .filter_map(|statement| match statement {
            Stmt::DeedStep(step) if step.required_proof().is_some() => Some(step.as_ref()),
            _ => None,
        })
        .collect();
    assert!(matches!(
        required.as_slice(),
        [DeedStep::ValidateTwoProof(..), DeedStep::Update(..)]
    ));

    let wrong_distinctness = source.replace(
        "prove(Flag::Off !== Flag::On) by distinct",
        "prove(Flag::Off === Flag::Off)",
    );
    let (_, diagnostics) = elaborate(&wrong_distinctness);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("`different`"),
        "{diagnostics}"
    );

    let wrong_frame = source.replace(&frame_proof, "prove(0 === 0)");
    let (_, diagnostics) = elaborate(&wrong_frame);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("`frame`"),
        "{diagnostics}"
    );
}

#[test]
fn runtime_methods_can_use_a_charter_from_their_impl_bound() {
    let free = include_str!("deed-runtime.prvb");
    let (helpers, rest) = free
        .split_once("fn invoke<R: ?Discard + Charter>(value: u32) -> u32 {")
        .unwrap();
    let (body, _) = rest.split_once("\nfn main()").unwrap();
    let source = format!(
        "use std::perm::Charter;\n{helpers}\n\
        struct Worker<R: ?Discard> {{ value: u32 }}\n\
        impl<R: ?Discard + Charter> Worker<R> {{\n\
            fn invoke(&self) -> u32 {{\n\
                let value = self.value;\n{body}\n}}\n\
        fn main() -> u32 {{ 42 }}\n",
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let method = core
        .program
        .generics
        .functions
        .iter()
        .find(|f| f.definition.name.ends_with("::invoke"))
        .expect("source inherent method");
    assert!(
        method
            .bounds
            .iter()
            .any(|bound| bound.name == "std::perm::Charter")
    );
    let moved = source.replace("validate(&carried)", "validate(&original)");
    let (_, diagnostics) = elaborate(&moved);
    assert!(
        diagnostics.contains("uses a deed after transferring it"),
        "{diagnostics}"
    );

    let declared = source.replace(
        "impl<R: ?Discard + Charter> Worker<R>",
        "trait Run { fn invoke(&self) -> u32; }\nimpl<R: ?Discard + Charter> Run for Worker<R>",
    );
    let (core, diagnostics) = elaborate(&declared);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let moved = declared.replace("validate(&carried)", "validate(&original)");
    let (_, diagnostics) = elaborate(&moved);
    assert!(
        diagnostics.contains("uses a deed after transferring it")
            && diagnostics.contains("in this runtime function"),
        "{diagnostics}"
    );
}

#[test]
fn runtime_charter_results_stay_in_their_source_scope() {
    let source = format!(
        "use std::perm::Charter;\n{}",
        include_str!("deed-runtime-nested.prvb")
            .replace("invoke<Piece>(42, true, Choice::Right)", "42"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let continuing = "        observe<R>(place, hidden, &original, left);\n    } else {";
    assert_eq!(source.matches(continuing).count(), 1);
    let returning = source.replace(
        continuing,
        "        let (moved_at, moved) = relay<R>(place, hidden, original);\n        return value;\n    } else {",
    );
    let (core, diagnostics) = elaborate(&returning);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    for (from, to, message) in [
        (
            "        let (local_at, local_deed) = Permission<R>::create(hidden, _);\n        observe<R>(local_at, hidden, &local_deed, local_proof);\n    }",
            "    }\n    let (escaped_at, escaped_deed) = Permission<R>::create(hidden, _);",
            "this hole needs a proof",
        ),
        (
            "        let right = Permission<R>::validate(&original);\n        observe<R>(place, hidden, &original, right);",
            "        let (escaped_at, escaped_deed) = Permission<R>::create(hidden, _);",
            "this hole needs a proof",
        ),
        (
            "    let after = Permission<R>::validate(&original);",
            "    let (escaped_at, escaped_deed) = Permission<R>::create(hidden, _);\n    let after = Permission<R>::validate(&original);",
            "this hole needs a proof",
        ),
        (
            continuing,
            "        let (moved_at, moved) = relay<R>(place, hidden, original);\n    } else {",
            "paths that merge must agree",
        ),
        (
            "        if repeat { repeat = false; continue; }",
            "        if repeat { let (moved_at, moved) = relay<R>(place, hidden, original); repeat = false; continue; }",
            "path to the next loop iteration transfers an incoming deed",
        ),
    ] {
        assert_eq!(source.matches(from).count(), 1, "{from}");
        let (_, diagnostics) = elaborate(&source.replace(from, to));
        assert!(diagnostics.contains(message), "{message}: {diagnostics}");
    }
}

#[test]
fn qualified_charter_members_return_checked_proofs() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-charter-member.prvb"),
    );
    let generic = source
        .replace(
            "fn main() -> u32 {",
            "fn certify<S: CertifyDeed>() -> u32 {",
        )
        .replace("<bool as CertifyDeed>", "<S as CertifyDeed>")
        + "\nfn main() -> u32 { certify<bool>() }";
    let default = source
        .replace(
            ") -> @(R::valid(R::empty()));",
            ") -> @(R::valid(R::empty())) { Deed<R>::validate(&deed) }",
        )
        .replace(
            r#"impl CertifyDeed for bool {
    logic fn observe<R: ?Discard + Charter, key: Asset<R>>(
        token: &Deed<R>(key, R::empty())
    ) -> @(R::valid(R::empty())) {
        Deed<R>::validate(&deed)
    }
}"#,
            "impl CertifyDeed for bool {}",
        );
    for text in [&source, &default, &generic] {
        let (core, diagnostics) = elaborate(text);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }

    let other_asset = source.replace(
        "    let proof =",
        "    let (unrelated, another) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());\n    let proof =",
    ).replace("::observe<Piece, key>", "::observe<Piece, unrelated>");
    let resolved = resolve(PackageSource::from_example(&other_asset));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    let diagnostics = if checked.errors() == 0 {
        proverb_elab::elaborate(&resolved, &checked, 1).render(&resolved)
    } else {
        checked.render(&resolved)
    };
    assert!(
        diagnostics.contains("this function cannot satisfy a deed call")
            && diagnostics.contains("deed assets"),
        "{diagnostics}"
    );
}

#[test]
fn erased_charter_calls_compose_through_checked_members() {
    let composed = include_str!("deed-charter-member.prvb").replace(
        "<bool as CertifyDeed>::observe<Piece, key>(&deed)",
        "certify<bool, Piece, key>(&deed)",
    ) + include_str!("deed-charter-relay.prvb");
    let source = include_str!("charter-laws.prvb").replace("fn main() -> u32 { 42 }", &composed);
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let cycle = source.replace("Deed<R>::validate(&deed)", "certify<bool, R, key>(&deed)");
    let (_, diagnostics) = elaborate(&cycle);
    assert!(
        diagnostics.contains("these erased permission step calls form a cycle"),
        "{diagnostics}"
    );
}

#[test]
fn runtime_trait_members_transfer_checked_deed_proofs() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-runtime-member.prvb"),
    );
    let generic = source
        .replace(
            "fn main() -> u32 {",
            "fn observe<S: ObserveRuntime>() -> u32 {",
        )
        .replace("<bool as ObserveRuntime>", "<S as ObserveRuntime>")
        + "\nfn main() -> u32 { observe<bool>() }";
    let fallback = source.replace("<bool as ObserveRuntime>", "<u32 as ObserveRuntime>");
    for source in [&source, &generic, &fallback] {
        let (core, diagnostics) = elaborate(source);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
        proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();
    }

    let wrong = source
        .replace(
            "    let (answer, proof)",
            "    let (unrelated, another) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());\n    let (answer, proof)",
        )
        .replace("read<Piece, key>", "read<Piece, unrelated>");
    let (_, diagnostics) = elaborate(&wrong);
    assert!(diagnostics.contains("deed assets"), "{diagnostics}");

    let requirement = source.replace(
        ") -> (output: u32, proof: @(R::valid(R::empty()))) {",
        ") -> (output: u32, proof: @(R::valid(R::empty()))) needs(@(model!(input) === 42)) {",
    );
    let (core, diagnostics) = elaborate(&requirement);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let wrong_data = requirement.replace("key>(42, &deed)", "key>(41, &deed)");
    let (_, diagnostics) = elaborate(&wrong_data);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn runtime_deed_methods_preserve_ordinary_receiver_modes() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-runtime-receiver.prvb"),
    );
    let dot = source.replace(
        "<bool as ObserveRuntime>::read<Piece, key>(&receiver, ",
        "receiver.read(",
    );
    let generic = dot
        .replace(
            "fn main() -> u32 {",
            "fn observe<S: ObserveRuntime>(receiver: S) -> u32 {",
        )
        .replace("    let receiver = true;\n", "")
        + "\nfn main() -> u32 { observe<bool>(true) }";
    let exclusive = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-runtime-mutable-receiver.prvb"),
    );
    for source in [&source, &dot, &generic, &exclusive] {
        let (core, diagnostics) = elaborate(source);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
        proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();
    }

    let requires_data = dot.replace(
        ") -> (output: u32, proof: @(R::valid(R::empty()))) {",
        ") -> (output: u32, proof: @(R::valid(R::empty()))) needs(@(model!(input) === 42)) {",
    );
    let (core, diagnostics) = elaborate(&requires_data);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let wrong_input = requires_data.replace("receiver.read(42,", "receiver.read(41,");
    let (_, diagnostics) = elaborate(&wrong_input);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");

    let immutable = exclusive.replace("let mut receiver", "let receiver");
    let resolved = resolve(PackageSource::from_example(&immutable));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    let diagnostics = checked.render(&resolved);
    assert!(
        checked.errors() > 0 && diagnostics.contains("borrowed by `&mut`"),
        "{diagnostics}"
    );
}

#[test]
fn inherent_charter_member_retains_its_owner_index() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-indexed-owner.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();

    let tagged = source
        .replace(
            "perm Packet(key: Asset<Piece>)",
            "perm Packet(key: Asset<Piece>, tag: Asset<Piece>)",
        )
        .replace(
            "impl<key: Asset<Piece>> Packet(key)",
            "impl<key: Asset<Piece>, tag: Asset<Piece>> Packet(key, tag)",
        )
        .replace("&Packet(key)", "&Packet(key, tag)")
        .replace(
            "let record: Packet(key) =",
            "let (tag, tag_deed) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());\n    let record: Packet(key, tag) =",
        )
        .replace(": Packet(different) =", ": Packet(different, tag) =");
    let (core, diagnostics) = elaborate(&tagged);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let with_self = tagged.replace("&Packet(key, tag)", "&Self");
    let (core, diagnostics) = elaborate(&with_self);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let different = with_self.replace(
        "Packet::inspect(&record, &record)",
        "Packet::inspect(&record, &peer)",
    );
    let (_, diagnostics) = elaborate(&different);
    assert!(
        diagnostics.contains("written deed arguments disagree on a logical parameter"),
        "{diagnostics}"
    );
}

#[test]
fn charter_member_checks_the_explicit_trait_index() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-indexed-trait.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();

    let wrong = source.replace(
        "<bool as InspectAt<key>>::observe(&deed)",
        "<bool as InspectAt<other>>::observe(&deed)",
    );
    let (_, diagnostics) = elaborate(&wrong);
    assert!(
        diagnostics.contains("written deed arguments disagree on a logical parameter"),
        "{diagnostics}"
    );
}

#[test]
fn deed_helper_checks_the_bound_at_its_typed_input_index() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-indexed-trait.prvb"),
    );
    let wrong = source.replace(
        "inspect_through<{last_key}, bool>(&last)",
        "inspect_through<{other}, bool>(&last)",
    );
    let (_, diagnostics) = elaborate(&wrong);
    assert!(
        diagnostics.contains("cannot satisfy a deed call") && diagnostics.contains("deed assets"),
        "{diagnostics}"
    );

    let contract = source
        .replace(
            "InspectAt<key>>(\n    deed: &Deed<Piece>(key, Piece::empty())\n) -> @(Piece::valid(Piece::empty())) {",
            "InspectAt<key>>() -> @(Piece::valid(Piece::empty())) needs(deed: &Deed<Piece>(key, Piece::empty())) {",
        )
        .replace(
            "inspect_through<{last_key}, bool>(&last)",
            "inspect_through<{last_key}, bool>() #(&last)",
        );
    let (core, diagnostics) = elaborate(&contract);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn an_erased_permission_head_selects_the_associated_type_by_ordinary_arguments() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-nominal-permission.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    assert_eq!(core.program.generics.permissions.len(), 1);
    proverb_core::check_program(&core.program).unwrap();
    proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();

    let wrong = source
        .replace(
            "<Right<bool> as Output>::Value",
            "<Right<u32> as Output>::Value",
        )
        .replace("    selected\n", "    42\n");
    let resolved = resolve(PackageSource::from_example(&wrong));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    let diagnostics = checked.render(&resolved);
    assert_eq!(checked.errors(), 1, "{diagnostics}");
    assert!(diagnostics.contains("P0200"), "{diagnostics}");
}

#[test]
fn nominal_permission_evidence_requires_the_declared_carrier_bound() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-bounded-permission.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    assert_eq!(core.program.generics.permissions[0].bounds.len(), 1);
    proverb_core::check_program(&core.program).unwrap();
    proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();

    let wrong = source
        .replace(
            "BoundedRight<bool> as Output",
            "BoundedRight<u32> as Output",
        )
        .replace("    selected\n", "    42\n");
    let resolved = resolve(PackageSource::from_example(&wrong));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    let diagnostics = checked.render(&resolved);
    assert_eq!(checked.errors(), 1, "{diagnostics}");
    assert!(diagnostics.contains("P0200"), "{diagnostics}");
}

#[test]
fn a_concrete_fungible_law_proves_equality_of_borrowed_records() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-fungible-record.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();

    let wrong_result = source.replace("snap!(other))", "snap!(value))");
    let (_, diagnostics) = elaborate(&wrong_result);
    assert!(
        diagnostics.contains("the result does not match the Fungible law"),
        "{diagnostics}"
    );

    let wrong_index = source.replace(
        "    let captured = <CapturedRight<Piece>(key)",
        "    let (different, fresh) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());\n    let captured = <CapturedRight<Piece>(different)",
    );
    let (_, diagnostics) = elaborate(&wrong_index);
    assert!(
        diagnostics.contains("cannot satisfy a deed call") && diagnostics.contains("deed assets"),
        "{diagnostics}"
    );
}

#[test]
fn a_constructed_nominal_permission_is_packed_and_borrowed_at_its_checked_layout() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-packed-permission.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let layout = core.program.generics.permissions[0]
        .layout
        .as_ref()
        .unwrap();
    assert_eq!(layout.values.len(), 3);
    assert_eq!(layout.fields.len(), 1);
    let emitted = serde_json::to_string(&core.program).unwrap();
    assert!(emitted.contains("\"PackAs\""));
    assert!(emitted.contains("\"BorrowAs\""));
    proverb_core::check_program(&core.program).unwrap();

    let wrong = source.replace(
        "    let right = PackedRight",
        "    let (other, deed) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());\n    let right = PackedRight",
    );
    let (_, diagnostics) = elaborate(&wrong);
    assert!(
        diagnostics.contains("cannot prove the deed asset required here"),
        "{diagnostics}"
    );
}

#[test]
fn a_shared_permission_argument_relays_its_actual_record_and_proof() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-shared-permission-port.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let shared = core
        .program
        .fns
        .iter()
        .filter_map(|function| {
            let contract = function.deed_contract.as_ref()?;
            (!contract.shared_records.is_empty()).then_some(contract)
        })
        .collect::<Vec<_>>();
    assert_eq!(shared.len(), 2);
    for contract in shared {
        assert!(contract.domains.is_empty());
        assert!(contract.needs.is_empty());
        assert_eq!(contract.shared_records.len(), 1);
        assert_eq!(contract.results.len(), 1);
    }
    proverb_core::check_program(&core.program).unwrap();

    let runtime_view = source
        .replace(
            "fn main() -> u32 {",
            "fn from_shared(view: &PackedRight) -> u32 { let proof = relay(&view); 42 }\n\nfn main() -> u32 {",
        )
        .replace("let witnessed = relay(&right);", "let witnessed = from_shared(&right);");
    let (core, diagnostics) = elaborate(&runtime_view);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let wrong_proof = source.replace(
        "logic fn inspect(view: &PackedRight) -> @(view.count === 42)",
        "logic fn inspect(view: &PackedRight) -> @(view.count === 43)",
    );
    let (_, diagnostics) = elaborate(&wrong_proof);
    assert!(
        diagnostics.contains("this logical expression does not have the required type"),
        "{diagnostics}"
    );

    let wrong_mode = source
        .replace("let right = PackedRight", "let mut right = PackedRight")
        .replace("relay(&right)", "relay(&mut right)");
    let resolved = resolve(PackageSource::from_example(&wrong_mode));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check(&resolved, 1);
    let diagnostics = checked.render(&resolved);
    assert!(
        diagnostics.contains("the argument is passed by `&mut`"),
        "{diagnostics}"
    );
}

#[test]
fn shared_generic_permission_arguments_retain_the_carrier_type() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-generic-permission-port.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let shared = core
        .program
        .generics
        .functions
        .iter()
        .filter_map(|function| {
            let contract = function.definition.deed_contract.as_ref()?;
            (!contract.shared_records.is_empty()).then_some(contract)
        })
        .collect::<Vec<_>>();
    assert_eq!(shared.len(), 2);
    let expected = proverb_core::Ty::Apply(
        "PackedRight".into(),
        vec![proverb_core::Ty::Param("R".into())],
        vec![],
    );
    for contract in shared {
        let [(_, permission)] = contract.shared_records.as_slice() else {
            panic!("one checked shared permission argument")
        };
        assert_eq!(permission, &expected);
    }
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn indexed_permission_construction_uses_the_exact_live_key() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-fungible-record.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let permission = core
        .program
        .generics
        .permissions
        .iter()
        .find(|permission| permission.name == "CapturedRight")
        .unwrap();
    assert_eq!(permission.indices, ["key"]);
    assert_eq!(permission.layout.as_ref().unwrap().indices.len(), 1);
    let emitted = serde_json::to_string(&core.program).unwrap();
    assert_eq!(emitted.matches("\"PackAs\"").count(), 2);
    assert!(
        emitted.contains(
            "\"CapturedRight\",[{\"Named\":\"Piece\"}],[{\"Var\":\"$named logical result"
        )
    );
    proverb_core::check_program(&core.program).unwrap();

    let wrong = source.replace(
        "    let value: CapturedRight<Piece>(key)",
        "    let (different, owned) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());\n    let value: CapturedRight<Piece>(key)",
    );
    let (_, diagnostics) = elaborate(&wrong);
    assert!(
        diagnostics.contains("cannot prove the deed asset required here"),
        "{diagnostics}"
    );
}

#[test]
fn a_record_requirement_borrows_the_selected_fungible_permission() {
    let client = include_str!("deed-fungible-record.prvb").replace(
        "    let repeated = CapturedRight::same(&value, &value);",
        "    let checked = checked_count<Piece, key>() #(&value);\n    let (witnessed, recovered) = Deed<Piece>::create(Piece::empty(), checked);",
    ) + include_str!("deed-record-need.prvb");
    let source = include_str!("charter-laws.prvb").replace("fn main() -> u32 { 42 }", &client);
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let signature = core
        .program
        .generics
        .functions
        .iter()
        .find(|function| function.definition.name == "checked_count")
        .and_then(|function| function.definition.deed_contract.as_ref())
        .unwrap();
    assert_eq!(signature.index_inputs, ["key"]);
    assert_eq!(signature.shared_records.len(), 1);
    assert_eq!(signature.results.len(), 1);
    proverb_core::check_program(&core.program).unwrap();

    let named = source.replace(
        "checked_count<Piece, key>() #(&value)",
        "checked_count() #{value: &value}",
    );
    let (core, diagnostics) = elaborate(&named);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let undetermined = source
        .replace(
            "logic fn checked_count<R: ?Discard + Charter, key: Asset<R>>()",
            "logic fn checked_count<R: ?Discard + Charter, key: Asset<R>>(model: R)",
        )
        .replace(
            "checked_count<Piece, key>() #(&value)",
            "checked_count(Piece::empty())",
        );
    let (_, diagnostics) = elaborate(&undetermined);
    assert!(
        diagnostics.contains("does not determine logical parameter `key`"),
        "{diagnostics}"
    );

    let wrong_key = source.replace(
        "    let checked = checked_count<Piece, key>() #(&value);",
        "    let (different, fresh) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());\n    let checked = checked_count<Piece, different>() #(&value);",
    );
    let (_, diagnostics) = elaborate(&wrong_key);
    assert!(
        diagnostics.contains("cannot satisfy a deed call"),
        "{diagnostics}"
    );

    let mut no_law = source.clone();
    let start = no_law
        .find("impl<R: ?Discard + Charter, key: Asset<R>> Agreement")
        .unwrap();
    let end = start + no_law[start..].find("impl Piece {").unwrap();
    no_law.replace_range(start..end, "");
    let no_law = no_law
        .lines()
        .filter(|line| !line.contains("let captured ="))
        .collect::<Vec<_>>()
        .join("\n");
    let (_, diagnostics) = elaborate(&no_law);
    assert!(
        diagnostics.contains("this permission needs a checked Fungible implementation"),
        "{diagnostics}"
    );
}

#[test]
fn omitted_record_requirements_select_live_shareable_places() {
    use proverb_core::{CallTarget, DeedRecordStep, DeedStep, LArg, Stmt};

    fn selections(
        stmt: &Stmt,
        packs: &mut Vec<String>,
        moves: &mut Vec<(String, String)>,
        borrows: &mut Vec<String>,
    ) {
        match stmt {
            Stmt::Block(steps) => {
                for stmt in steps {
                    selections(stmt, packs, moves, borrows);
                }
            }
            Stmt::DeedStep(step) => match step.as_ref() {
                DeedStep::Record(DeedRecordStep::PackAs(name, ..)) => packs.push(name.clone()),
                DeedStep::Record(DeedRecordStep::Move(source, destination)) => {
                    moves.push((source.clone(), destination.clone()));
                }
                DeedStep::CallInstance(CallTarget::Function(name, ..), _, args, _)
                    if matches!(name.as_str(), "checked_count" | "checked_with_deed") =>
                {
                    let Some(LArg::Shr(name)) = args.last() else {
                        panic!("missing shared record input to {name}");
                    };
                    borrows.push(name.clone());
                }
                _ => {}
            },
            _ => {}
        }
    }

    let client = include_str!("deed-fungible-record.prvb")
        .replace("let other: CapturedRight", "let mut other: CapturedRight")
        .replace(
            "    let CapturedRight { count, owned: returned, evidence } = other;",
            r#"    let reserved = checked_with_deed<Piece, key>() #{deed: &mut other.owned};
    let moved = other;
    let newest = checked_count<Piece, key>();
    let CapturedRight { count, owned: returned, evidence } = moved;
    let surviving = checked_count<Piece, key>();
    let relayed = relay_count<Piece, key>();"#,
        )
        + include_str!("deed-record-need.prvb")
        + r#"
logic fn checked_with_deed<R: ?Discard + Charter, key: Asset<R>>() -> @(R::valid(R::empty()))
    needs(value: &CapturedRight<R>(key), deed: &mut Deed<R>(key, R::empty()))
{
    Deed<R>::validate(&value.owned)
}

logic fn relay_count<R: ?Discard + Charter, key: Asset<R>>() -> @(R::valid(R::empty()))
    needs(value: &CapturedRight<R>(key))
{
    checked_count<R, key>()
}
"#;
    let source = include_str!("charter-laws.prvb").replace("fn main() -> u32 { 42 }", &client);
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let body = core
        .program
        .fns
        .iter()
        .find(|function| function.name == "main")
        .and_then(|function| function.body.as_ref())
        .unwrap();
    let mut packs = Vec::new();
    let mut moves = Vec::new();
    let mut borrows = Vec::new();
    selections(body, &mut packs, &mut moves, &mut borrows);
    let [older, newer] = packs.as_slice() else {
        panic!("expected two checked record constructions, got {packs:?}");
    };
    let [(original, moved)] = moves.as_slice() else {
        panic!("expected one moved record, got {moves:?}");
    };
    assert_eq!(original, newer);
    assert_eq!(borrows, [older.clone(), moved.clone(), older.clone()]);

    let unavailable = source.replace(
        "    let valid = Deed<Piece>::validate(&owned);",
        "    let unavailable = checked_count<Piece, key>();",
    );
    let (_, diagnostics) = elaborate(&unavailable);
    assert!(
        diagnostics.contains("no live record matches this call's required permission"),
        "{diagnostics}"
    );

    let wrong_key = source.replace(
        "    let newest = checked_count<Piece, key>();",
        "    let (another, unrelated) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());\n    let newest = checked_count<Piece, another>();",
    );
    let (_, diagnostics) = elaborate(&wrong_key);
    assert!(
        diagnostics.contains("no live record matches this call's required permission"),
        "{diagnostics}"
    );
}

#[test]
fn a_proof_requirement_uses_the_logical_value_of_a_shared_record() {
    let client = include_str!("deed-fungible-record.prvb").replace(
        "    let repeated = CapturedRight::same(&value, &value);",
        r#"    let supplied = count_at<Piece, key>(42) #{exact: count_is_42()};
    let found = count_at<Piece, key>(42);
    let replayed = count_at<Piece, key>(42) #{exact: found};"#,
    ) + include_str!("deed-record-proof-need.prvb");
    let source = include_str!("charter-laws.prvb").replace("fn main() -> u32 { 42 }", &client);
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let signature = core
        .program
        .generics
        .functions
        .iter()
        .find(|function| function.definition.name == "count_at")
        .and_then(|function| function.definition.deed_contract.as_ref())
        .unwrap();
    assert_eq!(signature.domains.len(), 2);
    assert_eq!(signature.shared_records.len(), 1);
    assert_eq!(signature.post_record_domains.len(), 1);
    proverb_core::check_program(&core.program).unwrap();

    let invalid = source.replace(
        "let supplied = count_at<Piece, key>(42)",
        "let supplied = count_at<Piece, key>(41)",
    );
    let (_, diagnostics) = elaborate(&invalid);
    assert!(
        diagnostics.contains("this logical expression does not have the required type"),
        "{diagnostics}"
    );

    let missing = source.replace(
        "let found = count_at<Piece, key>(42)",
        "let found = count_at<Piece, key>(41)",
    );
    let (_, diagnostics) = elaborate(&missing);
    assert!(
        diagnostics.contains("cannot prove this permission step call's requirement"),
        "{diagnostics}"
    );
}

#[test]
fn runtime_calls_preserve_shared_permission_requirements() {
    let client = include_str!("deed-fungible-record.prvb")
        .replace(
            "    let repeated = CapturedRight::same(&value, &value);",
            r#"    let observed = observe_right<key>(42);
    let forwarded = relay_right(observed) #{value: &value};"#,
        )
        .replace("    42\n}", "    forwarded\n}")
        + include_str!("deed-runtime-record-need.prvb");
    let source = include_str!("charter-laws.prvb").replace("fn main() -> u32 { 42 }", &client);
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    for name in ["observe_right", "relay_right"] {
        let function = core
            .program
            .generics
            .functions
            .iter()
            .find(|function| function.definition.name == name)
            .unwrap();
        assert!(!function.definition.permission_step);
        assert_eq!(function.definition.lparams, ["key"]);
        assert_eq!(
            function
                .definition
                .deed_contract
                .as_ref()
                .unwrap()
                .shared_records
                .len(),
            1
        );
    }
    proverb_core::check_program(&core.program).unwrap();

    let wrong_key = source.replace(
        "    let observed = observe_right<key>(42);",
        "    let (other_key, fresh) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());\n    let observed = observe_right<other_key>(42);",
    );
    let (_, diagnostics) = elaborate(&wrong_key);
    assert!(
        diagnostics.contains("no live record matches this call's required permission"),
        "{diagnostics}"
    );

    let moved = source.replace(
        "    let valid = Deed<Piece>::validate(&value.owned);",
        "    let taken = value;",
    );
    let (_, diagnostics) = elaborate(&moved);
    assert!(
        diagnostics.contains("cannot move a shared deed record"),
        "{diagnostics}"
    );
}

#[test]
fn shared_permissions_are_available_in_certified_runtime_bodies() {
    let client = include_str!("deed-fungible-record.prvb")
        .replace(
            "    let repeated = CapturedRight::same(&value, &value);",
            "    let observed = observe_right<key>(42);\n    prove(observed === 42);",
        )
        .replace("    42\n}", "    observed\n}")
        + &include_str!("deed-runtime-record-need.prvb").replace(
            "fn observe_right<key: Asset<Piece>>(number: u32) -> u32\n    needs(value: &CapturedRight<Piece>(key))",
            "fn observe_right<key: Asset<Piece>>(number: u32) -> (r: u32)\n    needs(value: &CapturedRight<Piece>(key))\n    gives(@(r === number))",
        );
    let source = include_str!("charter-laws.prvb").replace("fn main() -> u32 { 42 }", &client);
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let observer = core
        .program
        .generics
        .functions
        .iter()
        .find(|function| function.definition.name == "observe_right")
        .unwrap();
    assert!(observer.definition.typed_postcondition.is_some());
    assert!(observer.definition.deed_contract.is_some());
    proverb_core::check_program(&core.program).unwrap();

    let wrong_guarantee = source.replace("gives(@(r === number))", "gives(@(r === 43))");
    let (_, diagnostics) = elaborate(&wrong_guarantee);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn runtime_requirements_can_depend_on_shared_permission_values() {
    let client = include_str!("deed-fungible-record.prvb")
        .replace(
            "    let repeated = CapturedRight::same(&value, &value);",
            r#"    let supplied = proof_checked<key>(42, 42) #{exact: count_is_42()};
    let observed = proof_checked<key>(supplied, 42);
    prove(supplied === 42);
    prove(observed === supplied);"#,
        )
        .replace("    42\n}", "    observed\n}")
        + include_str!("deed-record-proof-need.prvb")
        + r#"
fn proof_checked<key: Asset<Piece>>(number: u32, wanted: Nat) -> (r: u32)
    needs(value: &CapturedRight<Piece>(key), exact: @(value.count === wanted))
    gives(@(r === number))
{
    let checked = count_at<Piece, key>(wanted) #{exact: exact};
    number
}
"#;
    let source = include_str!("charter-laws.prvb").replace("fn main() -> u32 { 42 }", &client);
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let function = &core
        .program
        .generics
        .functions
        .iter()
        .find(|function| function.definition.name == "proof_checked")
        .unwrap()
        .definition;
    assert_eq!(
        function
            .deed_contract
            .as_ref()
            .unwrap()
            .post_record_domains
            .len(),
        1
    );
    assert!(
        function
            .typed_postcondition
            .as_ref()
            .unwrap()
            .requirement
            .is_none()
    );
    proverb_core::check_program(&core.program).unwrap();

    let wrong_proof = source.replace(
        "proof_checked<key>(42, 42) #{exact: count_is_42()}",
        "proof_checked<key>(42, 41) #{exact: count_is_42()}",
    );
    let (_, diagnostics) = elaborate(&wrong_proof);
    assert!(
        diagnostics.contains("this logical expression does not have the required type"),
        "{diagnostics}"
    );

    let missing_proof = source.replace(
        "proof_checked<key>(supplied, 42)",
        "proof_checked<key>(supplied, 41)",
    );
    let (_, diagnostics) = elaborate(&missing_proof);
    assert!(
        diagnostics.contains("cannot prove this permission step call's requirement"),
        "{diagnostics}"
    );

    let mixed = source.replace(
        "exact: @(value.count === wanted))\n    gives",
        "exact: @(value.count === wanted), @(number === 42))\n    gives",
    );
    let (core, diagnostics) = elaborate(&mixed);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let wrong_number = mixed.replace(
        "proof_checked<key>(42, 42) #{exact: count_is_42()}",
        "proof_checked<key>(41, 42) #{exact: count_is_42()}",
    );
    let (_, diagnostics) = elaborate(&wrong_number);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn a_record_requirement_checks_the_fungible_laws_class_bounds() {
    let client = include_str!("deed-fungible-record.prvb")
        .replace(
            "impl<R: ?Discard + Charter, key: Asset<R>> Agreement",
            "impl<R: Copy + Charter, key: Asset<R>> Agreement",
        )
        .replace(
            "    let repeated = CapturedRight::same(&value, &value);",
            "    let checked = checked_count<Piece, key>();\n    let concrete = concrete_count<key>();",
        )
        + &include_str!("deed-record-need.prvb").replace(
            "logic fn checked_count<R: ?Discard + Charter",
            "logic fn checked_count<R: Copy + Charter",
        )
        + r#"
logic fn concrete_count<key: Asset<Piece>>() -> @(Piece::valid(Piece::empty()))
    needs(value: &CapturedRight<Piece>(key))
{
    Deed<Piece>::validate(&value.owned)
}
"#;
    let source = include_str!("charter-laws.prvb").replace("fn main() -> u32 { 42 }", &client);
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let missing_bound = source.replace(
        "logic fn checked_count<R: Copy + Charter",
        "logic fn checked_count<R: ?Discard + Charter",
    );
    let (_, diagnostics) = elaborate(&missing_bound);
    assert!(
        diagnostics.contains("this permission needs a checked Fungible implementation"),
        "{diagnostics}"
    );
}

#[test]
fn an_owned_record_requirement_transfers_the_whole_permission() {
    let client = include_str!("deed-fungible-record.prvb").replace(
        "    let CapturedRight { count, owned: returned, evidence } = other;\n    let CapturedRight { count, owned, evidence } = value;",
        "    let returned = release_right() #{owned: other};\n    let owned = release_right<Piece, key>();",
    ) + include_str!("deed-owned-record-need.prvb");
    let source = include_str!("charter-laws.prvb").replace("fn main() -> u32 { 42 }", &client);
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let signature = core
        .program
        .generics
        .functions
        .iter()
        .find(|function| function.definition.name == "release_right")
        .and_then(|function| function.definition.deed_contract.as_ref())
        .unwrap();
    assert_eq!(signature.owned_records.len(), 1);
    assert!(signature.shared_records.is_empty());
    proverb_core::check_program(&core.program).unwrap();

    let reserved = source.replace(
        "    let returned = release_right() #{owned: other};\n    let owned = release_right<Piece, key>();",
        "    let owned = borrow_and_release<Piece, key>() #{view: &other};\n    let returned = release_right() #{owned: other};",
    );
    let (core, diagnostics) = elaborate(&reserved);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let runtime = reserved
        .replace(
            "let returned = release_right() #{owned: other};",
            "let (returned, answer) = release_right_with_data(42) #{owned: other};",
        )
        .replace("    42\n}", "    answer\n}");
    let (core, diagnostics) = elaborate(&runtime);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let borrowed = reserved
        .replace(
            "    let owned = borrow_and_release<Piece, key>() #{view: &other};\n    let returned = release_right() #{owned: other};\n    let valid = Deed<Piece>::validate(&owned);",
            r#"    let answer: u32 = {
        let held = &other.owned;
        let selected = release_right<Piece, key>();
        let held_valid = Deed<Piece>::validate(&held);
        let selected_valid = Deed<Piece>::validate(&selected);
        42
    };
    let returned = release_right() #{owned: other};"#,
        )
        .replace("    42\n}", "    answer\n}");
    let (core, diagnostics) = elaborate(&borrowed);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let absent = source.replace(
        "    let valid = Deed<Piece>::validate(&owned);",
        "    let unavailable = release_right<Piece, key>();",
    );
    let (_, diagnostics) = elaborate(&absent);
    assert!(
        diagnostics.contains("no live record matches this call's required permission"),
        "{diagnostics}"
    );
}

#[test]
fn an_exclusive_record_requirement_reborrows_and_preserves_the_record() {
    let client = include_str!("deed-fungible-record.prvb")
        .replace("let value: CapturedRight", "let mut value: CapturedRight")
        .replace(
            "    let CapturedRight { count, owned: returned, evidence } = other;",
            "    let implicit = borrow_right<Piece, key>();\n    let answer = borrow_right_with_data(42) #{view: &mut value};\n    let CapturedRight { count, owned: returned, evidence } = other;",
        )
        .replace("    42\n}", "    answer\n}")
        + include_str!("deed-mutable-record-need.prvb");
    let source = include_str!("charter-laws.prvb").replace("fn main() -> u32 { 42 }", &client);
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let contract = core
        .program
        .generics
        .functions
        .iter()
        .find(|function| function.definition.name == "borrow_right")
        .and_then(|function| function.definition.deed_contract.as_ref())
        .unwrap();
    assert_eq!(contract.mutable_records.len(), 1);
    assert!(contract.shared_records.is_empty());
    assert!(contract.owned_records.is_empty());
    proverb_core::check_program(&core.program).unwrap();

    let immutable = source
        .replace("let mut value: CapturedRight", "let value: CapturedRight")
        .replace(
            "borrow_right_with_data(42) #{view: &mut value}",
            "borrow_right_with_data<Piece, key>(42)",
        );
    let (_, diagnostics) = elaborate(&immutable);
    assert!(
        diagnostics.contains("no live record matches this call's required permission"),
        "{diagnostics}"
    );
}

#[test]
fn a_contract_output_rebinds_the_whole_permission_record() {
    let client = include_str!("deed-fungible-record.prvb")
        .replace(
            "    let CapturedRight { count, owned: returned, evidence } = other;",
            r#"    let _ # {returned: back} = relay_right<Piece, key>() #{held: other};
    let answer # (again) = relay_right_with_data<Piece, key>(42) #{held: back};
    let CapturedRight { count, owned: returned, evidence } = again;"#,
        )
        .replace("    42\n}", "    answer\n}")
        + include_str!("deed-record-output.prvb");
    let source = include_str!("charter-laws.prvb").replace("fn main() -> u32 { 42 }", &client);
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let contract = core
        .program
        .generics
        .functions
        .iter()
        .find(|function| function.definition.name == "relay_right")
        .and_then(|function| function.definition.deed_contract.as_ref())
        .unwrap();
    assert_eq!(contract.record_gives.len(), 1);
    assert!(contract.gives.is_empty());
    proverb_core::check_program(&core.program).unwrap();

    let unnamed = source.replace("let _ # {returned: back} = ", "").replace(
        "relay_right_with_data<Piece, key>(42) #{held: back}",
        "relay_right_with_data<Piece, key>(42)",
    );
    let (core, diagnostics) = elaborate(&unnamed);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let missing = source.clone()
        + r#"
logic fn missing_right<R: ?Discard + Charter, key: Asset<R>>()
    gives(CapturedRight<R>(key))
{}
"#;
    let (_, diagnostics) = elaborate(&missing);
    assert!(
        diagnostics.contains("this return needs a live owned permission record"),
        "{diagnostics}"
    );

    let pair = source
        .replace(
            "let _ # {returned: back} = relay_right<Piece, key>() #{held: other};",
            "let _ # {second: back} = relay_pair<Piece, key>() #{left: value, right: other};",
        )
        .replace(
            "relay_right_with_data<Piece, key>(42) #{held: back}",
            "relay_right_with_data<Piece, key>(42)",
        )
        .replace(
            "let CapturedRight { count, owned, evidence } = value;",
            "let CapturedRight { count, owned, evidence } = back;",
        )
        + r#"
logic fn relay_pair<R: ?Discard + Charter, key: Asset<R>>()
    needs(left: CapturedRight<R>(key), right: CapturedRight<R>(key))
    gives(first: CapturedRight<R>(key), second: CapturedRight<R>(key))
{}
"#;
    let (core, diagnostics) = elaborate(&pair);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn a_contract_record_output_uses_the_actual_returned_key() {
    let base = include_str!("deed-fungible-record.prvb");
    let declarations = base.split_once("fn main()").unwrap().0;
    let client = format!(
        "{declarations}{}{}{}",
        include_str!("deed-record-result-index.prvb"),
        include_str!("deed-record-need.prvb"),
        r#"
fn main() -> u32 {
    let key # {returned: right} = make_right<Piece>();
    let valid = checked_count<Piece, key>() #{value: &right};
    let CapturedRight { count, owned, evidence } = right;
    42
}
"#,
    );
    let source = include_str!("charter-laws.prvb").replace("fn main() -> u32 { 42 }", &client);
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let contract = core
        .program
        .generics
        .functions
        .iter()
        .find(|function| function.definition.name == "make_right")
        .and_then(|function| function.definition.deed_contract.as_ref())
        .unwrap();
    assert_eq!(contract.record_result_indices.len(), 1);
    assert_eq!(contract.record_result_indices[0].1, 0);
    proverb_core::check_program(&core.program).unwrap();

    let runtime = source
        .replace(
            "logic fn make_right<R: ?Discard + Charter>() -> (key: Asset<R>)",
            "fn make_right<R: ?Discard + Charter>(number: u32) -> (key: Asset<R>, answer: u32)",
        )
        .replace("    asset\n}", "    (asset, number)\n}")
        .replace(
            "let key # {returned: right} = make_right<Piece>();",
            "let (key, answer) # {returned: right} = make_right<Piece>(42);",
        )
        .replace("    42\n}", "    answer\n}");
    let (core, diagnostics) = elaborate(&runtime);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let wrong_key = source.replace(
        "    asset\n}",
        "    let (unrelated, extra) = Deed<R>::create(R::empty(), R::valid_empty());\n    unrelated\n}",
    );
    let (_, diagnostics) = elaborate(&wrong_key);
    assert!(
        diagnostics.contains("this return needs a live owned permission record"),
        "{diagnostics}"
    );
}

#[test]
fn whole_record_transfers_follow_runtime_control_flow() {
    let client = include_str!("deed-fungible-record.prvb")
        .replace(
            "    let CapturedRight { count, owned: returned, evidence } = other;\n    let CapturedRight { count, owned, evidence } = value;\n    let valid = Deed<Piece>::validate(&owned);\n    42",
            "    let carried # {returned: carried_right} = return_from_branch<Piece, key>(42, true) #{owned: other};\n    let answer = drain_in_branches<Piece, key>(carried, true) #{owned: carried_right};\n    drain_on_exit<Piece, key>() #{owned: value};\n    answer",
        ) + include_str!("deed-record-edges.prvb");
    let source = include_str!("charter-laws.prvb").replace("fn main() -> u32 { 42 }", &client);
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let one_branch = source.replace(
        "    } else {\n        drain_right<R, key>() #{owned: owned};\n    }",
        "    } else {}",
    );
    let (_, diagnostics) = elaborate(&one_branch);
    assert!(
        diagnostics.contains("paths that merge must agree on which deeds are still held"),
        "{diagnostics}"
    );

    let backedge = source.replace("        break;\n", "        continue;\n");
    let (_, diagnostics) = elaborate(&backedge);
    assert!(
        diagnostics.contains("a loop iteration must preserve the deeds held at its start"),
        "{diagnostics}"
    );
}

#[test]
fn create_checks_inputs_against_the_selected_source_charter() {
    use proverb_core::{
        DeedStep, Stmt, Ty, generics::environment::Scope, logical_witness::check_create_inputs,
    };

    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        r#"
        use std::perm::Asset;
        logic fn keep_asset(slot: Asset<Piece>) -> Asset<Piece> { slot }
        logic fn stake() -> Piece { Piece::empty() }
        logic fn stake_is_valid() -> @(Piece::valid(stake())) {
            rewrite stake() => Piece::empty() using prove!(stake() === unfold!(stake()));
            concrete()
        }
        fn through_charter<R: ?Discard + Charter>() -> u32 { 42 }
        fn main() -> u32 { through_charter<Piece>() }
        "#,
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let mut env = CheckedLogicEnv::new(core.program.logical_definitions.clone()).unwrap();
    let carrier = core
        .program
        .generics
        .impls
        .iter()
        .find(|implementation| implementation.application.name == "std::perm::Charter")
        .unwrap()
        .application
        .receiver
        .clone();
    let constant = |name: &str| Term::Constant {
        name: name.into(),
        levels: vec![],
    };
    let stake = constant("$source logical stake");
    let proof = constant("$source logical stake_is_valid");
    let check = |env: &mut CheckedLogicEnv, carrier: &Ty, stake: &Term, proof: &Term| {
        check_create_inputs(
            env,
            &core.program,
            &Scope::default(),
            &[],
            carrier,
            stake,
            proof,
        )
    };
    check(&mut env, &carrier, &stake, &proof).unwrap();
    assert!(check(&mut env, &carrier, &constant("Bool.true"), &proof).is_err());
    assert!(check(&mut env, &carrier, &stake, &constant("True.intro")).is_err());
    assert!(check(&mut env, &Ty::Bool, &stake, &proof).is_err());

    let asset = core
        .program
        .logical_definitions
        .iter()
        .find(|definition| definition.name == "$source logical keep_asset")
        .expect("the logical asset signature is emitted");
    let Term::Pi { domain, .. } = &asset.r#type else {
        panic!("keep_asset must accept its asset argument");
    };
    let use_asset = Term::LetE {
        r#type: domain.clone(),
        value: Box::new(Term::Bound { index: 0 }),
        body: Box::new(proof.clone()),
    };
    let create = |asset: &str, deed: &str, proof| {
        Stmt::DeedStep(Box::new(DeedStep::Create(
            carrier.clone(),
            stake.clone(),
            proverb_core::DeedInput::Term(proof),
            asset.into(),
            deed.into(),
        )))
    };
    let mut program = core.program;
    let main = program.fns.iter_mut().find(|f| f.name == "main").unwrap();
    main.body = Some(Stmt::Block(vec![
        create("first", "first deed", proof),
        create("second", "second deed", use_asset),
        main.body.take().unwrap(),
    ]));
    proverb_core::check_program(&program).unwrap();
}

#[test]
fn charter_assets_retain_their_carrier() {
    let source = r#"
        use std::perm::{Asset, Charter};
        logic fn preserve<R: ?Discard + Charter, S: ?Discard + Charter>(slot: Asset<R>)
            -> Asset<R> { slot }
        fn with_charter_bound<R: ?Discard + Charter>() -> u32 { 42 }
    "#;
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let asset = core
        .program
        .generics
        .traits
        .iter()
        .find(|interface| interface.charter)
        .and_then(|interface| interface.charter_asset.as_ref())
        .expect("the selected Charter interface designates its Asset family");
    assert!(
        core.program
            .logical_definitions
            .iter()
            .any(|definition| { &definition.name == asset && definition.opaque_body })
    );

    let (_, diagnostics) = elaborate(&source.replace("-> Asset<R>", "-> Asset<S>"));
    assert!(diagnostics.contains("P0200"), "{diagnostics}");
}

#[test]
fn opaque_keys_preserve_their_charter_asset_and_carrier() {
    let laws = include_str!("charter-laws.prvb");
    let other = laws
        .split("logic fn empty_is_valid")
        .next()
        .unwrap()
        .replace("use std::perm::Charter;", "")
        .replace("Piece", "Other")
        .replace("unique", "other_unique");
    let wrapper = "
use std::perm::Asset as Asset;
#[derive(Logical, Copy)]
struct Key { at: Asset<Piece> }

logic fn wrap(at: Asset<Piece>) -> Key { Key { at } }
logic fn unwrap(key: Key) -> Asset<Piece> { key.at }
logic fn asset_preserved(at: Asset<Piece>) -> @((Key { at }).at === at) { _ }

use std::perm::Deed;
logic fn issue() ->
    (at: Asset<Piece>, key: Key, exact: @(key.at === at),
    owned: Deed<Piece>(at, Piece::empty())) {
    let (at, owned) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());
    let key = Key { at };
    let exact = prove(key.at === at);
    (at, key, exact, owned)
}
fn main() -> u32 {
    let (at, key, exact, owned) = issue();
    let valid = Deed<Piece>::validate(&owned);
    42
}
";
    let source = format!(
        "{}{other}{wrapper}",
        laws.replace("fn main() -> u32 { 42 }", "")
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    assert!(core.program.structs.is_empty());

    let wrong = "logic fn wrong(at: Asset<Other>) -> Key { Key { at } }";
    let (_, diagnostics) = elaborate(&format!("{source}{wrong}"));
    assert!(diagnostics.contains("P0200"), "{diagnostics}");

    let wrong_asset = source.replace(
        "    let key = Key { at };",
        "    let (other, other_owned) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());
    let key = Key { at: other };",
    );
    let (_, diagnostics) = elaborate(&wrong_asset);
    assert!(
        diagnostics.contains("P0312") && diagnostics.contains("key.at === at"),
        "{diagnostics}"
    );

    let missing = "
#[derive(Logical, Copy)]
enum Missing { Empty }
#[derive(Logical, Copy)]
struct Invalid { at: Asset<Missing> }
";
    let (_, diagnostics) = elaborate(&format!("{source}{missing}"));
    assert!(
        diagnostics.contains("logical evidence for this trait application")
            && diagnostics.contains("struct Invalid"),
        "{diagnostics}"
    );
}

#[test]
fn packed_permissions_can_project_an_opaque_index() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-opaque-indexed-wrapper.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let changed = source.replace(
        "    let key = Key { at };",
        "    let (other, other_owned) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());
    let key = Key { at: other };",
    );
    let (_, diagnostics) = elaborate(&changed);
    assert!(
        diagnostics.contains("P0312") && diagnostics.contains("key.at === at"),
        "{diagnostics}"
    );

    let different = source.replace(
        "    let equal = Right::same(&right, &right);",
        "    let (other_key, other) = issue();
    let equal = Right::same(&right, &other);
    let Right { owned: different } = other;",
    );
    let (_, diagnostics) = elaborate(&different);
    assert!(
        diagnostics.contains("arguments disagree on a logical parameter"),
        "{diagnostics}"
    );
}

#[test]
fn opaque_permission_contract_checks_its_index_and_fungible_law() {
    let source = include_str!("charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("deed-opaque-record-contract.prvb"),
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let runtime = source
        .replace(
            "logic fn relay<key: Key>()",
            "fn relay<key: Key>(data: u32) -> u32",
        )
        .replace(
            "    let checked = inspect<key>();",
            "    let checked = inspect<key>();\n    data",
        )
        .replace(
            "let _ # {returned: preserved} = relay()",
            "let data # {returned: preserved} = relay(42)",
        )
        .replace("    42\n}", "    data\n}");
    let (core, diagnostics) = elaborate(&runtime);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let no_law = source.replace(
        "impl<key: Key> Fungible for Right(key) {
    logic fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ }
}",
        "",
    );
    let (_, diagnostics) = elaborate(&no_law);
    assert!(
        diagnostics.contains("permission needs a checked Fungible implementation"),
        "{diagnostics}"
    );

    let omitted = source.replace("inspect() # {held: &right}", "inspect()");
    let (_, diagnostics) = elaborate(&omitted);
    assert!(
        diagnostics.contains("call does not determine logical parameter `key`"),
        "{diagnostics}"
    );

    let consumed = source.replace("= preserved;", "= right;");
    let (_, diagnostics) = elaborate(&consumed);
    assert!(diagnostics.contains("P0200"), "{diagnostics}");
}

#[test]
fn borrowed_alive_lookup_fixes_the_key_and_prefers_an_unnamed_match() {
    let source = r#"
        use std::lifetime::{Alive, Lifetime};
        fn touch<k: Lifetime>() needs(&Alive(k)) {}
        fn multiple<k: Lifetime>() needs(first: &Alive(k), &Alive(k), last: &Alive(k)) {
            touch<k>();
        }
        fn example(n: u32) {
            using<key> n.lend() as reference {
                multiple<key>();
            }
        }
    "#;
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let caller = core
        .program
        .generics
        .functions
        .iter()
        .find(|f| f.definition.name == "multiple")
        .unwrap();
    let preferred = &caller.definition.needs[1].name;
    let body = serde_json::to_value(&caller.definition.body)
        .unwrap()
        .to_string();
    assert!(body.contains(&format!(r#""Shr":"{preferred}""#)), "{body}");

    let (_, diagnostics) = elaborate(&source.replace("multiple<key>();", "multiple();"));
    assert!(
        diagnostics.contains("P0321") && diagnostics.contains("call does not fix the lifetime key"),
        "{diagnostics}"
    );
}

#[test]
fn using_block_with_semicolon_requires_a_discardable_result() {
    let source = r#"#[derive(!Discard)] struct Ticket { n: u32 }
        fn bad(n: u32) { using<key> n.lend() as r { Ticket { n: r.get() } }; }"#;
    let (_, diagnostics) = elaborate(source);
    assert!(diagnostics.contains("P0320"), "{diagnostics}");
}

#[test]
fn unit_contract_inputs_are_checked_before_erasure() {
    let source = r#"
        fn pass() -> u32 needs(value: (), read: &(), left: &mut (), right: &mut ()) {
            left = value;
            right = read;
            42
        }
        fn main() -> u32 {
            let read = ();
            let mut left = ();
            let mut right = ();
            pass();
            pass() # ((), &read, &mut left, &mut right)
        }
    "#;
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let signature = core.program.fns.iter().find(|f| f.name == "pass").unwrap();
    use proverb_core::{Mode, Ty};
    assert_eq!(
        signature
            .params
            .iter()
            .map(|p| (p.mode, &p.ty))
            .collect::<Vec<_>>(),
        [
            (Mode::Val, &Ty::Unit),
            (Mode::Shr, &Ty::Unit),
            (Mode::Mut, &Ty::Unit),
            (Mode::Mut, &Ty::Unit)
        ],
    );

    let source = source.replace("&mut left, &mut right", "&mut left, &mut left");
    let (_, diagnostics) = elaborate(&source);
    assert!(
        diagnostics.contains("overlapping mutable contract arguments"),
        "{diagnostics}"
    );
}

#[test]
fn sparse_unit_arguments_use_the_selected_declaration_labels() {
    let source = r#"
        fn pass() -> u32 needs(value: (), read: &(), left: &mut (), right: &mut ()) { 42 }
        fn main() -> u32 {
            let mut actual = ();
            pass() # {right: &mut actual, value: ()}
        }
    "#;
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    for (arguments, expected) in [
        (
            "right: &mut actual, right: &mut actual",
            "the same contract entry is supplied twice",
        ),
        (
            "other: &mut actual",
            "the called function has no contract entry of this name",
        ),
        (
            "right: &mut actual, left: &mut actual",
            "overlapping mutable contract arguments",
        ),
    ] {
        let rejected = source.replace("right: &mut actual, value: ()", arguments);
        let (_, diagnostics) = elaborate(&rejected);
        assert!(diagnostics.contains(expected), "{diagnostics}");
    }
}

#[test]
fn unit_arguments_and_typed_requirements_are_checked_together() {
    let source = r#"
        fn amount(flag: bool) -> (value: u32)
            needs(mark: &(), write: &mut (), @(snap!(flag) === true))
            gives(@(model!(value) === 42), @(snap!(final!(write)) === snap!(mark)))
        {
            write = mark;
            42
        }
        fn main() -> (answer: u32) gives(@(model!(answer) === 42)) { amount(true) }
    "#;
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let amount = core
        .program
        .fns
        .iter()
        .find(|f| f.name == "amount")
        .unwrap();
    let contract = amount.typed_postcondition.as_ref().unwrap();
    assert!(contract.requirement.is_some());
    assert_eq!(amount.params.len(), 3);

    let (_, diagnostics) = elaborate(&source.replace("amount(true)", "amount(false)"));
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn shared_permission_tuples_check_each_leaf_and_preserve_proof_requirements() {
    let source = include_str!("shared-permission-tuples.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let pair = &core
        .program
        .generics
        .functions
        .iter()
        .find(|f| f.definition.name == "pair")
        .unwrap()
        .definition;
    assert_eq!(pair.needs.len(), 2);
    assert_ne!(pair.needs[0].name, pair.needs[1].name);
    assert_ne!(pair.needs[0].ty, pair.needs[1].ty);

    let (_, diagnostics) = elaborate(&source.replace("needs(&Alive(k))", "needs(&())"));
    assert!(diagnostics.contains("P0224"), "{diagnostics}");
    let other_key = format!(
        "{source}\nfn missing<k: Lifetime, j: Lifetime>() needs(&Alive(k)) {{ pair<k, j>(); }}"
    );
    let (_, diagnostics) = elaborate(&other_key);
    assert!(diagnostics.contains("P0224"), "{diagnostics}");
    let (_, diagnostics) = elaborate(&source.replace("(Alive(j), ())", "(Alive(j), u32)"));
    assert!(
        diagnostics.contains("this permission type in a shared tuple"),
        "{diagnostics}"
    );
    let (core, diagnostics) = elaborate(&source.replace("identity(42)", "identity(41)"));
    assert!(!diagnostics.is_empty() || proverb_core::check_program(&core.program).is_err());
}

#[test]
fn an_expected_result_cannot_choose_the_lifetime_in_needs() {
    let source = r#"
        use std::lifetime::{Alive, Lifetime, Ref};
        fn keep<k: Lifetime>() -> Ref<k, u32> needs(&Alive(k)) { keep<k>() }
        fn caller<k: Lifetime>() -> Ref<k, u32> needs(&Alive(k)) { keep() }
    "#;
    let (_, diagnostics) = elaborate(source);
    assert!(diagnostics.contains("P0321"), "{diagnostics}");
    let (_, diagnostics) = elaborate(&source.replace("{ keep() }", "{ keep<k>() }"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
}

#[test]
fn erased_steps_move_and_return_owned_alive_permissions() {
    let source = r#"
        use std::lifetime::{Alive, Lifetime};

        logic fn relay<k: Lifetime>() needs(own: Alive(k)) gives(Alive(k)) {}
        logic fn observe_mut<k: Lifetime>() needs(&mut Alive(k)) {}

        logic fn forward<k: Lifetime>() needs(own: Alive(k)) gives(Alive(k)) {
            let _ # returned = relay<k>() # (own);
            observe_mut<k>() # (&mut returned);
            relay<k>();
        }

        fn from_runtime<k: Lifetime>(value: u32) -> u32 needs(Alive(k)) gives(Alive(k)) {
            forward<k>();
            value
        }

        fn through_runtime<k: Lifetime>(value: u32) -> u32 needs(own: Alive(k)) gives(Alive(k)) {
            let result # returned = from_runtime<k>(value) # (own);
            observe_mut<k>() # (&mut returned);
            result
        }

        fn main() -> u32 { 42 }
    "#;
    let (lowered, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&lowered.program).unwrap();

    let pinned_by_accessor = format!(
        "{source}{}",
        r#"
        use std::lifetime::Ref;
        fn while_accessing<k: Lifetime>(r: Ref<k, u32>) -> u32
            needs(Alive(k)) gives(Alive(k))
        {
            let view = &r.deref();
            relay<k>();
            view
        }
    "#
    );
    let (_, diagnostics) = elaborate(&pinned_by_accessor);
    assert!(
        diagnostics.contains("no permission in scope matches the lifetime and passing mode"),
        "{diagnostics}"
    );

    let (_, diagnostics) = elaborate(&source.replace(
        "fn through_runtime<k: Lifetime>(value: u32) -> u32 needs(own: Alive(k)) gives(Alive(k))",
        "fn through_runtime<k: Lifetime>(value: u32) -> u32 needs(own: &Alive(k)) gives(Alive(k))",
    ));
    assert!(
        diagnostics.contains("no permission in scope matches the lifetime and passing mode"),
        "{diagnostics}"
    );

    let (_, diagnostics) = elaborate(&source.replace("&mut returned", "&mut own"));
    assert!(
        diagnostics.contains("P0224")
            && diagnostics.contains("no permission in scope matches the lifetime and passing mode"),
        "{diagnostics}"
    );

    let anonymous = source
        .replace("let _ # returned = relay<k>() # (own);", "relay<k>();")
        .replace("observe_mut<k>() # (&mut returned);", "observe_mut<k>();");
    let (lowered, diagnostics) = elaborate(&anonymous);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&lowered.program).unwrap();

    let (_, diagnostics) = elaborate(&source.replace(
        "needs(own: Alive(k)) gives(Alive(k)) {}",
        "needs(own: &Alive(k)) gives(Alive(k)) {}",
    ));
    assert!(
        diagnostics.contains("P0224")
            && diagnostics.contains("cannot return the Alive permission this function promises"),
        "{diagnostics}"
    );

    let (_, diagnostics) = elaborate(&source.replace(
        "fn relay<k: Lifetime>() needs(own: Alive(k)) gives(Alive(k))",
        "fn relay<k: Lifetime>() needs(own: Alive(k))",
    ));
    assert!(
        diagnostics.contains("P0320")
            && diagnostics.contains("still holds an owned Alive permission"),
        "{diagnostics}"
    );
}

#[test]
fn alive_moves_through_struct_fields_and_aggregate_calls() {
    let source = r#"
        use std::lifetime::{Alive, Lifetime};
        #[derive(!Discard)]
        struct Envelope<k: Lifetime> { data: u32, permission: Alive(k) }

        fn wrap<k: Lifetime>(data: u32) -> Envelope<k> needs(permission: Alive(k)) {
            Envelope { data, permission }
        }
        fn unwrap<k: Lifetime>(envelope: Envelope<k>) -> u32 gives(Alive(k)) {
            let Envelope { data, permission } = envelope;
            data
        }
        fn refill<k: Lifetime>(envelope: &mut Envelope<k>) {
            let deed = envelope.permission;
            envelope.permission = deed;
        }
        fn relay<k: Lifetime>(data: u32) -> u32 needs(Alive(k)) gives(Alive(k)) {
            let mut envelope = wrap<k>(data);
            refill(&mut envelope);
            unwrap(envelope)
        }
        fn main() -> u32 { 42 }
    "#;
    let (lowered, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&lowered.program).unwrap();

    let (_, diagnostics) =
        elaborate(&source.replace("permission: Alive(k)) {", "permission: &Alive(k)) {"));
    assert!(
        diagnostics.contains("this field needs an available owned Alive permission"),
        "{diagnostics}"
    );

    let (_, diagnostics) = elaborate(&source.replace(
        "envelope.permission = deed;",
        "let again = envelope.permission;",
    ));
    assert!(
        diagnostics.contains("used after") || diagnostics.contains("was moved"),
        "{diagnostics}"
    );
}

#[test]
fn alive_moves_through_ordinary_parameters_and_results() {
    let source = r#"
        use std::lifetime::{Alive, Lifetime};

        logic fn pass<k: Lifetime>(input: Alive(k)) -> Alive(k) { input }
        logic fn borrow<k: Lifetime>(input: &Alive(k)) {}
        fn transfer<k: Lifetime>(input: Alive(k)) -> Alive(k) {
            let next = pass(input);
            borrow(&next);
            next
        }
        fn relay<k: Lifetime>() -> u32 needs(own: Alive(k)) gives(Alive(k)) {
            let received = transfer(own);
            borrow(&received);
            42
        }
        fn main() -> u32 { 42 }
    "#;
    let (lowered, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&lowered.program).unwrap();

    let (_, diagnostics) = elaborate(&source.replace("borrow(&next);", "borrow(&input);"));
    assert!(
        diagnostics.contains("no permission in scope matches the lifetime and passing mode"),
        "{diagnostics}"
    );
}

#[test]
fn ordinary_data_and_permissions_keep_their_argument_order() {
    let source = r#"
        use std::lifetime::{Alive, Lifetime};

        fn inspect<k: Lifetime>(permission: &Alive(k)) -> u32 { 42 }
        fn carry<k: Lifetime>(data: u32, permission: Alive(k)) -> u32 gives(Alive(k)) { data }
        fn relay<k: Lifetime>() -> u32 needs(own: Alive(k)) gives(Alive(k)) {
            carry(inspect(&own), own)
        }
    "#;
    let (lowered, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&lowered.program).unwrap();

    let consuming_first = source
        .replace(
            "data: u32, permission: Alive(k)",
            "permission: Alive(k), data: u32",
        )
        .replace("carry(inspect(&own), own)", "carry(own, inspect(&own))");
    let (_, diagnostics) = elaborate(&consuming_first);
    assert!(
        diagnostics.contains("no permission in scope matches the lifetime and passing mode"),
        "{diagnostics}"
    );
}

#[test]
fn owned_permissions_follow_only_the_reaching_conditional_arms() {
    let source = r#"
        use std::lifetime::{Alive, Lifetime};
        #[derive(!Discard)]
        struct Saved<k: Lifetime> { permission: Alive(k) }
        logic fn relay<k: Lifetime>(own: Alive(k)) -> Alive(k) { own }
        logic fn inspect<k: Lifetime>(own: &Alive(k)) {}

        fn early<k: Lifetime>(choose: bool) -> u32 needs(own: Alive(k)) gives(Alive(k)) {
            if choose {
                let carried = relay(own);
                return 42;
            }
            inspect(&own);
            7
        }
        fn terminal<k: Lifetime>(own: Alive(k), choose: bool) -> Alive(k) {
            if choose { let left = relay(own); left }
            else { let right = relay(own); right }
        }
        fn both_continue<k: Lifetime>(choose: bool) -> u32 needs(own: Alive(k)) gives(Alive(k)) {
            let n = if choose { inspect(&own); 42u32 } else { 7u32 };
            n
        }
        fn through_block<k: Lifetime>(own: Alive(k)) -> Saved<k> {
            let saved: Saved<k>;
            {
                let inner = relay(own);
                saved = Saved { permission: inner };
            }
            saved
        }
    "#;
    let (lowered, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&lowered.program).unwrap();

    let leaking = source.replace("return 42;", "42;");
    let (_, diagnostics) = elaborate(&leaking);
    assert!(diagnostics.contains("P0320"), "{diagnostics}");
    assert!(
        diagnostics.contains("leaving this block would discard"),
        "{diagnostics}"
    );
}

#[test]
fn a_short_circuit_operand_cannot_change_live_permissions_on_only_one_path() {
    let source = r#"
        use std::lifetime::{Alive, Lifetime};
        fn check<k: Lifetime>(own: Alive(k)) -> bool gives(Alive(k)) { true }
        fn run<k: Lifetime>(try_it: bool) -> bool needs(own: Alive(k)) gives(Alive(k)) {
            try_it && check(own)
        }
    "#;
    let (_, diagnostics) = elaborate(source);
    assert!(diagnostics.contains("P0322"), "{diagnostics}");
}

#[test]
fn owned_permissions_agree_on_loop_backedges_and_exits() {
    let source = r#"
        use std::lifetime::{Alive, Lifetime};
        logic fn inspect<k: Lifetime>(own: &Alive(k)) {}
        fn run<k: Lifetime>(again: bool) -> u32 needs(own: Alive(k)) gives(Alive(k)) {
            while again {
                inspect(&own);
                if again { continue; }
                break;
            }
            loop {
                if again { return 42; }
                break;
            }
            inspect(&own);
            7
        }
    "#;
    let (lowered, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&lowered.program).unwrap();

    let backedge = r#"
        use std::lifetime::{Alive, Lifetime};
        logic fn relay<k: Lifetime>(own: Alive(k)) -> Alive(k) { own }
        fn run<k: Lifetime>(again: bool) -> u32 needs(own: Alive(k)) gives(Alive(k)) {
            while again {
                let replacement = relay(own);
                continue;
            }
            7
        }
    "#;
    let (_, diagnostics) = elaborate(backedge);
    assert!(diagnostics.contains("P0322"), "{diagnostics}");
    assert!(
        diagnostics.contains("the next iteration must start with the same permissions"),
        "{diagnostics}"
    );

    let exits = r#"
        use std::lifetime::{Alive, Lifetime};
        fn consume<k: Lifetime>(own: Alive(k)) -> u32 { abort!() }
        fn run<k: Lifetime>(again: bool) -> u32 needs(own: Alive(k)) gives(Alive(k)) {
            while again {
                consume(own);
                break;
            }
            7
        }
    "#;
    let (_, diagnostics) = elaborate(exits);
    assert!(diagnostics.contains("P0322"), "{diagnostics}");
    assert!(
        diagnostics.contains("every exit from the loop must leave the same permissions"),
        "{diagnostics}"
    );
}

#[test]
fn match_arms_track_ownership_of_outer_permissions() {
    let source = r#"
        use std::lifetime::{Alive, Lifetime};
        enum Choice { Early, Continue(u32), Other }
        logic fn relay<k: Lifetime>(own: Alive(k)) -> Alive(k) { own }
        logic fn inspect<k: Lifetime>(own: &Alive(k)) {}
        fn consume<k: Lifetime>(own: Alive(k)) -> bool { abort!() }

        fn by_tag<k: Lifetime>(choice: Choice) -> u32 needs(own: Alive(k)) gives(Alive(k)) {
            match choice {
                Choice::Early => { let carried = relay(own); return 42; }
                Choice::Continue(_) => inspect(&own),
                Choice::Other => {}
            }
            7
        }
        fn by_literal<k: Lifetime>(code: u32, check: bool) -> u32
            needs(own: Alive(k)) gives(Alive(k)) {
            match code {
                42 if check => { let carried = relay(own); return 42; }
                42 => inspect(&own),
                _ => {}
            }
            7
        }
        fn terminal<k: Lifetime>(own: Alive(k), flag: bool) -> Alive(k) {
            return match flag {
                true => relay(own),
                false => relay(own)
            };
        }
        fn after_guard<k: Lifetime>(own: Alive(k), flag: bool) -> u32 {
            match flag {
                _ if consume(own) => 42,
                _ => 7
            }
        }
    "#;
    let (lowered, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&lowered.program).unwrap();

    let disagreement = source.replace("Choice::Other => {}", "Choice::Other => { consume(own); }");
    let (_, diagnostics) = elaborate(&disagreement);
    assert!(diagnostics.contains("P0322"), "{diagnostics}");
    assert!(
        diagnostics.contains("the arms that continue must agree on which permissions they own"),
        "{diagnostics}"
    );
}

#[test]
fn erased_steps_retain_generic_arguments_through_elaboration() {
    let source = String::from(include_str!("charter-laws.prvb"))
        + r#"
        use std::lifetime::{Alive, Lifetime};
        logic fn transfer<R: ?Discard + Charter, k: Lifetime>(own: Alive(k)) -> Alive(k) { own }
        logic fn forward<R: ?Discard + Charter, k: Lifetime>(own: Alive(k)) -> Alive(k) {
            transfer<R, k>(own)
        }
        fn run<k: Lifetime>() -> u32 needs(own: Alive(k)) gives(Alive(k)) {
            let returned = forward<Piece, k>(own);
            42
        }
    "#;
    let (lowered, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let charter = lowered.program.generics.traits.iter().find(|t| t.charter);
    assert_eq!(charter.map(|t| t.name.as_str()), Some("std::perm::Charter"));
    assert!(
        lowered
            .program
            .generics
            .functions
            .iter()
            .any(|declaration| {
                declaration.definition.permission_step
                    && declaration.definition.name.ends_with("forward")
            })
    );
    proverb_core::check_program(&lowered.program).unwrap();
    let mut missing_evidence = lowered.program;
    let implementation = missing_evidence
        .generics
        .impls
        .iter_mut()
        .find(|implementation| implementation.application.name.ends_with("::Charter"))
        .expect("Charter implementation in Core");
    assert!(implementation.logical_witness.take().is_some());
    let error = proverb_core::check_program(&missing_evidence).unwrap_err();
    assert!(
        error.contains("missing the trait's logical witness"),
        "{error}"
    );
}

#[test]
fn a_mutable_lending_scope_excludes_the_owner_and_forgets_the_old_value() {
    let source = r#"
        fn main() -> u32 {
            let mut x = 5u32;
            {
                using x.lend_mut() as mut r {
                    let view = &mut r.deref_mut();
                    view = 42u32;
                }
            }
            x
        }
    "#;
    let (lowered, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let end = lowered
        .program
        .generics
        .functions
        .iter()
        .map(|function| &function.definition)
        .find(|function| function.intrinsic == Some(proverb_core::Intrinsic::EndMutableLifetime))
        .unwrap();
    let key = proverb_core::Term::Var(end.lparams[0].clone());
    assert_eq!(end.gives_p, [proverb_core::intrinsics::dead_lifetime(key)]);

    let conflicting = source.replace("view = 42u32;", "let read = x; view = read;");
    let (_, diagnostics) = elaborate(&conflicting);
    assert!(diagnostics.contains("P0307"), "{diagnostics}");

    let stale = source.replace(
        "            x
",
        "            prove(x === 5);
            x
",
    );
    let (program, diagnostics) = elaborate(&stale);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let error = proverb_core::check_program(&program.program).unwrap_err();
    assert!(error.contains("cannot prove"), "{error}");
}

#[test]
fn death_evidence_is_a_sealed_indexed_proposition() {
    let source = r#"
        use std::lifetime::{Dead, Lifetime};
        logic fn forward<k: Lifetime>(evidence: @Dead(k)) -> @Dead(k) { evidence }
    "#;
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let (_, diagnostics) = elaborate(&source.replace("{ evidence }", "{ _ }"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    // A proof in the parameter is legitimate, but a bare hole cannot
    // manufacture evidence when the scope supplies none.
    let (_, diagnostics) = elaborate(
        &source
            .replace("evidence: @Dead(k)", "")
            .replace("{ evidence }", "{ _ }"),
    );
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
    let other = source
        .replace("k: Lifetime", "k: Lifetime, other: Lifetime")
        .replace("-> @Dead(k)", "-> @Dead(other)");
    let (_, diagnostics) = elaborate(&other);
    assert!(diagnostics.contains("P0200"), "{diagnostics}");
}
#[test]
fn source_steps_borrow_the_same_alive_capability_without_a_runtime_call() {
    let source = r#"
        use std::lifetime::{Alive, Lifetime};
        logic fn observe<k: Lifetime>() needs(&Alive(k)) {}
        logic fn forward<k: Lifetime>() needs(&Alive(k)) { observe<k>(); }

        fn main() -> u32 {
            let x = 42u32;
            using<k> x.lend() as r {
                forward<k>();
                r.get()
            }
        }
    "#;
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    assert!(
        core.program
            .fns
            .iter()
            .any(|f| f.name == "observe" && f.permission_step)
    );
    proverb_core::check_program(&core.program).unwrap();

    let (_, diagnostics) = elaborate(&source.replace("forward<k>();", "forward();"));
    assert!(diagnostics.contains("P0321"), "{diagnostics}");

    let term = source.to_owned()
        + "
logic fn bad<k: Lifetime>() -> @(observe<k>() === ()) { _ }";
    let (_, diagnostics) = elaborate(&term);
    assert!(diagnostics.contains("P0230"), "{diagnostics}");
}
#[test]
fn runtime_lifetime_value_arguments_keep_their_binders() {
    let source = include_str!("runtime-lifetime-parameters.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    assert!(
        core.program
            .generics
            .structs
            .iter()
            .any(|s| { s.definition.name.ends_with("::lifetime::Ref") && s.indices == ["k"] })
    );

    for bad in [
        source
            .replace("fn use_index<k: Key>", "fn use_index<k: Key, other: Key>")
            .replace("forward<k, u32>(y)", "forward<other, u32>(y)"),
        source
            .replace("fn use_index<k: Key>", "fn use_index<k: Key, other: Nat>")
            .replace("forward<k, u32>(y)", "forward<other, u32>(y)"),
    ] {
        let resolved = resolve(PackageSource::from_example(&bad));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let diagnostics = proverb_types::check(&resolved, 1).render(&resolved);
        assert!(diagnostics.contains("P0200"), "{bad}\n{diagnostics}");
    }
    let missing = source.replace(
        "fn read_through_std<k: Key>(r: Shared<k, u32>) -> u32\n    needs(&Alive(k))",
        "fn read_through_std<k: Key>(r: Shared<k, u32>) -> u32",
    );
    let (_, diagnostics) = elaborate(&missing);
    assert!(
        diagnostics.contains("P0224") && diagnostics.contains("no matching permission in scope"),
        "{diagnostics}"
    );
}

#[test]
fn shared_scope_key_does_not_escape_and_held_place_cannot_change() {
    use proverb_types::codes::USING_KEY_ESCAPE;
    for text in [
        "fn bad(n: u32) { let out; { using n.lend() as r { out = r; } } }",
        "fn bad(n: u32) { let out = using n.lend() as r { r }; }",
        "fn bad(n: u32) { let out = { using n.lend() as r { r } }; }",
    ] {
        let resolved = resolve(PackageSource::from_example(text));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = proverb_types::check_with_locals(&resolved, 1);
        let errors: Vec<_> = checked.files[resolved.world.root_file().0 as usize]
            .diags
            .iter()
            .filter(|d| !d.is_warning())
            .collect();
        assert_eq!(errors.len(), 1, "{}", checked.render(&resolved));
        assert_eq!(errors[0].code, USING_KEY_ESCAPE);
        assert!(
            checked
                .render(&resolved)
                .contains("this value carries a scope's lifetime outside that scope")
        );
    }
    let (_, report) = elaborate("fn bad() { let mut n = 0u32; using n.lend() as r { n = 1; } }");
    assert!(report.contains("P0307"), "{report}");
}

#[test]
fn logical_value_arguments_keep_their_binders() {
    let source = include_str!("logical-value-parameters.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let wrong_key = source.replace("key_is_kept<key>(other)", "key_is_kept<other>(other)");
    let (_, diagnostics) = elaborate(&wrong_key);
    assert!(diagnostics.contains("P0200"), "{diagnostics}");
    let wrong_type = source.replace("key_is_kept<key>(other)", "key_is_kept<unused>(other)");
    let (_, diagnostics) = elaborate(&wrong_type);
    assert!(diagnostics.contains("P0200"), "{diagnostics}");
}

#[test]
fn standard_lifetime_is_an_opaque_logical_value_type() {
    let source = include_str!("opaque-lifetime.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    assert!(core.program.structs.is_empty());
    assert!(
        core.program.generics.impls.iter().all(|implementation| {
            implementation
                .application
                .receiver
                .decl_name()
                .is_none_or(|name| !name.ends_with("::lifetime::State"))
        }),
        "using the opaque Lifetime API does not require the private charter witness"
    );

    for (bad, expected) in [
        ("logic fn forge(n: Nat) -> Lifetime { n }", "P0200"),
        ("logic fn inspect(k: Lifetime) -> () { k.asset }", "P0204"),
        (
            "logic fn construct() -> Lifetime { Lifetime { asset: 0 } }",
            "P0204",
        ),
        (
            "#[derive(Logical, Copy)] struct Key { n: Nat }
          logic fn wrong(k: Lifetime) -> Key { k }",
            "P0200",
        ),
        ("fn bad(k: Lifetime) -> Lifetime { k }", "P0300"),
    ] {
        let (_, diagnostics) = elaborate(bad);
        assert!(diagnostics.contains(expected), "{bad}\n{diagnostics}");
    }
}

#[test]
fn opaque_logical_fields_are_available_only_in_their_visibility_scope() {
    let library = "
// file: main/keys/key.prvb
#[derive(Logical, Copy)]
pub struct Key { number: Nat }
#[derive(Logical, Copy)]
pub struct Other { number: Nat }

pub logic fn make(number: Nat) -> Key { Key { number } }
pub logic fn inspect(key: Key) -> Nat { key.number }
logic fn checked_round_trip(n: Nat) -> @((Key { number: n }).number === n) { _ }
logic fn direct(n: Nat) -> Nat { (Key { number: n }).number }
logic fn through_local(n: Nat) -> Nat {
    let key = Key { number: n };
    key.number
}
";
    let client = "
// file: main/main.prvb
use main::keys::{Key as Imported, make, inspect};
logic fn round(n: Nat) -> Nat { inspect(make(n)) }
fn main() -> u32 { 42 }
";
    let (core, diagnostics) = elaborate(&format!("{library}{client}"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    assert!(core.program.structs.is_empty());
    proverb_core::check_program(&core.program).unwrap();

    for (bad, expected) in [
        (
            "logic fn hidden(n: Nat) -> Imported { Imported { number: n } }",
            "P0204",
        ),
        ("logic fn hidden(k: Imported) -> Nat { k.number }", "P0204"),
        ("logic fn coerce(n: Nat) -> Imported { n }", "P0200"),
    ] {
        let (_, diagnostics) = elaborate(&format!("{library}{client}{bad}"));
        assert!(diagnostics.contains(expected), "{bad}\n{diagnostics}");
    }

    for (bad, expected) in [
        ("logic fn bad() -> Key { Key { number: true } }", "P0200"),
        ("logic fn bad() -> Key { Key {} }", "P0205"),
        ("logic fn bad(k: Other) -> Key { k }", "P0200"),
        (
            "logic fn wrong(n: Nat) -> @((Key { number: n }).number === n + 1) { _ }",
            "P0312",
        ),
    ] {
        let (_, diagnostics) = elaborate(&format!("{library}{bad}\n{client}"));
        assert!(diagnostics.contains(expected), "{bad}\n{diagnostics}");
    }
}

#[test]
fn importing_a_pending_standard_function_cannot_supply_an_executable_body() {
    let source = include_str!("source-std-functions.prvb").replace("entry(42)", "pending()");
    let mut sources = PackageSource::from_example(&source);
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
    let report = lowered.render(&resolved);
    assert!(
        report.contains("P0300") && report.contains("pending()"),
        "{report}"
    );
    assert!(
        lowered
            .program
            .fns
            .iter()
            .all(|f| !f.name.ends_with("::pending"))
    );
}

#[test]
fn explicit_models_use_the_resolved_place_and_current_version() {
    let source = include_str!("generic-explicit-model.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let stale = source.replace(
        "prove(model!(before) === before) by old",
        "prove(model!(n) === before) by old",
    );
    let (_, diagnostics) = elaborate(&stale);
    assert!(diagnostics.contains("P0200"), "{diagnostics}");

    let alias = "logic fn model(x: Nat) -> Nat { x + 1 } logic fn check(x: Nat) -> @(model(x + 1) === x + 2) { rewrite model(x + 1) => (x + 2) using prove!(model(x + 1) === unfold!(model(x + 1))); _ }";
    let (_, diagnostics) = elaborate(alias);
    assert!(diagnostics.is_empty(), "{diagnostics}");

    let private = "// file: library/store/value.prvb\npub struct Value { n: u32 }\n// file: library/client.prvb\nuse library::store::Value; fn bad(x: &Value) -> (r: u32) gives(@(r === model!(x.n))) { 0 }";
    let diagnostics = rejected(private);
    assert!(diagnostics.contains("P0204"), "{diagnostics}");
}

#[test]
fn model_forms_respect_place_identity_and_scope() {
    let (_, diagnostics) = elaborate(
        "logic fn model(x:Nat)->Nat { x+1 } logic fn keep(x:Nat)->@(model!(x) === x) { _ } logic fn other(x:Nat)->@(model(x) === x+1) { rewrite model(x) => (x+1) using prove!(model(x) === unfold!(model(x))); _ }",
    );
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let stale_final = include_str!("generic-explicit-model.prvb")
        .replace("model!(final!(x)).flag", "model!(x).flag");
    let (_, diagnostics) = elaborate(&stale_final);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
    for (invalid, reason) in [
        ("logic fn bad(n:Nat)->@(model!(n+1) === n+1) { _ }", "P0220"),
        (
            "fn gate(x:u32) needs(@(model!(x) === 3)) {} fn g(){gate(4);}",
            "P0312",
        ),
        (
            "fn gate(x:&mut bool) needs(@(model!(final!(x)) === true)) {}",
            "final outside a mutable parameter",
        ),
        (
            "// file: library/store/value.prvb\npub struct Value { flag: bool }\n// file: library/client.prvb\nuse library::store::Value; fn bad(x:Value) needs(@(model!(x).flag === true)) {}",
            "P0204",
        ),
    ] {
        let (_, diagnostics) = elaborate(invalid);
        assert!(diagnostics.contains(reason), "{invalid}: {diagnostics}");
    }
}

#[test]
fn diverging_initializers_preserve_control_independently_of_binding_types() {
    let source = include_str!("generic-diverging-initializers.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for source in [
        "fn f(c:bool)->u32 { let h:@(0 === 0) = if c { return 1; } else { _ }; }",
        "fn f()->u32 { let h:bool; }",
        "fn f(c:bool)->u32 { let h:@(0 === 0) = if c { return 1; } else { return 2; }; let wrong:bool=0u32; }",
    ] {
        let resolved = resolve(PackageSource::from_example(source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = proverb_types::check_with_locals(&resolved, 1);
        let diagnostics = checked.render(&resolved);
        assert!(diagnostics.contains("P0200"), "{source}\n{diagnostics}");
    }
}

#[test]
fn recursive_propositions_check_positive_layers_without_assuming_inhabitants() {
    let source = include_str!("generic-recursive-proposition.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for (source, code) in [
        (
            "prop Empty(n:Nat) { Again => { Empty(n) } } logic fn invent(n:Nat)->@Empty(n) { Empty::Again @ _ }",
            "P0312",
        ),
        (
            "prop Bad(n:Nat) { Contra => { Bad(n) ==> (n === n) } }",
            "P0200",
        ),
        (
            "prop Bad(n:Nat) { Contra => { forall |m:Nat| Bad(m) ==> (n === n) } }",
            "P0200",
        ),
        (
            "prop Bad(n:Nat) { Contra(h:@Bad(n)) => { n === n } }",
            "P0300",
        ),
        (
            "prop A(n:Nat) { Step => { B(n) } } prop B(n:Nat) { Step => { A(n) } }",
            "P0300",
        ),
        ("prop Bad(p: Prop) { Step => { Bad(Bad(p)) } }", "P0300"),
    ] {
        let (core, diagnostics) = elaborate(source);
        assert!(diagnostics.contains(code), "{source}\n{diagnostics}");
        assert!(core.program.logical_definitions.is_empty());
    }
}

#[test]
fn a_visible_proposition_exposes_its_arms_to_a_proof_holder() {
    let source = "// file: lib/proofs/base.prvb
pub prop Public(n: Nat) { Zero => { n === 0 } }
prop Private(n: Nat) { Zero => { n === 0 } }
// file: lib/client.prvb
use lib::proofs::Public as Alias;
logic fn construct() -> @Alias(0) { Alias::Zero @ _ }
logic fn extract(n: Nat, h: @Alias(n)) -> @(n === 0) { match h { Alias::Zero @ fact => fact } }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let private = source.replace(
        "use lib::proofs::Public as Alias",
        "use lib::proofs::Private as Alias",
    );
    let resolved = resolve(PackageSource::from_example(&private));
    let diagnostics = resolved.render();
    assert!(
        resolved.errors() > 0 && diagnostics.contains("Private"),
        "{diagnostics}"
    );
}

#[test]
fn standard_propositions_follow_resolved_families_and_check_their_helpers() {
    let app = "use std::boards::Reported as Fact;
        logic fn preserve(n: Nat, h: @Fact(n)) -> @Fact(n) {
            match h { Fact::Sample @ evidence => Fact::Sample @ evidence }
        }
        fn main() -> u32 { 42 }";
    let library = "pub prop Reading(n: Nat) { Known => { limit(n) } }
        pub logic fn limit(n: Nat) -> Prop { n === 42 }
        pub prop Reported(n: Nat) { Sample => { Reading(n) } }
        prop Unused(n: Nat) { Other => { unused(n) } }
        pub logic fn unused(n: Nat) -> Prop { let h = prove(n === 0); n === 42 }";
    let run = |library: &str| {
        let mut packages = proverb_resolve::with_std(PackageSource::from_example(app));
        let std = packages.iter_mut().find(|p| p.standard).unwrap();
        std.files
            .push(("boards/proofs.prvb".into(), library.into()));
        let resolved = resolve(packages);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let elab = proverb_elab::elaborate(&resolved, &checked, 1);
        let diagnostics = elab.render(&resolved);
        (elab, diagnostics)
    };
    let (core, diagnostics) = run(library);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let (_, diagnostics) = run(&library.replace("limit(n) }", "unused(n) }"));
    assert!(
        diagnostics.contains("P0312") && diagnostics.contains("cannot prove `(n === 0)`"),
        "{diagnostics}"
    );
}

#[test]
fn standard_aggregate_selection_follows_field_types_and_constructor_owners() {
    let app = "use std::boards::Packet as Envelope;
        use std::cmp::Ordering;
        fn value(p: Envelope) -> u32 { let reading = p.reading; reading.value }
        fn direction() -> u32 {
            match Ordering::Greater { Ordering::Less => 0, Ordering::Equal => 1, Ordering::Greater => 42 }
        }";
    let mut packages = proverb_resolve::with_std(PackageSource::from_example(app));
    let std = packages.iter_mut().find(|p| p.standard).unwrap();
    std.files.push((
        "boards/types.prvb".into(),
        "pub struct Sample<T> { pub value: T }
         pub struct Packet { pub reading: Sample<u32> }
         pub struct Unused { pub extra: Sample<u32> }"
            .into(),
    ));
    let resolved = resolve(packages);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elab = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(elab.diags.is_empty(), "{}", elab.render(&resolved));
    proverb_core::check_program(&elab.program).unwrap();
    assert!(
        !elab
            .program
            .structs
            .iter()
            .any(|s| s.name.ends_with("::Unused"))
    );
    let mut wrong = elab.program;
    let packet = wrong
        .structs
        .iter_mut()
        .find(|s| s.name == "std::boards::Packet")
        .unwrap();
    let proverb_core::Ty::Apply(_, arguments, _) = &mut packet.fields[0].1 else {
        panic!("a Packet contains Sample<u32>");
    };
    arguments[0] = proverb_core::Ty::Bool;
    assert!(proverb_core::check_program(&wrong).is_err());
}

#[test]
fn reachable_standard_inherent_methods_check_their_own_callees() {
    let app = "use std::boards::Sample;
        fn main() -> u32 { Sample { value: 42 }.reading() }";
    let library = "pub struct Sample { pub value: u32 }
        impl Sample {
            pub fn reading(self) -> u32 { self.raw() }
            fn raw(self) -> u32 { self.value }
            pub fn unused(self) -> (r: u32) gives(@(r === 0)) { 42 }
        }";
    let run = |library: &str| {
        let mut packages = proverb_resolve::with_std(PackageSource::from_example(app));
        packages
            .iter_mut()
            .find(|p| p.standard)
            .unwrap()
            .files
            .push(("boards/samples.prvb".into(), library.into()));
        let resolved = resolve(packages);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let elab = proverb_elab::elaborate(&resolved, &checked, 1);
        let diagnostics = elab.render(&resolved);
        (elab, diagnostics)
    };
    let (elab, diagnostics) = run(library);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&elab.program).unwrap();
    assert!(
        !elab
            .program
            .fns
            .iter()
            .any(|f| f.name.ends_with("::unused"))
    );
    let (wrong, diagnostics) = run(&library.replace("self.raw()", "self.unused()"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let error = proverb_core::check_program(&wrong.program).unwrap_err();
    assert_eq!(
        error,
        "std::boards::Sample::unused: at return, cannot prove (eq 42 0)"
    );
}

fn elaborate_with_std_board(app: &str, library: &str) -> proverb_core::Program {
    let mut packages = proverb_resolve::with_std(PackageSource::from_example(app));
    packages
        .iter_mut()
        .find(|p| p.standard)
        .unwrap()
        .files
        .push(("boards/samples.prvb".into(), library.into()));
    let resolved = resolve(packages);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elab = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(elab.diags.is_empty(), "{}", elab.render(&resolved));
    elab.program
}

#[test]
fn std_trait_member_contracts_apply_to_package_implementations() {
    let library = "pub trait Reading {
        fn read(n: u32) -> (r: u32) gives(@(r === n));
    }";
    let app = "use std::boards::Reading as Measure;
        struct Device {}
        impl Measure for Device {
            fn read(n: u32) -> (r: u32) gives(@(r === n)) { n }
        }
        fn relay<T: Measure>(value: u32) -> u32 { <T as Measure>::read(value) }
        fn main() -> u32 { relay<Device>(42) }";
    let run = |app: &str| elaborate_with_std_board(app, library);
    let core = run(app);
    proverb_core::check_program(&core).unwrap();
    let trait_decl = core
        .generics
        .traits
        .iter()
        .find(|tr| tr.name == "std::boards::Reading")
        .unwrap();
    assert_eq!(trait_decl.members.len(), 1);
    let error = proverb_core::check_program(&run(&app.replace("{ n }", "{ 0 }"))).unwrap_err();
    assert!(error.contains("cannot prove"), "{error}");
}

#[test]
fn std_dictionary_selection_checks_transitive_witnesses_only_when_used() {
    let library = "pub struct Device {}
        pub struct Wrap<T> { pub value: T }
        pub struct Other {}
        pub trait Raw { fn raw(n: u32) -> (r: u32) gives(@(r === n)); }
        pub trait Read { fn read(n: u32) -> (r: u32) gives(@(r === n)); }
        impl Raw for Device {
            fn raw(n: u32) -> (r: u32) gives(@(r === n)) { n }
        }
        impl<T: Raw> Read for Wrap<T> {
            fn read(n: u32) -> (r: u32) gives(@(r === n)) { <T as Raw>::raw(n) }
        }
        impl Raw for Other {
            fn raw(n: u32) -> (r: u32) gives(@(r === n)) { 0 }
        }";
    let app = "use std::boards::{Device, Wrap, Read};
        fn relay<T: Read>(n: u32) -> u32 { <T as Read>::read(n) }
        fn main() -> u32 { relay<Wrap<Device>>(42) }";
    let run = |app: &str| elaborate_with_std_board(app, library);
    let core = run(app);
    proverb_core::check_program(&core).unwrap();
    assert_eq!(core.generics.impls.len(), 2);
    let bad = run(&app.replace("Device", "Other"));
    let error = proverb_core::check_program(&bad).unwrap_err();
    assert!(error.contains("cannot prove"), "{error}");
}

#[test]
fn checked_supertrait_bounds_are_available_to_generic_callers() {
    let library = "pub trait Raw { fn raw(n: u32) -> u32; }
        pub trait Read: Raw {}";
    let implementations = "pub struct Device {}
        impl Raw for Device { fn raw(n: u32) -> u32 { n } }
        impl Read for Device {}";
    let caller = "fn relay<T: Read>(n: u32) -> u32 { <T as Raw>::raw(n) }
        fn main() -> u32 { relay<Device>(42) }";
    let app = format!("use std::boards::{{Raw, Read}}; {implementations} {caller}");
    let program = elaborate_with_std_board(&app, library);
    proverb_core::check_program(&program).unwrap();
    // Both the selected implementation and its supertrait witness live in std.
    let std_impls = format!("{library} {implementations}");
    let consumer = format!("use std::boards::{{Raw, Read, Device}}; {caller}");
    let program_from_std = elaborate_with_std_board(&consumer, &std_impls);
    assert_eq!(program_from_std.generics.impls.len(), 2);
    proverb_core::check_program(&program_from_std).unwrap();
    let (_, unsupported) = elaborate("trait RequiresCopy: Copy {}");
    assert!(
        unsupported.contains("supertrait prerequisite"),
        "{unsupported}"
    );
    let mut wrong = program;
    wrong
        .generics
        .impls
        .retain(|d| d.application.name != "std::boards::Raw");
    assert!(proverb_core::check_program(&wrong).is_err());
}

#[test]
fn declared_propositions_construct_and_match_checked_proofs() {
    let source = include_str!("generic-proposition-proofs.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let through_helper = "prop Through(n:Nat) { At => { condition(n) } } logic fn condition(n:Nat)->Prop { n===0 } logic fn build()->@Through(0) { rewrite condition(0) => (0===0) using prove!(condition(0) === unfold!(condition(0))); Through::At @ _ }";
    let (core, diagnostics) = elaborate(through_helper);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let imported = "// file: lib/proofs/base.prvb
pub prop P(n: Nat) { At => { n===0 } }
// file: lib/client.prvb
use lib::proofs::P as Alias; logic fn build()->@Alias(0) { Alias::At @ _ }";
    let (core, diagnostics) = elaborate(imported);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn declared_propositions_check_arm_evidence_identity_and_elimination() {
    let source = include_str!("generic-proposition-proofs.prvb");
    for (bad, code) in [
        (source.replace("Choice::At(1, 1) @ _", "Choice::At(1, 2) @ _"), "P0312"),
        (source.replace("Choice::At(1, 1) @ _", "Choice::At(1) @ _"), "P0201"),
        (source.replace("        Choice::Zero @ exact => Choice::Zero @ exact,\n", ""), "P0214"),
        (source.replace("Choice::At(i, j) @ exact =>", "Choice::At(i) @ exact =>")
            .replace("=> Choice::At(i, j) @ exact,", "=> Choice::At(i, i) @ exact,"), "P0201"),
        ("prop A { C => { 0===0 } } prop B { C => { 0===0 } } logic fn f(h:@A)->@B { h }".into(), "P0200"),
        ("prop A { C => { 0===0 } } prop B { C => { 0===0 } } logic fn real_b()->@B { B::C @ _ } logic fn f()->@B { A::C @ _ }".into(), "P0200"),
        ("prop A { C => { 0===0 } D => { 0===0 } } logic fn f(h:@A)->@(0===0) { let A::C @ c = h; c }".into(), "P0214"),
        ("prop A { At(i:Nat) => { i===i } } logic fn f(h:@A)->Nat { let A::At(i) @ _ = h; i }".into(), "P0200"),
        ("prop A { At(i:Nat) => { i===i } } logic fn f(h:@A)->Nat { match h { A::At(i) @ _ => i } }".into(), "P0200"),
        ("prop Recursive(n:Nat) { More => { Recursive(n) ==> (n === n) } }".into(), "P0200"),
    ] {
        let (elaborated, diagnostics) = elaborate(&bad);
        assert!(diagnostics.contains(code), "{bad}\n{diagnostics}");
        assert!(elaborated.program.logical_definitions.is_empty());
    }
}

#[test]
fn generic_replacement_uses_discard_evidence_and_keeps_old_proofs() {
    let source = include_str!("generic-overwrite.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let (_, diagnostics) =
        elaborate(&source.replace("prove(a === a) by old", "prove(x === a) by old"));
    assert!(diagnostics.contains("P0200"), "{diagnostics}");
    let (_, diagnostics) = elaborate(&source.replace("prove(a === a) by old", "prove(x === a)"));
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
    let (bad, diagnostics) = elaborate("fn bad<T:?Discard>(a:T,b:T)->T { let mut x=a; x=b; x }");
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let error = proverb_core::check_program(&bad.program).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("end x: it still holds a value that cannot be discarded"),
        "{error}"
    );
}

#[test]
fn logical_helper_cycles_follow_imported_declarations_across_files() {
    let source = "// file: example/main.prvb
use example::helpers::relay as forward;
pub trait Bad { logic fn law(n:Nat)->@(n === n) { (forward<Self>(n)) } }
// file: example/helpers/relay.prvb
use example::Bad as Bound;
pub logic fn relay<T:?Discard+Bound>(n:Nat)->@(n === n) { <T as Bound>::law(n) }
";
    let (core, diagnostics) = elaborate(source);
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
    assert!(
        diagnostics.contains("helpers carrying the same source type: relay"),
        "{diagnostics}"
    );
    assert!(diagnostics.contains("example/main.prvb"), "{diagnostics}");
}

#[test]
fn logical_defaults_reject_cycles_through_helpers_at_declaration() {
    let source = "trait Bad { logic fn law(n:Nat)->@(n === n) { helper<Self>(n) } } logic fn helper<T:?Discard + Bad>(n:Nat)->@(n === n) { <T as Bad>::law(n) }";
    for suffix in [
        "",
        "struct S {} impl Bad for S { logic fn law(n:Nat)->@(n === n) { _ } }",
    ] {
        let (core, diagnostics) = elaborate(&format!("{source} {suffix}"));
        assert_eq!(core.diags.len(), 1, "{diagnostics}");
        assert!(diagnostics.contains("P0312"), "{diagnostics}");
        assert!(
            diagnostics.contains("logical defaults call themselves through helpers"),
            "{diagnostics}"
        );
        assert!(
            diagnostics.contains("helpers carrying the same source type: helper"),
            "{diagnostics}"
        );
        assert!(core.program.logical_definitions.is_empty());
    }
    for invocation in ["{ let f=T::law; f(n) }", "{ let unused=T::law; _ }"] {
        let (_, diagnostics) = elaborate(&source.replace("<T as Bad>::law(n)", invocation));
        assert!(diagnostics.contains("P0300"), "{diagnostics}");
        assert!(!diagnostics.contains("P0312"), "{diagnostics}");
    }
}

#[test]
fn logical_helper_cycles_preserve_actual_type_arguments() {
    // Same finite substitutions as the independent native reference. Concrete
    // S and abstract Self have equal models here; source identity must survive.
    for first in 0..4 {
        for second in 0..4 {
            let actual = |i| if first & (1 << i) != 0 { "Self" } else { "S" };
            let param = |i| if i == 0 { "A" } else { "B" };
            let source=format!("trait Good {{ logic fn law(n:Nat)->@(n === n) {{ relay<{},{}>(n) }} }}
                struct S {{}} impl Good for S {{ logic fn law(n:Nat)->@(n === n) {{ _ }} }}
                logic fn relay<A:?Discard+Good,B:?Discard+Good>(n:Nat)->@(n === n) {{ forward<{},{}>(n) }}
                logic fn forward<A:?Discard+Good,B:?Discard+Good>(n:Nat)->@(n === n) {{ B::law(n) }}",
                actual(0),actual(1),param(second%2),param(second/2));
            let (core, diagnostics) = elaborate(&source);
            if first & (1 << (second / 2)) != 0 {
                assert_eq!(core.diags.len(), 1, "{first}/{second}: {diagnostics}");
                assert!(
                    diagnostics.contains("P0312"),
                    "{first}/{second}: {diagnostics}"
                );
                assert!(diagnostics.contains("relay, forward"), "{diagnostics}");
            } else {
                assert!(diagnostics.is_empty(), "{first}/{second}: {diagnostics}");
                proverb_core::check_program(&core.program).unwrap();
            }
        }
    }
}

#[test]
fn logical_helper_required_member_and_constructed_receiver_break_the_cycle() {
    let (core, diagnostics) = elaborate(
        "trait Good { logic fn base(n:Nat)->@(n === n); logic fn law(n:Nat)->@(n === n) { helper<Self>(n) } } logic fn helper<T:?Discard+Good>(n:Nat)->@(n === n) { T::base(n) }",
    );
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    // This nominal wrapper is not Self. Its model elaboration is a separate,
    // explicitly retained P3 gap; do not invent a declaration recursion error.
    let (_, diagnostics) = elaborate(
        "struct Wrap<T:?Discard> { value:T } trait Good { logic fn law(n:Nat)->@(n === n) { helper<Wrap<Self>>(n) } } impl<T:?Discard> Good for Wrap<T> { logic fn law(n:Nat)->@(n === n) { _ } } logic fn helper<T:?Discard+Good>(n:Nat)->@(n === n) { T::law(n) }",
    );
    assert!(diagnostics.contains("P0300"), "{diagnostics}");
    assert!(!diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn unused_and_overridden_mutual_logical_defaults_are_rejected() {
    let source = "trait Bad { logic fn first(n:Nat)->@(n === n) { Self::second(n) } logic fn second(n:Nat)->@(n === n) { <Self as Bad>::first(n) } }";
    let (_, aliased) =
        elaborate(&source.replace("Self::second(n)", "{ let call=Self::second; call(n) }"));
    assert!(aliased.contains("P0300"), "{aliased}");
    let (_, unused) = elaborate(
        "trait Values { logic fn first(n:Nat)->Nat { let unused=Self::second; n } logic fn second(n:Nat)->Nat { let unused=Self::first; n } }",
    );
    assert!(unused.contains("P0300"), "{unused}");
    assert!(
        !unused.contains("P0312"),
        "unused references are not proved recursive: {unused}"
    );
    for suffix in [
        "",
        "struct S {} impl Bad for S { logic fn first(n:Nat)->@(n === n) { _ } logic fn second(n:Nat)->@(n === n) { _ } }",
    ] {
        let (core, diagnostics) = elaborate(&format!("{source} {suffix}"));
        assert_eq!(core.diags.len(), 1, "{diagnostics}");
        assert_eq!(
            core.diags[0].1.code,
            proverb_elab::codes::PROOF_NOT_FOUND,
            "{diagnostics}"
        );
        assert!(
            diagnostics.contains("logical defaults depend on one another"),
            "{diagnostics}"
        );
        assert!(
            diagnostics.contains("defaults in the cycle: first, second"),
            "{diagnostics}"
        );
        assert!(core.program.logical_definitions.is_empty());
    }
}

#[test]
fn mutual_logical_default_components_report_once_and_invalidate_users() {
    let source = "trait Bad {
        logic fn first()->Nat { Self::second() }
        logic fn second()->Nat { Self::third() }
        logic fn third()->Nat { Self::first() }
        logic fn tail()->Nat { Self::first() }
        logic fn another()->Nat { Self::last() }
        logic fn last()->Nat { Self::another() }
    } struct S {} impl Bad for S {}";
    let (core, diagnostics) = elaborate(source);
    assert_eq!(core.diags.len(), 2, "{diagnostics}");
    assert!(
        diagnostics.contains("defaults in the cycle: first, second, third"),
        "{diagnostics}"
    );
    assert!(
        diagnostics.contains("defaults in the cycle: another, last"),
        "{diagnostics}"
    );
    assert!(core.program.logical_definitions.is_empty());
}

#[test]
fn a_required_member_breaks_the_default_declaration_cycle() {
    let (core, diagnostics) = elaborate(
        "trait Good { logic fn first(n:Nat)->@(n === n) { Self::second(n) } logic fn second(n:Nat)->@(n === n); } struct S {} impl Good for S { logic fn second(n:Nat)->@(n === n) { _ } }",
    );
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let (aliased_core, diagnostics) = elaborate(
        "trait Good { logic fn first(n:Nat)->@(n === n) { let call=Self::second; call(n) } logic fn second(n:Nat)->@(n === n); } struct S {} impl Good for S { logic fn second(n:Nat)->@(n === n) { _ } }",
    );
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&aliased_core.program).unwrap();
}

#[test]
fn unused_and_overridden_logical_defaults_require_source_descent() {
    for (body, suffix) in [
        ("Self::law(n)", ""),
        ("<Self as Bad>::law(n)", ""),
        ("(Self::law)((n))", ""),
        ("if true { Self::law(n) } else { _ }", ""),
        (
            "Self::law(n)",
            "struct S {} impl Bad for S { logic fn law(n:Nat)->@(n === n) { _ } }",
        ),
    ] {
        let source =
            format!("trait Bad {{ logic fn law(n:Nat)->@(n === n) {{ {body} }} }} {suffix}");
        let (core, diagnostics) = elaborate(&source);
        assert_eq!(core.diags.len(), 1, "{diagnostics}");
        assert_eq!(
            core.diags[0].1.code,
            proverb_elab::codes::PROOF_NOT_FOUND,
            "{diagnostics}"
        );
        assert!(
            diagnostics.contains("calls itself without smaller arguments"),
            "{diagnostics}"
        );
        assert!(core.program.logical_definitions.is_empty());
    }
    let (_, diagnostics) = elaborate("trait Bad { logic fn law()->@(0 === 1) { Self::law() } }");
    assert!(
        diagnostics.contains("calls itself without smaller arguments"),
        "{diagnostics}"
    );
}

#[test]
fn a_changed_default_argument_is_not_assumed_decreasing() {
    let (_, diagnostics) = elaborate(
        "trait Bad { #[decreases(n)] logic fn law(n:Nat)->@(n === n) { if false { Self::law(n) } else { _ } } }",
    );
    assert!(diagnostics.contains("P0300"), "{diagnostics}");

    for body in ["Self::law(n + 1)", "{ let again=Self::law; again(n) }"] {
        let (_, diagnostics) = elaborate(&format!(
            "trait Bad {{ logic fn law(n:Nat)->@(n === n) {{ {body} }} }}"
        ));
        assert!(diagnostics.contains("P0300"), "{diagnostics}");
    }
}

#[test]
fn logical_defaults_can_call_other_declared_members() {
    for body in ["Self::axiom(n)", "<Self as Good>::axiom(n)"] {
        let (core, diagnostics) = elaborate(&format!(
            "trait Good {{ logic fn axiom(n:Nat)->@(n === n); logic fn law(n:Nat)->@(n === n) {{ {body} }} }}"
        ));
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }
}

#[test]
fn quantified_signatures_keep_exact_bodies_and_lexical_facts() {
    let source = include_str!("generic-logical-forall.prvb")
        .replace("forall |i:Nat| Self::p(i)", "forall |i:Nat| Self::p(i + 0)");
    let (_, diagnostics) = elaborate(&source);
    assert!(
        diagnostics.contains("signature does not match"),
        "{diagnostics}"
    );
    for source in [
        "logic fn bad()->@(forall |x:Nat,y:Nat| x === y) { |x,y| _ }",
        "logic fn p(n:Nat)->Prop { n === n } logic fn bad(n:Nat)->@(p(n)) { let q=forall |x:Nat| { rewrite p(n) => (n === n) using prove!(p(n) === unfold!(p(n))); prove(p(n)); x === x }; _ }",
    ] {
        let (_, diagnostics) = elaborate(source);
        assert!(diagnostics.contains("P0312"), "{diagnostics}");
    }
}

#[test]
fn a_quantified_trait_result_requires_explicit_instantiation() {
    let source = "trait Facts { logic fn p(n:Nat)->Prop; logic fn all()->@(forall |n:Nat| Self::p(n)); } logic fn bad<T:Facts>(n:Nat)->@(T::p(n)) { _ }";
    let (_, diagnostics) = elaborate(source);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn quantified_proofs_use_explicit_applications_and_expected_closures() {
    let (core, diagnostics) = elaborate(include_str!("generic-logical-forall.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn quantified_proofs_are_not_instantiated_by_search() {
    for (source, code) in [
        (
            "logic fn p(n:Nat)->Prop { n === n } logic fn bad(n:Nat,h:@(forall |x:Nat| p(x)))->@(p(n)) { _ }",
            "P0312",
        ),
        (
            "logic fn bad()->@(forall |x:Nat| x === 0) { |x| _ }",
            "P0312",
        ),
        ("logic fn bad()->Prop { forall |x:Nat| x }", "P0200"),
        (
            "logic fn bad()->@(forall |x:Nat| x === x) { |x:bool| _ }",
            "P0200",
        ),
        ("logic fn bad(p:Prop)->Prop { forall |h:@p| p }", "P0300"),
    ] {
        let (_, diagnostics) = elaborate(source);
        assert!(
            diagnostics.contains(code),
            "expected {code} for {source}: {diagnostics}"
        );
    }
}

#[test]
fn named_enum_arm_proofs_check_in_logical_and_runtime_bodies() {
    let source = include_str!("named-enum-arm.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    for (original, replacement) in [
        ("prove(x === E::Some(n)) by h", "prove(x === E::None) by h"),
        (
            "rewrite x => E::Some(n) using h",
            "rewrite x => E::None using h",
        ),
    ] {
        let (_, diagnostics) = elaborate(&source.replace(original, replacement));
        assert!(
            diagnostics.contains("P0200") || diagnostics.contains("P0312"),
            "{diagnostics}"
        );
    }
    for (original, replacement, code) in [
        ("h: E::Some(n)", "n: E::Some(n)", "P0101"),
        ("h: E::None => { prove", "E::None => { prove", "P0100"),
    ] {
        let invalid = source.replace(original, replacement);
        let resolved = resolve(PackageSource::from_example(&invalid));
        assert!(resolved.render().contains(code), "{}", resolved.render());
    }
}

#[test]
fn logical_enum_matches_retain_used_constructor_evidence() {
    let source = include_str!("logical-enum-evidence.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let (_, diagnostics) =
        elaborate(&source.replace("prove(x === E::Some(n))", "prove(x === E::None)"));
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn logical_enum_model_annotations_keep_source_type_requirements() {
    for body in [
        "logic fn bad(x:ModelOf<Maybe<R>>)->ModelOf<Maybe<R>> { x }",
        "logic fn bad<T:?Discard>(x:ModelOf<Maybe<T>>)->ModelOf<Maybe<T>> { x }",
    ] {
        let (_, diagnostics) = elaborate(&format!(
            "use std::logical::ModelOf; #[derive(Copy)] enum Maybe<T:Copy> {{ Nothing, Value(T) }} struct R {{ n:u32 }} {body}"
        ));
        assert!(diagnostics.contains("P0225"), "{diagnostics}");
        assert!(
            diagnostics.contains("does not satisfy `Copy`"),
            "{diagnostics}"
        );
    }
}

#[test]
fn logical_enum_matches_reject_missing_wrong_or_leaked_evidence() {
    let prefix = "use std::logical::ModelOf; #[derive(Copy)] enum E { None, Some(u32), Other(u32) } #[derive(Copy)] enum F { None } ";
    for (body, code) in [
        (
            "logic fn f(x:ModelOf<E>)->Nat { match x { E::None=>0, E::Some(n)=>n } }",
            "P0214",
        ),
        (
            "logic fn f(x:ModelOf<E>)->Nat { match x { E::None=>true, _=>0 } }",
            "P0200",
        ),
        (
            "logic fn f(x:ModelOf<E>)->Nat { match x { E::Some(a,b)=>a, _=>0 } }",
            "P0201",
        ),
        (
            "logic fn f(x:ModelOf<E>)->Nat { match x { F::None=>0, _=>0 } }",
            "P0200",
        ),
        (
            // the type checker finds the repeated arm unreachable first
            "logic fn f(x:ModelOf<E>)->Nat { match x { E::Some(n)=>n, E::Some(m)=>m, _=>0 } }",
            "P0241",
        ),
        (
            "logic fn f(x:ModelOf<E>)->@(x === E::None) { match x { E::None=>_, E::Some(n)=>_, E::Other(n)=>_ } }",
            "P0312",
        ),
        (
            "logic fn f(x:ModelOf<E>)->@(x === E::None) { let y=match x { E::None=>{ prove(x === E::None); 0 }, _=>0 }; _ }",
            "P0312",
        ),
        ("logic fn f()->@(E::Some(1) === E::Other(1)) { _ }", "P0312"),
        ("logic fn f()->@(E::Some(1) === E::Some(2)) { _ }", "P0312"),
        ("logic fn f()->ModelOf<E> { E::Some(true) }", "P0200"),
        ("logic fn f()->ModelOf<E> { E::Some }", "P0209"),
    ] {
        let (_, diagnostics) = elaborate(&format!("{prefix}{body}"));
        assert!(
            diagnostics.contains(code),
            "expected {code} for {body}: {diagnostics}"
        );
    }
    let original = include_str!("generic-logical-match.prvb");
    let (_, diagnostics) = elaborate(&original.replace(
        "rewrite x => Choice::One(n) using prove(x === Choice::One(n)); n",
        "rewrite x => Choice::One(n) using prove(x === Choice::One(n)); 7",
    ));
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn runtime_generic_logical_models_still_require_class_evidence() {
    for (source, code) in [
        ("logic fn f<T:Copy>(x:T)->T { x }", "P0300"),
        (
            "use std::logical::ModelOf; struct R { n:u32 } logic fn f<T:Copy>(x:ModelOf<T>)->ModelOf<T> { x } logic fn g(x:ModelOf<R>)->ModelOf<R> { f<R>(x) }",
            "P0225",
        ),
    ] {
        let (_, diagnostics) = elaborate(source);
        assert!(diagnostics.contains(code), "expected {code}: {diagnostics}");
    }
}

#[test]
fn logical_enum_matches_check_values_payloads_and_proofs() {
    let (core, diagnostics) = elaborate(include_str!("generic-logical-match.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn logical_conditionals_check_generic_values_and_branch_proofs() {
    let (core, diagnostics) = elaborate(include_str!("generic-logical-if.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn logical_conditionals_cannot_exchange_or_export_branch_facts() {
    for (source, code) in [
        (
            "logic fn wrong(b:bool)->@(b === true) { if b { _ } else { _ } }",
            "P0312",
        ),
        (
            "logic fn leak(b:bool)->@(b === true) { let h=if b { prove(b === true || b === false) } else { prove(b === true || b === false) }; _ }",
            "P0312",
        ),
        (
            "logic fn wrong(b:bool)->Nat { if b { 1 } else { true } }",
            "P0200",
        ),
        (
            "logic fn pending(n:Nat)->Nat { if n === 0 { 0 } else { n } }",
            "P0300",
        ),
        ("logic fn pending(b:bool)->Nat { if b { 1 } }", "P0200"),
        (
            "logic fn same(n:Nat)->Prop { n === n } logic fn leak(b:bool,n:Nat)->@(same(n)) { let v=if b { rewrite same(n) => (n === n) using prove!(same(n) === unfold!(same(n))); prove(same(n)); n } else { n }; _ }",
            "P0312",
        ),
    ] {
        let (_, diagnostics) = elaborate(source);
        assert!(
            diagnostics.contains(code),
            "expected {code} for {source}: {diagnostics}"
        );
    }
}

#[test]
fn bare_model_contracts_reject_wrong_results_without_proof_syntax() {
    let original = include_str!("generic-bare-model-contracts.prvb");
    for source in [
        original.replace("Pair { a:x.a, b:x.b }", "Pair { a:7, b:x.b }"),
        original.replace("{ self.a }", "{ 7 }"),
        original.replace(
            "Split::Left(n) => Split::Left(n)",
            "Split::Left(n) => Split::Right(n)",
        ),
        "fn bad<T:Copy>(x:T,y:T)->(r:T) gives(@(x === r)) { y }".into(),
    ] {
        let (_, diagnostics) = elaborate(&source);
        assert!(diagnostics.contains("P0312"), "{diagnostics}");
    }
}

#[test]
fn bare_generic_and_aggregate_contracts_use_actual_model_types() {
    let (core, diagnostics) = elaborate(include_str!("generic-bare-model-contracts.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let mut represented = 0;
    for f in core.program.fns.iter().chain(
        core.program
            .generics
            .functions
            .iter()
            .map(|g| &g.definition),
    ) {
        if ["identity", "pair", "restore", "linear", "identical"]
            .iter()
            .any(|name| f.name.ends_with(name))
        {
            represented += 1;
            assert!(
                f.typed_postcondition.is_some(),
                "{} lost its typed contract",
                f.name
            );
        }
    }
    assert_eq!(represented, 5);
}

#[test]
fn enum_shared_join_rejects_changed_reconstruction_and_private_rewrites() {
    let original = include_str!("generic-enum-joins.prvb");
    for invalid in [
        original.replace("let y=Choice::One(n);", "let y=Choice::Other(n);"),
        original.replace("let y=Choice::One(n);", "let y=Choice::One(7);"),
        // The return is after the arm blocks: their rewrite directives ended.
        original.replace(
            "fn rebuild(x:Choice)->(r:Choice) gives(@(x === r))",
            "fn rebuild(x:Choice)->(r:Choice) gives(@(same<ModelOf<Choice>>(x,r)))",
        ),
    ] {
        let (_, diagnostics) = elaborate(&invalid);
        assert!(!diagnostics.is_empty(), "invalid enum join accepted");
    }
}

#[test]
fn enum_shared_values_continue_inside_and_after_loops() {
    let (core, diagnostics) = elaborate(include_str!("generic-enum-joins.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn enum_matches_carry_payload_evidence_through_loops() {
    let (core, diagnostics) = elaborate(include_str!("generic-enum-loops.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn enum_loop_guards_reject_changed_values_and_lexical_fact_escape() {
    let source = r#"
        #[derive(Copy)] enum Choice { One(u32), Other(u32) }
        fn bad(x:Choice)->u32 {
            let mut current=x;
            loop {
                match current {
                    Choice::One(n) => {
                        let expected=Choice::One(n);
                        current=Choice::Other(n);
                        let h=prove(current === expected);
                        return 0;
                    },
                    Choice::Other(n) => return 0,
                };
            }
        }
    "#;
    let (core, diagnostics) = elaborate(source);
    assert!(
        !diagnostics.is_empty() || proverb_core::check_program(&core.program).is_err(),
        "a loop arm guard was retargeted to the overwritten enum"
    );
    let (core, diagnostics) =
        elaborate(&source.replace("current=Choice::Other(n);", "current=Choice::One(n);"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let source = r#"
        #[derive(Copy)] enum Choice { One(u32), Other(u32) }
        logic fn P()->Prop { 0 === 0 }
        fn learn()->u32 gives(@(P())) {
            rewrite P() => 0 === 0 using prove!(P() === unfold!(P()));
            0
        }
        fn bad(x:Choice)->u32 {
            loop {
                match x {
                    Choice::One(n) => { learn(); break; },
                    Choice::Other(n) => { learn(); break; },
                };
            }
            prove(P());
            0
        }
    "#;
    let (_, diagnostics) = elaborate(source);
    assert!(
        !diagnostics.is_empty(),
        "anonymous facts escaped both enum arms and the loop"
    );
    let (core, diagnostics) = elaborate(&source.replace("prove(P());", ""));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn enum_pattern_payloads_and_constructor_equations_support_generic_proofs() {
    let (core, diagnostics) = elaborate(include_str!("generic-enum-matches.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn enum_pattern_equations_reject_changed_tags_and_payloads() {
    let source = include_str!("generic-enum-matches.prvb");
    for changed in [
        source.replace("let y=Choice::One(n);", "let y=Choice::Other(n);"),
        source.replace("let y=Choice::One(n);", "let y=Choice::One(7);"),
        source.replace(
            "Choice::One(n) => Choice::One(n),",
            "Choice::One(n) => Choice::Other(n),",
        ),
        source.replace(
            "Split::Left(n) => Split::Left(n),",
            "Split::Left(n) => Split::Right(n),",
        ),
    ] {
        assert_ne!(changed, source);
        let (core, diagnostics) = elaborate(&changed);
        assert!(
            !diagnostics.is_empty() || proverb_core::check_program(&core.program).is_err(),
            "a changed enum tag or payload retained its certificate"
        );
    }
}

#[test]
fn enum_selected_constructor_cannot_be_replaced_by_a_different_tag() {
    let source = r#"
        #[derive(Copy)] enum Choice { Empty, One(u32), Other(u32) }
        fn bad(x:Choice)->(r:Choice) gives(@(x === r)) {
            let captured=prove(x === x);
            match x {
                Choice::Empty => Choice::Empty,
                Choice::One(n) => Choice::Other(n),
                Choice::Other(n) => Choice::Other(n),
            }
        }
    "#;
    let (core, diagnostics) = elaborate(source);
    assert!(
        !diagnostics.is_empty() || proverb_core::check_program(&core.program).is_err(),
        "a wrong selected-variant equation accepted a changed runtime tag"
    );
    let (core, diagnostics) = elaborate(&source.replace(
        "Choice::One(n) => Choice::Other(n)",
        "Choice::One(n) => Choice::One(n)",
    ));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn enum_arms_cannot_export_unnamed_call_facts() {
    let source = r#"
        #[derive(Copy)] enum Choice { Left(u32), Right(u32) }
        logic fn P()->Prop { 0 === 0 }
        fn learn()->u32 gives(@(P())) {
            rewrite P() => 0 === 0 using prove!(P() === unfold!(P()));
            0
        }
        fn bad(x:Choice)->u32 {
            match x {
                Choice::Left(n) => { learn(); },
                Choice::Right(n) => { learn(); },
            };
            prove(P());
            0
        }
    "#;
    let (_, diagnostics) = elaborate(source);
    assert!(!diagnostics.is_empty(), "anonymous facts escaped enum arms");
    let (core, diagnostics) = elaborate(&source.replace("prove(P());", ""));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn enum_models_support_generic_contracts_construction_and_carried_proofs() {
    let (core, diagnostics) = elaborate(include_str!("generic-enum-models.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let source = include_str!("generic-enum-models.prvb");
    for changed in [
        source.replace("let y=keep<Choice>(c);", "let y=Choice::Other(42);"),
        source.replace("let y=keep<Choice>(c);", "let y=Choice::One(7);"),
    ] {
        let (core, diagnostics) = elaborate(&changed);
        assert!(
            !diagnostics.is_empty() || proverb_core::check_program(&core.program).is_err(),
            "changed enum value retained the old certificate"
        );
    }
}

#[test]
fn explicit_struct_models_support_observers_aliases_and_nested_fields() {
    let (core, diagnostics) = elaborate(include_str!("logical-struct-models.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn explicit_model_observers_cannot_change_fields_or_nominal_receivers() {
    let prelude = "use std::logical::ModelOf; struct Pair { n:u32, other:u32 } struct Other { n:u32, other:u32 }";
    for invalid in [
        "logic fn bad(p:ModelOf<Pair>)->@(p.n === p.other) { _ }",
        "logic fn bad(p:ModelOf<Pair>)->ModelOf<Other> { p }",
        "logic fn bad(p:ModelOf<Pair>)->Nat { let q:ModelOf<Other>=p; q.n }",
    ] {
        let (core, diagnostics) = elaborate(&format!("{prelude} {invalid}"));
        assert!(
            !diagnostics.is_empty() || proverb_core::check_program(&core.program).is_err(),
            "invalid model observer accepted: {invalid}"
        );
    }
    let invalid = include_str!("logical-struct-models.prvb").replace(
        "=> p.n using prove!(number(p) === unfold!(number(p)))",
        "=> p.other using prove!(number(p) === unfold!(number(p)))",
    );
    let (_, diagnostics) = elaborate(&invalid);
    assert!(
        !diagnostics.is_empty(),
        "a field equation cannot rewrite a different field"
    );
}

#[test]
fn explicit_model_observations_retain_visibility_through_aliases_and_nested_fields() {
    for observe in [
        "logic fn observe(p:ModelOf<Pair>)->Nat { p.n }",
        "logic fn observe(p:ModelOf<Pair>)->Nat { let q=p; q.n }",
        "logic fn identity(p:ModelOf<Pair>)->ModelOf<Pair> { p } logic fn observe(p:ModelOf<Pair>)->Nat { identity(p).n }",
        "logic fn observe(p:ModelOf<Outer>)->Nat { p.inner.n }",
    ] {
        let source = format!(
            "// file: library/definitions.prvb\npub struct Pair {{ n:u32 }}\npub struct Outer {{ pub inner:Pair }}\n// file: library/client.prvb\nuse std::logical::ModelOf; {observe}"
        );
        let (_, diagnostics) = elaborate(&source);
        assert!(
            diagnostics.contains("the field `n` of `Pair` is visible only in its file"),
            "{observe}\n{diagnostics}"
        );
        let (core, diagnostics) = elaborate(&source.replace("{ n:u32 }", "{ pub n:u32 }"));
        assert!(
            diagnostics.is_empty(),
            "public observation rejected: {diagnostics}"
        );
        proverb_core::check_program(&core.program).unwrap();
    }
}

#[test]
fn aggregate_models_support_generic_struct_contracts() {
    let (core, diagnostics) = elaborate(include_str!("generic-struct-models.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn aggregate_model_certificates_reject_changed_fields_and_stale_current_values() {
    let source = include_str!("generic-struct-models.prvb");
    for invalid in [
        source.replace("let n=p.n;", "let n=7u32;"),
        source.replace(
            "current=keep<Pair>(p);\n        h=_;",
            "current=keep<Pair>(Pair { n:7, b:false });\n        h=_;",
        ),
        source.replace(
            "let value=p.value;",
            "let value=keep<T>(p.value); prove(false);",
        ),
    ] {
        let (core, diagnostics) = elaborate(&invalid);
        assert!(
            !diagnostics.is_empty() || proverb_core::check_program(&core.program).is_err(),
            "false aggregate certificate accepted"
        );
    }
}

#[test]
fn aggregate_model_field_access_respects_source_visibility() {
    let source = "// file: library/definitions.prvb\npub struct Pair { n:u32 }\n// file: library/client.prvb\nlogic fn same(a:Nat,b:Nat)->Prop { a === b }\nfn read(p:Pair)->(r:u32) gives(@(same(p.n,r))) { let h = prove!(same(0,0) === unfold!(same(0,0))); 0 }";
    let resolved = resolve(PackageSource::from_example(source));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    let diagnostics = if checked.errors() != 0 {
        checked.render(&resolved)
    } else {
        proverb_elab::elaborate(&resolved, &checked, 1).render(&resolved)
    };
    assert!(
        diagnostics.contains("the field `n` of `Pair` is visible only in its file"),
        "{diagnostics}"
    );
}

#[test]
fn signed_models_support_generic_proofs_and_keep_runtime_type_identity() {
    let (core, diagnostics) = elaborate(include_str!("generic-signed-models.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for source in [
        "fn bad(n:i32)->(r:i32) gives(@(r === n)) { let h: @(n === n) = _; -1 }",
        "fn bad(n:i128)->(r:i128) gives(@(r === n)) { let old=n; let mut n=n; let h: @(n === old) = _; n=-1; prove(n === old) by h; n }",
    ] {
        let (_, diagnostics) = elaborate(source);
        assert!(
            !diagnostics.is_empty(),
            "invalid signed proof accepted: {source}"
        );
    }
}

#[test]
fn mixed_proof_blocks_export_only_their_checked_value() {
    let prelude = format!(
        "{RUNTIME_POST} fn learn(n:u32)->u32 gives(@(model(n) === n)) {{ rewrite model(n) => n using prove!(model(n) === unfold!(model(n))); n }}"
    );
    for body in [
        "let h: @(0 === 0) = { let k: Nat = 0; prove(k === k) }; prove(0 === 0) by h; n",
        "{ let y = learn(n); prove(model(n) === n) }; n",
        "let h = { if b { return n; } let y = learn(n); prove(model(n) === n) }; prove(model(n) === n) by h; n",
        "let h = { let mut c = b; while c { c = false; } let y = learn(n); prove(model(n) === n) }; prove(model(n) === n) by h; n",
        "let h = { let y = learn(n); prove(model(n) === n) }; prove(model(n) === n) by h; n",
        "let h = { let y = learn(n); let z = learn(y); prove((model(y) === y) && (model(n) === n)) }; prove(model(n) === n); n",
        "let mut old = n; let h = { let y = learn(old); prove(model(old) === old) }; old = 9; prove(model(n) === n) by h; n",
        "let h: @(model(n) === n) = { let y = keep(n); rewrite model(n) => n using prove!(model(n) === unfold!(model(n))); _ }; prove(model(n) === n) by h; n",
        "let h = { let y = keep(n); { let z = learn(n); prove(model(n) === n) } }; prove(model(n) === n) by h; n",
        "let mut x = n; let h = { x = keep(n); prove(x === model(n)) }; prove(x === model(n)) by h; n",
        "let x = if b { n } else { n }; let h = { let y = learn(x); prove(model(x) === x) }; prove(model(x) === x) by h; n",
        "let mut h: @(model(n) === n) = { rewrite model(n) => n using prove!(model(n) === unfold!(model(n))); _ }; { h = { let y = keep(n); rewrite model(n) => n using prove!(model(n) === unfold!(model(n))); _ }; }; prove(model(n) === n) by h; n",
        "let h: @(model(n) === n) = { let y = if b { n } else { n }; rewrite model(n) => n using prove!(model(n) === unfold!(model(n))); _ }; prove(model(n) === n) by h; n",
    ] {
        let source = format!("{prelude} fn f(n:u32,b:bool)->u32 {{ {body} }}");
        let (core, diagnostics) = elaborate(&source);
        assert!(diagnostics.is_empty(), "{body}\n{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }
    for body in [
        "{ let y = learn(n); prove(model(n) === n) }; prove(model(n) === n); n",
        "let h = { let invalid: @(false) = _; let y = learn(n); prove(model(n) === n) }; n",
        "let h = { let y = learn(n); prove(model(n) === model(n)) }; prove(model(n) === n); n",
        "let mut x = n; let h = { x = keep(n); prove(x === model(n)) }; x = 9; prove(x === model(n)) by h; n",
        "{ let h = { let y = keep(n); rewrite model(n) => n using prove!(model(n) === unfold!(model(n))); prove(model(n) === n) }; }; prove(model(n) === n); n",
        "let h = { let y = keep(n); prove(false) }; n",
        "let h: @(model(n) === n) = { if b { let y = keep(n); rewrite model(n) => n using prove!(model(n) === unfold!(model(n))); prove(model(n) === n); } else {} _ }; n",
    ] {
        let (_, diagnostics) =
            elaborate(&format!("{prelude} fn f(n:u32,b:bool)->u32 {{ {body} }}"));
        assert!(!diagnostics.is_empty(), "unexpectedly accepted {body}");
    }
}

#[test]
fn arithmetic_facts_respect_source_blocks_and_return_boundaries() {
    let prelude = "fn keep(n:u32)->(r:u32) gives(@(r === n)) { n } ";
    for (body, accepted) in [
        ("let mut x = n; { x = keep(n); }; prove(x === n);", false),
        (
            "let x = keep(n); { prove(x === n); }; prove(x === n);",
            true,
        ),
        (
            "let mut x = n; { x = keep(n); prove(x === n); }; prove(x === n);",
            false,
        ),
        ("{ if c { return; } else {} }; prove(!c);", true),
        ("{ assert(c); }; prove(c);", false),
        ("assert(c); { prove(c); }; prove(c);", true),
        ("loop { assert(c); break; } prove(c);", false),
        (
            "assert(c); loop { if c { break; } else { continue; } } prove(c);",
            true,
        ),
    ] {
        let text = format!("{prelude} fn f(n:u32,c:bool) {{ {body} }}");
        let resolved = resolve(PackageSource::from_example(&text));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let core = proverb_elab::elaborate(&resolved, &checked, 1);
        assert!(core.diags.is_empty(), "{body}\n{}", core.render(&resolved));
        let error = proverb_elab::check_core(&resolved, &core);
        assert_eq!(error.is_none(), accepted, "{body}\n{error:?}");
        if let Some((_, diagnostic)) = error {
            assert_eq!(
                diagnostic.code,
                proverb_elab::codes::PROOF_NOT_FOUND,
                "{body}\n{diagnostic:?}"
            );
        }
    }
    for (body, accepted) in [
        ("{ keep(n) }", true),
        ("if c { keep(n) } else { keep(n) }", true),
        (
            "let answer=if c { keep(n) } else { keep(n) }; answer",
            false,
        ),
    ] {
        let text = format!("{prelude} fn f(n:u32,c:bool)->(r:u32) gives(@(r === n)) {{ {body} }}");
        let resolved = resolve(PackageSource::from_example(&text));
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let core = proverb_elab::elaborate(&resolved, &checked, 1);
        assert!(core.diags.is_empty(), "{body}\n{}", core.render(&resolved));
        let error = proverb_elab::check_core(&resolved, &core);
        assert_eq!(error.is_none(), accepted, "{body}\n{error:?}");
        if let Some((_, diagnostic)) = error {
            assert_eq!(
                diagnostic.code,
                proverb_elab::codes::PROOF_NOT_FOUND,
                "{diagnostic:?}"
            );
        }
    }
}

#[test]
fn arithmetic_scope_diagnostics_keep_trait_and_impl_member_identity() {
    for text in [
        "trait Good { fn f(c: bool) { assert(c); prove(c); } } trait Bad { fn f(c: bool) { { assert(c); }; prove(c); } }",
        "trait T { fn f(c: bool); } struct S {} impl T for S { fn f(c: bool) { { assert(c); }; prove(c); } }",
        "trait A { fn f(c: bool); } trait B { fn f(c: bool); } struct S {} impl A for S { fn f(c: bool) { assert(c); prove(c); } } impl B for S { fn f(c: bool) { { assert(c); }; prove(c); } }",
    ] {
        let resolved = resolve(PackageSource::from_example(text));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let core = proverb_elab::elaborate(&resolved, &checked, 1);
        assert!(core.diags.is_empty(), "{}", core.render(&resolved));
        let (file, diagnostic) = proverb_elab::check_core(&resolved, &core).unwrap();
        assert_eq!(
            diagnostic.code,
            proverb_elab::codes::PROOF_NOT_FOUND,
            "{diagnostic:?}"
        );
        let source = resolved.world.file(file);
        assert_eq!(
            diagnostic.primary.span.start as usize,
            source.text.rfind("(c)").unwrap()
        );
    }
}

#[test]
fn shared_proof_statements_use_one_context_through_overwrites_and_calls() {
    for body in [
        "let mut x = if b { 7 } else { 9 }; let old = x; let h: @(x === old) = _; x = keep(11); prove(old === old) by h; old",
        "let x = if b { 7 } else { 9 }; let result = keep(x); prove(result === model(x)); result",
        "let x = if b { 7 } else { 9 }; let h: @(x === x) = _; { prove(x === x) by h; }; prove(x === x) by h; x",
        "let x = if b { 7 } else { 9 }; { let h: @(x === x) = _; prove(x === x) by h; }; x",
        "let h: @(model(0) === 0) = { rewrite model(0) => 0 using prove!(model(0) === unfold!(model(0))); _ }; { let x: u32 = if b { 7 } else { 9 }; prove(x === x); }; prove(model(0) === 0) by h; 0",
    ] {
        let source = format!("{RUNTIME_POST} fn f(b:bool)->u32 {{ {body} }}");
        let (core, diagnostics) = elaborate(&source);
        assert!(diagnostics.is_empty(), "{body}\n{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }
}

#[test]
fn shared_proof_statements_reject_private_and_stale_facts() {
    for body in [
        "let x = if b { keep(7) } else { keep(7) }; prove(x === model(7)); x",
        "let x = if b { 7 } else { 9 }; let mut y = x; let h: @(y === x) = _; y = keep(11); prove(y === x) by h; y",
        "let x = if b { 7 } else { 9 }; { let result = keep(x); prove(result === model(x)); }; prove(model(x) === x); x",
        "let x = if b { 7 } else { 9 }; let unused: @(0 === 1) = _; x",
        "{ rewrite model(0) => 0 using prove!(model(0) === unfold!(model(0))); let x: u32 = if b { 7 } else { 9 }; prove(model(0) === 0); }; prove(model(0) === 0); 0",
    ] {
        let source = format!("{RUNTIME_POST} fn f(b:bool)->u32 {{ {body} }}");
        let (core, diagnostics) = elaborate(&source);
        assert!(
            !core.diags.is_empty(),
            "a shared statement must reject: {body}\n{diagnostics}"
        );
        assert!(
            core.diags
                .iter()
                .all(|(_, d)| d.code == proverb_elab::codes::PROOF_NOT_FOUND
                    || d.code == proverb_types::codes::MISMATCH),
            "rejected for the wrong reason: {diagnostics}"
        );
    }
}

#[test]
fn generic_shared_continuations_reach_checked_core() {
    let (core, diagnostics) = elaborate(include_str!("generic-proof-join.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn shared_proofs_can_eliminate_the_checked_join_condition() {
    let source = "fn maximum(a:u32,b:u32)->u32 { let result = if a < b { b } else { a }; let left: @(a <= result) = _; let right: @(b <= result) = _; prove(a <= result) by left; prove(b <= result) by right; result }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let (bad, diagnostics) =
        elaborate(&source.replace("if a < b { b } else { a }", "if a < b { a } else { b }"));
    assert!(
        bad.diags
            .iter()
            .any(|(_, d)| d.code == proverb_elab::codes::PROOF_NOT_FOUND),
        "{diagnostics}"
    );
}

const SCOPE_PRELUDE: &str = r#"
logic fn known(n: Nat) -> Prop { n === n }
fn learn(n: u32) -> () gives(@(known(n))) {
    rewrite known(n) => (n === n) using prove!(known(n) === unfold!(known(n)));
}
"#;

#[test]
fn generic_nested_scopes_and_terminal_proof_paths_check_end_to_end() {
    let (core, diagnostics) = elaborate(include_str!("generic-proof-control.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn nested_runtime_proofs_see_current_calls_and_explicitly_exported_values() {
    for body in [
        "learn(n); { prove(known(n)); }; prove(known(n));",
        "{ learn(n); prove(known(n)); };",
        "let h = { rewrite known(n) => (n === n) using prove!(known(n) === unfold!(known(n))); prove(known(n)) }; prove(known(n)) by h;",
        "let h: @(known(n)) = { rewrite known(n) => (n === n) using prove!(known(n) === unfold!(known(n))); prove(known(n)) }; prove(known(n)) by h;",
        "let h: @(known(n)) = { rewrite known(n) => (n === n) using prove!(known(n) === unfold!(known(n))); prove(known(n)) }; { prove(known(n)) by h; }; prove(known(n)) by h;",
    ] {
        let (core, diagnostics) = elaborate(&format!("{SCOPE_PRELUDE} fn f(n: u32) {{ {body} }}"));
        assert!(diagnostics.is_empty(), "{body}\n{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }
}

#[test]
fn anonymous_call_and_prove_facts_end_at_the_source_block() {
    for body in [
        "{ learn(n); }; prove(known(n));",
        "{ rewrite known(n) => (n === n) using prove!(known(n) === unfold!(known(n))); prove(known(n)); }; prove(known(n));",
        "{ let hidden: @(known(n)) = { rewrite known(n) => (n === n) using prove!(known(n) === unfold!(known(n))); _ }; }; prove(known(n));",
        "{ rewrite known(n) => (n === n) using prove!(known(n) === unfold!(known(n))); }; prove(known(n));",
    ] {
        let (core, diagnostics) = elaborate(&format!("{SCOPE_PRELUDE} fn f(n: u32) {{ {body} }}"));
        assert_eq!(core.diags.len(), 1, "{body}\n{diagnostics}");
        assert_eq!(
            core.diags[0].1.code,
            proverb_elab::codes::PROOF_NOT_FOUND,
            "{body}\n{diagnostics}"
        );
    }
}

#[test]
fn return_guarantees_do_not_use_facts_from_completed_inner_blocks() {
    let (core, diagnostics) = elaborate(&format!(
        "{SCOPE_PRELUDE} fn f(n: u32) -> () gives(@(known(n))) {{ {{ learn(n); }}; }}"
    ));
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(
        core.diags[0].1.code,
        proverb_elab::codes::PROOF_NOT_FOUND,
        "{diagnostics}"
    );
    let (core, diagnostics) = elaborate(&format!(
        "{SCOPE_PRELUDE} fn f(n: u32) -> () gives(@(known(n))) {{ let h: @(known(n)) = {{ rewrite known(n) => (n === n) using prove!(known(n) === unfold!(known(n))); _ }}; }}"
    ));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn terminal_branch_proofs_use_only_their_own_facts_and_scope() {
    let source = format!(
        "{SCOPE_PRELUDE} fn f(n: u32, choose: bool) -> () gives(@(known(n))) {{ if choose {{ learn(n); prove(known(n)); return; }} else {{ learn(n); prove(known(n)); return; }} }}"
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let (core, diagnostics) = elaborate(&source.replace("else { learn(n);", "else {"));
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(
        core.diags[0].1.code,
        proverb_elab::codes::PROOF_NOT_FOUND,
        "{diagnostics}"
    );
}

#[test]
fn a_surviving_control_guard_keeps_its_original_capture() {
    let source =
        "fn f(choose: bool) { if choose { return; } else {} let h: @(choose === false) = _; }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let source = "fn f(input: bool) { let mut choose = input; if choose { return; } else {} choose = true; let h: @(choose === false) = _; }";
    let (core, diagnostics) = elaborate(source);
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(
        core.diags[0].1.code,
        proverb_elab::codes::PROOF_NOT_FOUND,
        "{diagnostics}"
    );
}

#[test]
fn nested_control_guards_preserve_only_their_primitive_dependencies() {
    for source in [
        "fn f(c: bool) { { if c { return; } else {} }; let h: @(c === false) = _; }",
        "fn f(n: u32,m: u32) { { if n < m { return; } else {} }; let h: @(m <= n) = _; }",
        "fn f(c: bool) { let old = c; let mut c = c; { if c { return; } else {} }; c = true; let h: @(old === false) = _; }",
    ] {
        let (core, diagnostics) = elaborate(source);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }
    let source = "fn f(c: bool) { let mut c = c; { if c { return; } else {} }; c = true; let h: @(c === false) = _; }";
    let (core, diagnostics) = elaborate(source);
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(
        core.diags[0].1.code,
        proverb_elab::codes::PROOF_NOT_FOUND,
        "{diagnostics}"
    );
    let (core, diagnostics) = elaborate(&format!(
        "{SCOPE_PRELUDE} fn f(n:u32,c:bool) {{ {{ learn(n); if c {{ return; }} else {{}} }}; prove(known(n)); }}"
    ));
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(
        core.diags[0].1.code,
        proverb_elab::codes::PROOF_NOT_FOUND,
        "{diagnostics}"
    );
}

#[test]
fn runtime_proof_statements_follow_their_actual_local_and_call_contexts() {
    let (core, diagnostics) = elaborate(include_str!("generic-proof-sequence.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn a_late_unused_proof_is_still_checked() {
    let source = "logic fn same(a: Nat,b: Nat) -> Prop { a === b } fn f(x: u32) -> (r: u32) gives(@(same(x,r))) { let y = x; let h: @(0 === 1) = _; rewrite same(x,y) => (x === y) using prove!(same(x,y) === unfold!(same(x,y))); y }";
    let (core, diagnostics) = elaborate(source);
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_elab::codes::PROOF_NOT_FOUND);
    assert!(diagnostics.contains("0 === 1"), "{diagnostics}");
}

#[test]
fn proofs_after_calls_do_not_assume_unpromised_results() {
    let source = "logic fn same(a: Nat,b: Nat) -> Prop { a === b } fn arbitrary(x: u32) -> u32 { x } fn f(x: u32) -> (r: u32) gives(@(same(x,r))) { let y = arbitrary(x); rewrite same(x,y) => (x === y) using prove!(same(x,y) === unfold!(same(x,y))); y }";
    let (core, diagnostics) = elaborate(source);
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_elab::codes::PROOF_NOT_FOUND);
}

#[test]
fn captured_equations_survive_moves_but_fresh_reads_do_not() {
    let prelude = "use std::logical::ModelOf; logic fn same<A: Logical + Copy>(a: A,b: A) -> Prop { a === b } ";
    let accepted = "fn f<T: ?Discard>(x: T) -> (r: T) gives(@(same<ModelOf<T>>(x,r))) { let h = prove!(same<ModelOf<T>>(x,x) === unfold!(same<ModelOf<T>>(x,x))); let y = x; rewrite same<ModelOf<T>>(y,y) => (y === y) using h; y }";
    let (core, diagnostics) = elaborate(&format!("{prelude}{accepted}"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let rejected = "fn f<T: ?Discard>(x: T) -> (r: T) gives(@(same<ModelOf<T>>(x,r))) { let y = x; let h = prove!(same<ModelOf<T>>(x,x) === unfold!(same<ModelOf<T>>(x,x))); y }";
    let (core, diagnostics) = elaborate(&format!("{prelude}{rejected}"));
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_elab::codes::USED_MOVED);
    assert!(
        diagnostics.contains("`x` is used after its value is moved out"),
        "{diagnostics}"
    );
    assert!(diagnostics.contains("moved out here"), "{diagnostics}");
}

#[test]
fn late_captures_follow_assignment_and_shadowing_without_rebinding_old_equations() {
    let prelude = "logic fn same(a: Nat,b: Nat) -> Prop { a === b } ";
    let accepted = "fn f(x: u32) -> (r: u32) gives(@(same(r,1))) { let mut y = x; let old = prove!(same(y,x) === unfold!(same(y,x))); y = 1; rewrite same(x,x) => (x === x) using old; prove(same(x,x)); let y = y; rewrite same(y,1) => (y === 1) using prove!(same(y,1) === unfold!(same(y,1))); y }";
    let (core, diagnostics) = elaborate(&format!("{prelude}{accepted}"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let rejected = accepted.replace(
        "rewrite same(x,x) => (x === x) using old",
        "rewrite same(y,x) => (y === x) using old",
    );
    let (core, diagnostics) = elaborate(&format!("{prelude}{rejected}"));
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_types::codes::MISMATCH);
}

#[test]
fn unit_and_empty_contracts_check_every_erased_expression() {
    let prelude =
        "logic fn same(a: Nat,b: Nat) -> Prop { a === b } fn arbitrary(x: u32) -> u32 { x } ";
    for body in [
        "fn f(x: u32) { let y = arbitrary(x); let h = prove!(same(y,y) === unfold!(same(y,y))); rewrite same(y,y) => (y === y) using h; prove(same(y,y)); }",
        "fn f(x: u32) -> u32 { let y = arbitrary(x); let h = prove!(same(y,y) === unfold!(same(y,y))); prove(y === y); y }",
        "fn f() { let h: @(0 === 0) = _; }",
    ] {
        let (core, diagnostics) = elaborate(&format!("{prelude}{body}"));
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }
    for statement in [
        "let h: @(0 === 1) = _;",
        "prove(0 === 1);",
        "rewrite 0 => (1);",
        "prove!(same(0,0) === unfold!(same(0,0))); prove(0 === 1);",
    ] {
        let source = format!(
            "{prelude}fn f(x: u32) {{ let y = arbitrary(x); let ok = prove!(same(y,y) === unfold!(same(y,y))); {statement} }}"
        );
        let (core, diagnostics) = elaborate(&source);
        assert_eq!(core.diags.len(), 1, "{diagnostics}");
        assert_eq!(
            core.diags[0].1.code,
            proverb_elab::codes::PROOF_NOT_FOUND,
            "{diagnostics}"
        );
    }
}

#[test]
fn explicit_prove_selects_typed_checking_without_an_unrelated_marker() {
    for statement in [
        "prove(y === y) by refl(y);",
        "let h = prove(y === y) by refl(y);",
        "let h = prove(y === y);",
        "let h = refl(y);",
        "(refl(y));",
        "let h = (prove(y === y) by refl(y));",
        "let h = (prove!(same(y,y) === unfold!(same(y,y))));",
    ] {
        let source = format!(
            "logic fn same(a: Nat,b: Nat) -> Prop {{ a === b }} logic fn refl(n: Nat) -> @(n === n) {{ _ }} fn f(x: u32) {{ let y = x; {statement} }}"
        );
        let (core, diagnostics) = elaborate(&source);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }
    let prelude = "logic fn same(a: Nat,b: Nat) -> Prop { a === b } fn identity(x: u32) -> (r: u32) gives(@(same(x,r))) { rewrite same(x,x) => (x === x) using prove!(same(x,x) === unfold!(same(x,x))); x } ";
    let (core, diagnostics) = elaborate(&format!(
        "{prelude}fn f(x: u32) {{ let y = identity(x); prove(same(x,y)); }}"
    ));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let (core, diagnostics) = elaborate(&format!(
        "{prelude}fn f(x: u32) {{ prove(same(x,x)); let y = identity(x); }}"
    ));
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_elab::codes::PROOF_NOT_FOUND);
}

#[test]
fn proofs_after_zero_code_declarations_and_returns_are_not_omitted() {
    let source = "fn f(x: u32) -> u32 { fn helper(y: u32) -> u32 { y } let h: @(0 === 1) = _; x }";
    let (core, diagnostics) = elaborate(source);
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_elab::codes::PROOF_NOT_FOUND);
    let source = "fn f(x: u32) -> u32 { return x; let h: @(0 === 1) = _; }";
    let (core, diagnostics) = elaborate(source);
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert!(
        diagnostics.contains("a proof statement in unreachable source"),
        "{diagnostics}"
    );
    for trailing in [
        "{ let bad: @(0 === 1) = _; };",
        "if true { let bad: @(0 === 1) = _; } else {};",
        "prove(0 === 1);",
        "(prove(0 === 1));",
        "{ refl(x); };",
        "{ let h = (refl(x)); };",
    ] {
        let source = format!(
            "logic fn refl(n: Nat) -> @(n === n) {{ _ }} fn f(x: u32) -> u32 {{ let ok: @(0 === 0) = _; return x; {trailing} }}"
        );
        let (core, diagnostics) = elaborate(&source);
        assert_eq!(core.diags.len(), 1, "{diagnostics}");
        assert!(
            diagnostics.contains("a proof statement in unreachable source"),
            "{diagnostics}"
        );
    }
}

#[test]
fn unreachable_logical_member_calls_are_never_silently_erased() {
    let prelude = "use std::logical::False; trait L { logic fn impossible(p: @False) -> @False; } impl L for u32 { logic fn impossible(p: @False) -> @False { p } } ";
    for call in ["T::impossible(_)", "<u32 as L>::impossible(_)"] {
        let (core, diagnostics) = elaborate(&format!(
            "{prelude}fn f<T: L>(x:u32)->u32 {{ return x; {{ {call}; }}; }}"
        ));
        assert_eq!(core.diags.len(), 1, "{diagnostics}");
        assert!(
            diagnostics.contains("a proof statement in unreachable source"),
            "{diagnostics}"
        );
    }
}

#[test]
fn helper_identity_and_parentheses_preserve_statement_proofs() {
    let source = "logic fn opaque(n:Nat)->Nat { n } logic fn law(n:Nat)->@(opaque(n)===n) { rewrite opaque(n)=>(n) using prove!(opaque(n) === unfold!(opaque(n))); _ } fn f(x:u32)->(r:u32) gives(@(opaque(x)===x)) { let y=x; (prove(opaque(y)===y) by law(y)); y }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let source =
        "use std::logical::sym as flip; fn f(x:u32) { let y=x; let h:@(y===y)=_; flip(h); }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for source in [
        "use std::logical::sym as flip; fn f(x:u32)->u32 { return x; { flip(_); }; }",
        "use std::logical::congr; fn f(x:u32)->u32 { return x; congr(_,_); }",
    ] {
        let (core, diagnostics) = elaborate(source);
        assert_eq!(core.diags.len(), 1, "{diagnostics}");
        assert!(
            diagnostics.contains("a proof statement in unreachable source"),
            "{diagnostics}"
        );
    }
    let (core, diagnostics) = elaborate("fn sym(x:u32)->u32 { x } fn f(x:u32)->u32 { sym(x) }");
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn an_ignored_expression_consumes_its_move_before_a_fresh_proof_capture() {
    let prelude = "use std::logical::ModelOf; logic fn same<A: Logical + Copy>(a: A,b: A) -> Prop { a === b } ";
    for (bound, expected) in [
        ("?Discard", Some(proverb_elab::codes::DISCARD_REQUIRED)),
        ("Discard", Some(proverb_elab::codes::USED_MOVED)),
        ("Copy", None),
    ] {
        let source = format!(
            "{prelude}fn f<T: {bound}>(x: T) {{ x; let h = prove!(same<ModelOf<T>>(x,x) === unfold!(same<ModelOf<T>>(x,x))); }}"
        );
        let (core, diagnostics) = elaborate(&source);
        if let Some(code) = expected {
            assert_eq!(core.diags.len(), 1, "{diagnostics}");
            assert_eq!(core.diags[0].1.code, code, "{diagnostics}");
        } else {
            assert!(diagnostics.is_empty(), "{diagnostics}");
            proverb_core::check_program(&core.program).unwrap();
        }
    }
}

#[test]
fn unused_source_proofs_remain_checked_inside_the_final_core_certificate() {
    use proverb_core::proof_kernel::Term;
    let (mut core, diagnostics) = elaborate("fn f(x: u32) { let y = x; let h: @(y === y) = _; }");
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    fn corrupt(term: &mut Term) -> bool {
        match term {
            Term::Lam { body, .. } => corrupt(body),
            Term::LetE { value, .. } => {
                **value = Term::Constant {
                    name: "True.intro".into(),
                    levels: vec![],
                };
                true
            }
            _ => false,
        }
    }
    let definition = core
        .program
        .logical_definitions
        .iter_mut()
        .find(|d| d.name == "$source postcondition f")
        .unwrap();
    assert!(
        corrupt(&mut definition.value),
        "the unused checked proof must be retained"
    );
    assert!(proverb_core::check_program(&core.program).is_err());
}

#[test]
fn explicit_opening_proves_only_the_selected_application() {
    let source = "logic fn identity(n: Nat) -> Nat { n }\nlogic fn law(n: Nat) -> @(identity(n) === n) { rewrite identity(n) => (n) using prove!(identity(n) === unfold!(identity(n))); _ }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for rejected in [
        source.replace(
            "rewrite identity(n) => (n) using prove!(identity(n) === unfold!(identity(n)));",
            "",
        ),
        source.replace(
            "rewrite identity(n) => (n) using prove!(identity(n) === unfold!(identity(n)));",
            "rewrite identity(0) => (0) using prove!(identity(0) === unfold!(identity(0)));",
        ),
    ] {
        let (core, diagnostics) = elaborate(&rejected);
        assert_eq!(core.diags.len(), 1, "{diagnostics}");
        assert_eq!(
            core.diags[0].1.code,
            proverb_elab::codes::PROOF_NOT_FOUND,
            "{diagnostics}"
        );
    }
}

#[test]
fn opening_a_proposition_uses_checked_equality_transport() {
    let source = "logic fn le(a: Nat, b: Nat) -> Prop { a <= b }\nlogic fn reflexive(n: Nat) -> @(le(n,n)) { rewrite le(n,n) => (n <= n) using prove!(le(n,n) === unfold!(le(n,n))); _ }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn opening_keeps_nested_helpers_opaque() {
    let source = "logic fn first(n: Nat) -> Nat { n }\nlogic fn second(n: Nat) -> Nat { first(n) }\nlogic fn law(n: Nat) -> @(second(n) === n) { rewrite second(n) => (first(n)) using prove!(second(n) === unfold!(second(n))); rewrite first(n) => (n) using prove!(first(n) === unfold!(first(n))); _ }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let reversed = source.replace(
        "rewrite second(n) => (first(n)) using prove!(second(n) === unfold!(second(n))); rewrite first(n) => (n) using prove!(first(n) === unfold!(first(n)));",
        "rewrite first(n) => (n) using prove!(first(n) === unfold!(first(n))); rewrite second(n) => (first(n)) using prove!(second(n) === unfold!(second(n)));",
    );
    let (core, diagnostics) = elaborate(&reversed);
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_elab::codes::PROOF_NOT_FOUND);
    // Ordinary rewrites run once in source order; obtaining a later equation
    // does not re-run an earlier rewrite on the newly introduced helper.
    let (core, diagnostics) = elaborate(&source.replace(
        "rewrite first(n) => (n) using prove!(first(n) === unfold!(first(n)));",
        "",
    ));
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_elab::codes::PROOF_NOT_FOUND);
}

#[test]
fn logical_let_values_are_known_when_opening_or_proving() {
    for source in [
        "logic fn law() -> @(0 === 0) { let zero: Nat = 0; let proof: @(zero === 0) = _; _ }",
        "logic fn identity(n: Nat) -> Nat { n } logic fn law(n: Nat) -> @(identity(n) === n) { let alias = n; rewrite identity(alias) => (alias) using prove!(identity(alias) === unfold!(identity(alias))); _ }",
    ] {
        let (core, diagnostics) = elaborate(source);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }
}

#[test]
fn a_known_local_function_value_still_has_no_openable_declaration() {
    let source = "logic fn identity(n: Nat) -> Nat { n } logic fn law(n: Nat) -> @(identity(n) === n) { let f = identity; rewrite f(n) => (n) using prove!(f(n) === unfold!(f(n))); _ }";
    let (core, diagnostics) = elaborate(source);
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(
        core.diags[0].1.code,
        proverb_elab::codes::UNFOLD_ACCESS,
        "{diagnostics}"
    );
    assert!(diagnostics.contains("indirect call"), "{diagnostics}");
}

#[test]
fn opening_scope_ends_but_a_checked_proof_can_escape() {
    let source = "logic fn identity(n: Nat) -> Nat { n }\nlogic fn law(n: Nat) -> @(identity(n) === n) { let h: @(identity(n) === n) = { rewrite identity(n) => (n) using prove!(identity(n) === unfold!(identity(n))); _ }; h }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let leak = "logic fn identity(n: Nat) -> Nat { n }\nlogic fn law(n: Nat) -> @(identity(n) === n) { let unrelated: @(n === n) = { rewrite identity(n) => (n) using prove!(identity(n) === unfold!(identity(n))); _ }; _ }";
    let (core, diagnostics) = elaborate(leak);
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_elab::codes::PROOF_NOT_FOUND);
}

#[test]
fn openings_transport_proof_parameters_and_call_arguments() {
    let source = "logic fn same(a: Nat,b: Nat) -> Prop { a === b }\nlogic fn take(n: Nat,h: @(same(n,n))) -> @(same(n,n)) { h }\nlogic fn law(n: Nat,h: @(n === n)) -> @(same(n,n)) { rewrite same(n,n) => (n === n) using prove!(same(n,n) === unfold!(same(n,n))); take(n,h) }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn implementation_laws_can_open_their_own_logical_operations() {
    let source = "trait Order { logic fn le(a: Nat,b: Nat) -> Prop; logic fn refl(a: Nat) -> @(Self::le(a,a)); }\nstruct S {}\nimpl Order for S { logic fn le(a: Nat,b: Nat) -> Prop { a <= b } logic fn refl(a: Nat) -> @(Self::le(a,a)) { rewrite Self::le(a,a) => (a <= a) using prove!(Self::le(a,a) === unfold!(Self::le(a,a))); _ } }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn explicit_openings_apply_to_generic_runtime_entry_captures() {
    let source = "use std::logical::ModelOf; logic fn same<A: Logical + Copy>(a: A,b: A) -> Prop { a === b } fn identity<T: ?Discard>(x: T) -> (r: T) gives(@(same<ModelOf<T>>(r,x))) { rewrite same<ModelOf<T>>(x,x) => (x === x) using prove!(same<ModelOf<T>>(x,x) === unfold!(same<ModelOf<T>>(x,x))); x }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn opening_permission_is_directional_by_module_and_receiver() {
    for (definition, caller, allowed) in [
        ("example/defs.prvb", "example/law.prvb", true),
        ("example/defs.prvb", "example/child/law.prvb", true),
        ("example/child/defs.prvb", "example/law.prvb", false),
        ("example/child/defs.prvb", "example/sibling/law.prvb", false),
        ("other/defs.prvb", "example/law.prvb", false),
    ] {
        let path = definition.rsplit_once('/').unwrap().0.replace('/', "::");
        let text = format!(
            "// file: {definition}\npub logic fn identity(n: Nat) -> Nat {{ n }}\n// file: {caller}\nuse {path}::identity as alias;\nlogic fn law(n: Nat) -> @(alias(n) === n) {{ rewrite alias(n) => (n) using prove!(alias(n) === unfold!(alias(n))); _ }}"
        );
        let (core, diagnostics) = elaborate(&text);
        if allowed {
            assert!(diagnostics.is_empty(), "{diagnostics}");
            proverb_core::check_program(&core.program).unwrap();
        } else {
            assert_eq!(core.diags.len(), 1, "{diagnostics}");
            assert_eq!(
                core.diags[0].1.code,
                proverb_elab::codes::UNFOLD_ACCESS,
                "{diagnostics}"
            );
        }
    }
    let source = "struct S {} impl S { logic fn identity(n: Nat) -> Nat { n } logic fn law(n: Nat) -> @(S::identity(n) === n) { rewrite S::identity(n) => (n) using prove!(S::identity(n) === unfold!(S::identity(n))); _ } }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let moved = source.replace("} logic fn law", "} } logic fn law");
    let (core, diagnostics) = elaborate(moved.strip_suffix(" }").unwrap());
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(
        core.diags[0].1.code,
        proverb_elab::codes::UNFOLD_ACCESS,
        "{diagnostics}"
    );
}

#[test]
fn runtime_call_certificates_wait_for_their_concrete_logical_witnesses() {
    let source = include_str!("generic-concrete-certificates.prvb");
    for source in [
        source.to_owned(),
        source.replace("identity<u32>(x)", "identity(x)"),
    ] {
        let (core, diagnostics) = elaborate(&source);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }
}

#[test]
fn direct_logical_trait_guarantees_select_the_typed_certificate_path() {
    let source = include_str!("generic-trait-certificates.prvb");
    for call in ["T::rel(x,r)", "<T as Relation>::rel(x,r)"] {
        let source = source.replace("related<T>(x,r)", call);
        let (core, diagnostics) = elaborate(&source);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
        assert_eq!(
            core.program
                .generics
                .functions
                .iter()
                .filter(|g| g.definition.typed_postcondition.is_some())
                .count(),
            3
        );
    }
}

/// The diagnostics of a program that type checking or elaboration rejects.
fn rejected(text: &str) -> String {
    let resolved = resolve(PackageSource::from_example(text));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    if checked.errors() > 0 {
        return checked.render(&resolved);
    }
    proverb_elab::elaborate(&resolved, &checked, 1).render(&resolved)
}

/// The elaborated program and its diagnostics. Where type checking
/// rejects the program (logic bodies are type checked too), the diagnostics
/// are type checking's.
fn elaborate(text: &str) -> (proverb_elab::Elaborated, String) {
    let resolved = resolve(PackageSource::from_example(text));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
    if checked.errors() > 0 {
        return (elaborated, checked.render(&resolved));
    }
    let diagnostics = elaborated.render(&resolved);
    (elaborated, diagnostics)
}

#[test]
fn source_definitions_and_exported_laws_are_checked_then_sealed() {
    let (core, diagnostics) = elaborate(include_str!("logical-source.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    for name in [
        "logical_identity",
        "identity_law",
        "keep_proof",
        "client_law",
        "generic_identity",
        "generic_law",
        "generic_client",
        "generic_prop_client",
        "generic_apply",
        "apply_law",
        "apply_client",
    ] {
        assert!(
            core.program
                .logical_definitions
                .iter()
                .any(|d| d.name.ends_with(name)),
            "missing checked export {name}"
        );
    }
    proverb_core::check_program(&core.program).unwrap();
    let mut env = CheckedLogicEnv::new(core.program.logical_definitions).unwrap();
    assert!(
        env.check_proof(
            Term::Nat { value: "42".into() },
            Term::Constant {
                name: "Nat".into(),
                levels: vec![]
            },
        )
        .is_err(),
        "a checked value is not a proof"
    );
}

#[test]
fn clients_use_exported_laws_without_implicitly_opening_bodies() {
    let text = include_str!("logical-source.prvb");
    let (core, diagnostics) = elaborate(&text.replace("{ identity_law(n) }", "{ _ }"));
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_elab::codes::PROOF_NOT_FOUND);
    assert!(
        diagnostics.contains("logical_identity(n) === n"),
        "{diagnostics}"
    );
}

#[test]
fn a_logical_body_cannot_choose_its_abstract_parameter_type() {
    let (core, diagnostics) = elaborate("logic fn bad<A: Logical + Copy>(value: A) -> A { 42 }");
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_types::codes::MISMATCH);
}

#[test]
fn higher_order_logical_parameter_domains_retain_distinct_types() {
    let (core, diagnostics) = elaborate(
        "logic fn bad<A: Logical + Copy, B: Logical + Copy>(f: A -> B, x: B) -> B { f(x) }",
    );
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_types::codes::MISMATCH);
}

#[test]
fn explicit_logical_type_arguments_preserve_the_instantiated_value_type() {
    let (core, diagnostics) = elaborate(
        "logic fn identity<A: Logical + Copy>(value: A) -> A { value }\nlogic fn bad(n: Nat) -> Prop { identity<Prop>(n) }",
    );
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_types::codes::MISMATCH);
}

#[test]
fn potentially_linear_logical_parameters_are_not_assumed_pure() {
    let (core, diagnostics) = elaborate("logic fn identity<A: Logical>(value: A) -> A { value }");
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_elab::codes::NOT_YET);
    assert!(
        diagnostics.contains("Logical and Copy bounds"),
        "{diagnostics}"
    );
}

#[test]
fn logical_arguments_are_not_silently_discarded_on_non_functions() {
    for ty in ["Nat<Prop>", "A<Nat>", "A(0)"] {
        let (core, diagnostics) = elaborate(&format!(
            "logic fn bad<A: Logical + Copy>(n: {ty}) -> Nat {{ 42 }}"
        ));
        assert_eq!(core.diags.len(), 1, "{diagnostics}");
        assert_eq!(core.diags[0].1.code, proverb_elab::codes::NOT_YET);
    }
}

#[test]
fn logical_indices_on_explicit_type_arguments_are_not_dropped() {
    let (core, diagnostics) = elaborate(
        "logic fn identity<A: Logical + Copy>(value: A) -> A { value }\nlogic fn bad(n: Nat) -> Nat { identity<Nat(0)>(n) }",
    );
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_elab::codes::NOT_YET);
    assert!(
        diagnostics.contains("indexed logical call"),
        "{diagnostics}"
    );
}

#[test]
fn snapshots_retain_their_source_type_and_range_in_logical_signatures() {
    let (core, diagnostics) = elaborate(include_str!("snapshot-signatures.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    for source in [
        "logic fn bad(n: Nat) -> Snap<u8> { n }",
        "logic fn bad(n: Nat) -> Snap<u8> { snap!(n) }",
        "logic fn bad(x: Snap<u8>) -> Snap<u32> { snap!(x) }",
        "logic fn bad(p: Prop, q: Prop, h: @p) -> @q { snap!(h) }",
        "logic fn bad(x: Snap<u16>) -> Snap<u8> { x }",
        "logic fn bad(x: Snap<u64>) -> Nat { x }",
        "logic fn bad(x: Snap<i8>) -> Snap<i16> { x }",
        "logic fn bad(x: Snap<i8>) -> Snap<u8> { x }",
        "logic fn bad(x: Int) -> Snap<i8> { x }",
        "logic fn bad(x: Snap<u8>) -> Snap<u8> { x + x }",
        "logic fn bad(x: Snap<@(7)>) -> Nat { x }",
        "logic fn bad<T: Copy>(x: Snap<T>) -> T { x }",
    ] {
        let diagnostics = rejected(source);
        assert!(!diagnostics.is_empty(), "accepted {source}");
    }
}

#[test]
fn explicit_snapshot_reads_check_the_range_of_the_current_place() {
    let (core, diagnostics) = elaborate(include_str!("snapshot-reads.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for (source, expected) in [
        (
            "// file: lib/model/data.prvb\npub struct Data { hidden: bool }\n// file: lib/client.prvb\nuse lib::model::Data; fn expose(x: Data) needs(@(snap!(x.hidden) === true)) {}",
            "P0204",
        ),
        (
            "struct Inner { flag: bool } struct Outer { inner: Inner } fn gate(x:Outer) needs(@(snap!(x.inner.flag) === true)) {} fn bad() { gate(Outer { inner: Inner { flag: false } }); }",
            "P0312",
        ),
        (
            "fn g()->i8 { let mut a:i8=-128; let b:i8=-128; let h=prove(snap!(a) === snap!(b)); a=127; prove(snap!(a) === snap!(b)) by h; a }",
            "P0200",
        ),
        (
            "fn mirror(x:bool)->(r:bool) gives(@(snap!(r) === snap!(x))) { !x }",
            "P0312",
        ),
        (
            "fn gate(x:bool) needs(@(snap!(x) === true)) {} fn f() { gate(false); }",
            "P0312",
        ),
        (
            "logic fn f(x:Snap<u16>)->@(x===x) {_} fn g()->u8 { let a:u8=7; let h=f(snap!(a)); a }",
            "P0200",
        ),
        (
            "fn g()->u8 { let mut a:u8=7; let b:u8=7; let h=prove(snap!(a) === snap!(b)); a=42; prove(snap!(a) === snap!(b)) by h; a }",
            "P0200",
        ),
    ] {
        let (_, diagnostics) = elaborate(source);
        assert!(diagnostics.contains(expected), "{source}: {diagnostics}");
    }
}

#[test]
fn final_reads_belong_to_the_mutable_formal_at_return() {
    let source = include_str!("snapshot-reads.prvb");
    for invalid in [
        source.replace("flag = true", "flag = false"),
        source.replace("snap!(final!(flag))", "snap!(flag)"),
        source.replace("prove(snap!(old) === false)", "prove(snap!(old) === true)"),
        source.replace("prove(n === 42)", "prove(n === 0)"),
    ] {
        let (_, diagnostics) = elaborate(&invalid);
        assert!(diagnostics.contains("P0312"), "{diagnostics}");
    }
    for invalid in [
        "fn f(x:bool) gives(@(final!(x) === true)) {}",
        "fn f(x:&bool) gives(@(final!(x) === true)) {}",
        "fn f(x:&mut bool) needs(@(final!(x) === false)) {}",
        "fn f(x:&mut bool) { let h=prove(final!(x) === true); }",
    ] {
        let (_, diagnostics) = elaborate(invalid);
        assert!(
            diagnostics.contains("final outside a mutable parameter's postcondition"),
            "{invalid}: {diagnostics}"
        );
    }
    for valid in [
        source.replace("final!(flag)", "final(flag)"),
        "fn final(x:bool)->bool {false} fn f(x:&mut bool) gives(@(snap!(final!(x)) === true)) { x=true; } fn caller()->bool {final(true)}".into(),
    ] {
        let (core, diagnostics) = elaborate(&valid);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }
}

#[test]
fn pointer_snapshots_use_the_selected_target_width() {
    for width in [32, 64] {
        for fixed in [32, 64] {
            for sign in ["u", "i"] {
                let source =
                    format!("logic fn width(x: Snap<{sign}size>) -> Snap<{sign}{fixed}> {{ x }}");
                let resolved = resolve(PackageSource::from_example(&source));
                assert_eq!(resolved.errors(), 0, "{}", resolved.render());
                let target = proverb_target::Target {
                    pointer_width: proverb_target::PointerWidth::from_bits(width).unwrap(),
                    ..proverb_target::Target::host()
                };
                // the snapshot of a pointer-sized integer is the bounded
                // integer of the target's width: type checking decides
                let checked = proverb_types::check_for_target(&resolved, 1, true, target);
                assert_eq!(
                    checked.errors() == 0,
                    width == fixed,
                    "{}",
                    checked.render(&resolved)
                );
                if width == fixed {
                    let core = proverb_elab::elaborate(&resolved, &checked, 1);
                    assert!(core.diags.is_empty(), "{}", core.render(&resolved));
                    proverb_core::check_program(&core.program).unwrap();
                }
            }
        }
    }
}

#[test]
fn proof_type_arguments_report_the_universe_gap_without_collapsing_sorts() {
    let (core, diagnostics) = elaborate(
        "logic fn identity<A: Logical + Copy>(value: A) -> A { value }\nlogic fn client(p: Prop, h: @p) -> @p { identity<@p>(h) }",
    );
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_elab::codes::NOT_YET);
    assert!(
        diagnostics.contains("universe-polymorphic"),
        "{diagnostics}"
    );
}

#[test]
fn a_runtime_type_does_not_satisfy_a_logical_type_parameter() {
    let (core, diagnostics) = elaborate(
        "logic fn identity<A: Logical + Copy>(value: A) -> A { value }\nlogic fn bad(value: bool) -> bool { identity<bool>(value) }",
    );
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_elab::codes::NOT_YET);
    assert!(
        diagnostics.contains("runtime type argument"),
        "{diagnostics}"
    );
}

#[test]
fn logical_generic_modifiers_and_defaults_are_not_dropped() {
    for parameter in [
        "A: Logical + !Copy",
        "A: Logical + Copy + !Discard",
        "A: Logical + Copy = Nat",
    ] {
        let (core, diagnostics) = elaborate(&format!(
            "logic fn identity<{parameter}>(value: A) -> A {{ value }}"
        ));
        assert_eq!(core.diags.len(), 1, "{diagnostics}");
        assert_eq!(core.diags[0].1.code, proverb_elab::codes::NOT_YET);
    }
}

#[test]
fn an_unused_false_law_is_rejected_at_its_hole() {
    let (core, diagnostics) = elaborate("logic fn false_law(n: Nat) -> @(n === n + 1) { _ }");
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_elab::codes::PROOF_NOT_FOUND);
    assert!(core.program.logical_definitions.is_empty());
}

#[test]
fn declarations_are_checked_in_dependency_order() {
    let (core, diagnostics) = elaborate(
        "logic fn law(n: Nat) -> @(identity(n) === n) { rewrite identity(n) => (n) using prove!(identity(n) === unfold!(identity(n))); _ }\nlogic fn identity(n: Nat) -> Nat { n }",
    );
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn a_forged_serialized_logical_body_is_rejected_independently() {
    let (mut core, diagnostics) = elaborate("logic fn identity(n: Nat) -> Nat { n }");
    assert!(diagnostics.is_empty(), "{diagnostics}");
    core.program.logical_definitions[0].value = Term::Constant {
        name: "True.intro".into(),
        levels: vec![],
    };
    assert!(proverb_core::check_program(&core.program).is_err());
}

#[test]
fn a_hole_does_not_synthesize_a_logical_value_or_proposition() {
    for source in [
        "logic fn guess(n: Nat) -> Nat { _ }",
        "logic fn guess(p: Prop) -> Prop { _ }",
    ] {
        let (core, diagnostics) = elaborate(source);
        assert_eq!(core.diags.len(), 1, "{diagnostics}");
        assert_eq!(core.diags[0].1.code, proverb_types::codes::MISMATCH);
        assert!(
            diagnostics.contains("a hole can only stand for a proof"),
            "{diagnostics}"
        );
    }
}

#[test]
fn a_final_semicolon_does_not_return_a_logical_value_or_proof() {
    for source in [
        "logic fn bad(n: Nat) -> Nat { n; }",
        "logic fn bad(n: Nat) -> @(n === n) { _; }",
    ] {
        let (_, diagnostics) = elaborate(source);
        assert!(diagnostics.contains("P0200"), "{diagnostics}");
        assert!(diagnostics.contains("remove the `;`"), "{diagnostics}");
    }
}

#[test]
fn biconditional_checks_both_directions_and_boolean_results() {
    let (out, diagnostics) = elaborate(include_str!("biconditional-contract.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    assert!(
        out.program
            .fns
            .iter()
            .any(|f| f.typed_postcondition.is_some())
    );
    proverb_core::check_program(&out.program).unwrap();

    let unproved = proverb_elab::codes::PROOF_NOT_FOUND;
    for (bad, code) in [
        (
            "logic fn one_way(p: Prop, q: Prop, h: @(p ==> q)) -> @(p <==> q) { _ }",
            unproved,
        ),
        (
            "logic fn wrong(n: Nat) -> @(n <==> n) { _ }",
            proverb_types::codes::MISMATCH,
        ),
        (
            "fn only(flag: bool) -> u32 needs(@(flag <==> true)) { 42 } fn bad() -> u32 { only(false) }",
            unproved,
        ),
        (
            "fn wrong(flag: bool) -> (r: bool) gives(@(r <==> flag)) { true }",
            unproved,
        ),
    ] {
        let diagnostics = rejected(bad);
        assert!(
            diagnostics.contains(&format!("error[{code}]")),
            "{bad}: {diagnostics}"
        );
    }
}

#[test]
fn logical_equivalence_is_not_unconditionally_sameness() {
    let (_, diagnostics) = elaborate("logic fn bad(p: Prop) -> @(p == p) { _ }");
    assert!(
        diagnostics.contains("missing `Prop: PartialEquiv`"),
        "{diagnostics}"
    );
    let (core, diagnostics) = elaborate("logic fn good(p: Prop) -> @(p === p) { _ }");
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn logical_requirements_are_never_dropped() {
    let (core, diagnostics) = elaborate("trait Need {} logic fn f() -> Nat where bool: Need { 1 }");
    assert!(!core.diags.is_empty(), "{diagnostics}");
    assert!(core.program.logical_definitions.is_empty());
}

const RUNTIME_POST: &str = "logic fn model(n: Nat) -> Nat { n }
fn keep(n: u32) -> (r: u32) gives(@(r === model(n))) { rewrite model(n) => (n) using prove!(model(n) === unfold!(model(n))); n }";

#[test]
fn runtime_postconditions_export_a_checked_certificate_of_the_actual_body() {
    let (core, diagnostics) = elaborate(RUNTIME_POST);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let keep = core.program.fns.iter().find(|f| f.name == "keep").unwrap();
    assert!(keep.typed_postcondition.is_some());
    assert!(keep.gives_p.is_empty());
    proverb_core::check_program(&core.program).unwrap();
    let mut forged = core.program;
    forged
        .fns
        .iter_mut()
        .find(|f| f.name == "keep")
        .unwrap()
        .body = Some(proverb_core::Stmt::Ret(
        proverb_core::Operand::Nat(7),
        vec![],
    ));
    assert!(
        proverb_core::check_program(&forged).is_err(),
        "core must check the changed body independently"
    );
}

#[test]
fn a_header_trust_marker_alone_does_not_supply_an_executable_binding() {
    let (_, diagnostics) = elaborate(
        r#"
        use "sensor.h" {
            trusted "calibration protocol" fn read_sensor(n: u32) -> u32;
        }
        fn main() -> u32 { read_sensor(42) }
    "#,
    );
    assert!(diagnostics.contains("P0300"), "{diagnostics}");
    assert!(
        diagnostics.contains("a trusted declaration without a validated runtime binding"),
        "{diagnostics}"
    );
    assert!(!diagnostics.contains("P0115"), "{diagnostics}");
}

#[test]
fn a_trust_marker_on_a_body_preserves_its_typed_contract_obligations() {
    let source = include_str!("loop-call-requirement.prvb")
        .replace("fn checked(", r#"trusted "hardware wrapper" fn checked("#);
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let checked = core
        .program
        .fns
        .iter()
        .find(|f| f.name == "checked")
        .unwrap();
    assert!(
        checked
            .typed_postcondition
            .as_ref()
            .unwrap()
            .requirement
            .is_some()
    );
    proverb_core::check_program(&core.program).unwrap();

    for invalid in [
        source.replace("key(42))) { n }", "key(42))) { 0 }"),
        source.replace("relay(42, true)", "checked(0)"),
    ] {
        let (rejected, diagnostics) = elaborate(&invalid);
        assert!(
            rejected
                .diags
                .iter()
                .any(|(_, d)| d.code == proverb_elab::codes::PROOF_NOT_FOUND),
            "{diagnostics}"
        );
    }
}

#[test]
fn an_unprovable_runtime_postcondition_does_not_fall_back_to_legacy_search() {
    let source = RUNTIME_POST.replace(
        "model(n))) { rewrite model(n) => (n) using prove!(model(n) === unfold!(model(n))); n }",
        "model(n))) { rewrite model(n) => (n) using prove!(model(n) === unfold!(model(n))); 7 }",
    );
    let (core, diagnostics) = elaborate(&source);
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_elab::codes::PROOF_NOT_FOUND);
}

#[test]
fn a_runtime_assignment_does_not_rebind_the_entry_snapshot_in_a_contract() {
    let source = RUNTIME_POST.replace("keep(n:", "keep(mut n:").replace(
        "model(n))) { rewrite model(n) => (n) using prove!(model(n) === unfold!(model(n))); n }",
        "model(n))) { rewrite model(n) => (n) using prove!(model(n) === unfold!(model(n))); n = 7; n }",
    );
    let (core, diagnostics) = elaborate(&source);
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_elab::codes::PROOF_NOT_FOUND);
}

#[test]
fn copying_a_snapshot_then_overwriting_the_original_retains_the_old_value() {
    let source = RUNTIME_POST.replace("keep(n:", "keep(mut n:").replace(
        "model(n))) { rewrite model(n) => (n) using prove!(model(n) === unfold!(model(n))); n }",
        "model(n))) { rewrite model(n) => (n) using prove!(model(n) === unfold!(model(n))); let old = n; n = 7; old }",
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn a_guard_on_a_typed_contract_is_not_dropped() {
    for guard in ["true", "false", "42"] {
        let source = RUNTIME_POST.replace("model(n))) {", &format!("model(n)) if {guard}) {{"));
        let (core, diagnostics) = elaborate(&source);
        assert_eq!(core.diags.len(), 1, "{diagnostics}");
        assert_eq!(core.diags[0].1.code, proverb_elab::codes::NOT_YET);
        assert!(
            diagnostics.contains("conditional typed contract"),
            "{diagnostics}"
        );
    }
}

#[test]
fn runtime_certificates_follow_both_paths_and_their_common_continuation() {
    let source = RUNTIME_POST
        .replace("keep(n: u32)", "keep(n: u32, choose: bool)")
        .replace(
            "model(n))) { rewrite model(n) => (n) using prove!(model(n) === unfold!(model(n))); n }",
            "model(n))) { rewrite model(n) => (n) using prove!(model(n) === unfold!(model(n))); let answer = if choose { n } else { n }; answer }",
        );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let (bad, diagnostics) = elaborate(&source.replace("else { n }", "else { 7 }"));
    assert_eq!(bad.diags.len(), 1, "{diagnostics}");
    assert_eq!(bad.diags[0].1.code, proverb_elab::codes::PROOF_NOT_FOUND);
}

#[test]
fn a_branch_return_is_not_replaced_with_the_common_continuation() {
    let source = RUNTIME_POST
        .replace("keep(n: u32)", "keep(n: u32, choose: bool)")
        .replace(
            "model(n))) { rewrite model(n) => (n) using prove!(model(n) === unfold!(model(n))); n }",
            "model(n))) { rewrite model(n) => (n) using prove!(model(n) === unfold!(model(n))); if choose { return 7; } n }",
        );
    let (bad, diagnostics) = elaborate(&source);
    assert_eq!(bad.diags.len(), 1, "{diagnostics}");
    assert_eq!(bad.diags[0].1.code, proverb_elab::codes::PROOF_NOT_FOUND);
}

#[test]
fn a_typed_caller_uses_the_callee_contract_for_the_actual_argument() {
    let source = format!(
        "{RUNTIME_POST}\nfn forwarding(n: u32) -> (r: u32) gives(@(r === model(n))) {{ keep(n) }}"
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let (bad, diagnostics) = elaborate(&source.replace("{ keep(n) }", "{ keep(7) }"));
    assert_eq!(bad.diags.len(), 1, "{diagnostics}");
    assert_eq!(bad.diags[0].1.code, proverb_elab::codes::PROOF_NOT_FOUND);
}

#[test]
fn typed_callers_are_checked_in_dependency_order_and_can_cross_files() {
    let source = "// file: library/definitions.prvb\npub logic fn model(n: Nat) -> Nat { n }\npub fn keep(n: u32) -> (r: u32) gives(@(r === model(n))) { rewrite model(n) => (n) using prove!(model(n) === unfold!(model(n))); n }\n// file: library/client.prvb\nfn forwarding(n: u32) -> (r: u32) gives(@(r === model(n))) { rewrite model(n) => (n) using prove!(model(n) === unfold!(model(n))); keep(n) }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn consecutive_typed_calls_preserve_each_results_distinct_capture() {
    let source = format!(
        "{RUNTIME_POST}\nfn twice(mut n: u32) -> (r: u32) gives(@(r === model(n))) {{ let first = keep(n); n = keep(7); first }}"
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let (bad, diagnostics) = elaborate(&source.replace("keep(7); first", "keep(7); n"));
    assert_eq!(bad.diags.len(), 1, "{diagnostics}");
    assert_eq!(bad.diags[0].1.code, proverb_elab::codes::PROOF_NOT_FOUND);
}

#[test]
fn typed_calls_inside_branches_keep_guarantees_until_the_branch_ends() {
    let source = format!(
        "{RUNTIME_POST}\nfn choose(n: u32, b: bool) -> (r: u32) gives(@(r === model(n))) {{ if b {{ keep(n) }} else {{ keep(n) }} }}"
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    // Anonymous guarantees do not leave the source blocks that learned them.
    let after_blocks = source.replace(
        "{ if b { keep(n) } else { keep(n) } }",
        "{ let answer = if b { keep(n) } else { keep(n) }; answer }",
    );
    let (bad, diagnostics) = elaborate(&after_blocks);
    assert_eq!(bad.diags.len(), 1, "{diagnostics}");
    assert_eq!(bad.diags[0].1.code, proverb_elab::codes::PROOF_NOT_FOUND);
    let (bad, diagnostics) = elaborate(&source.replace("else { keep(n) }", "else { keep(7) }"));
    assert_eq!(bad.diags.len(), 1, "{diagnostics}");
    assert_eq!(bad.diags[0].1.code, proverb_elab::codes::PROOF_NOT_FOUND);
}

#[test]
fn a_boolean_call_result_keeps_its_capture_across_a_branch_and_overwrite() {
    let source = "logic fn same(a: bool, b: bool) -> Prop { a === b }\nfn keep(b: bool) -> (r: bool) gives(@(same(r,b))) { rewrite same(b,b) => (b === b) using prove!(same(b,b) === unfold!(same(b,b))); b }\nfn choose(b: bool) -> (r: bool) gives(@(same(r,b))) { let mut test = keep(b); let old = test; if test { test = false; } else { test = true; } old }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let (bad, diagnostics) = elaborate(&source.replace("} old }", "} test }"));
    assert_eq!(bad.diags.len(), 1, "{diagnostics}");
    assert_eq!(bad.diags[0].1.code, proverb_elab::codes::PROOF_NOT_FOUND);
}

const LOGICAL_TRAIT: &str = "trait Truth {
    logic fn law(n: Nat) -> @(n === n);
    logic fn again(n: Nat) -> @(n === n) { Self::law(n) }
}
struct S {}
impl Truth for S { logic fn law(n: Nat) -> @(n === n) { _ } }
logic fn check<T: Truth>(n: Nat) -> @(n === n) { T::again(n) }
logic fn concrete(n: Nat) -> @(n === n) { check<S>(n) }";

#[test]
fn logical_trait_members_defaults_and_abstract_witnesses_are_checked() {
    let (core, diagnostics) = elaborate(LOGICAL_TRAIT);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    assert!(
        core.program
            .generics
            .traits
            .iter()
            .any(|t| t.logical_interface.is_some())
    );
    assert!(
        core.program
            .generics
            .impls
            .iter()
            .any(|t| t.logical_witness.is_some())
    );
}

#[test]
fn a_logical_implementation_cannot_prove_itself_through_a_helper() {
    let source = "trait Bad { logic fn bad() -> @(0 === 1); }
logic fn helper<T: Bad>() -> @(0 === 1) { T::bad() }
struct S {}
impl Bad for S { logic fn bad() -> @(0 === 1) { helper<S>() } }";
    let (core, diagnostics) = elaborate(source);
    assert!(
        diagnostics.contains("logical definition depends on itself"),
        "{diagnostics}"
    );
    assert!(core.program.logical_definitions.is_empty());
}

#[test]
fn an_unused_false_logical_implementation_is_rejected() {
    let (_, diagnostics) = elaborate(
        "trait Bad { logic fn bad(n: Nat) -> @(n === n + 1); } struct S {} impl Bad for S { logic fn bad(n: Nat) -> @(n === n + 1) { _ } }",
    );
    assert!(diagnostics.contains("cannot prove"), "{diagnostics}");
}

#[test]
fn a_default_cannot_assume_its_own_implementation() {
    let (_, diagnostics) = elaborate(
        "trait Bad { logic fn bad(n: Nat) -> @(n === n + 1) { Self::bad(n) } } struct S {} impl Bad for S {}",
    );
    assert!(
        diagnostics.contains("calls itself without smaller arguments"),
        "{diagnostics}"
    );
}

#[test]
fn a_default_must_return_the_declared_fact_even_when_unused() {
    let (_, diagnostics) = elaborate(
        "trait Bad { logic fn fact(n: Nat) -> @(n === n); logic fn wrong(n: Nat) -> @(n === n + 1) { Self::fact(n) } }",
    );
    assert!(
        diagnostics.contains("does not have the required type"),
        "{diagnostics}"
    );
}

#[test]
fn a_source_witness_cannot_be_forged_in_serialized_core() {
    let (mut core, diagnostics) = elaborate(LOGICAL_TRAIT);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    core.program.generics.impls[0].logical_witness = Some(Term::Nat { value: "42".into() });
    assert!(proverb_core::check_program(&core.program).is_err());
}

#[test]
fn two_trait_witness_parameters_keep_their_own_positions() {
    let source = "trait First { logic fn first(n: Nat) -> @(n === n); }
trait Second { logic fn second(n: Nat) -> @(n <= n); }
struct S {}
impl First for S { logic fn first(n: Nat) -> @(n === n) { _ } }
impl Second for S { logic fn second(n: Nat) -> @(n <= n) { _ } }
logic fn helper<A: First, B: Second>(n: Nat) -> @(n <= n) { B::second(n) }
logic fn call(n: Nat) -> @(n <= n) { helper<S,S>(n) }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn changing_a_logical_impl_signature_does_not_change_the_trait_contract() {
    let (_, diagnostics) = elaborate(
        "trait Law { logic fn law(n: Nat) -> @(n === n + 1); } struct S {} impl Law for S { logic fn law(n: Nat) -> @(n === n) { _ } }",
    );
    assert!(
        diagnostics.contains("signature does not match"),
        "{diagnostics}"
    );
}

#[test]
fn bodyless_logical_definitions_are_never_silently_admitted() {
    let (core, diagnostics) = elaborate("logic fn assumed(n: Nat) -> @(n === n + 1);");
    assert!(
        diagnostics.contains("bodyless logical declaration"),
        "{diagnostics}"
    );
    assert!(core.program.logical_definitions.is_empty());
}

#[test]
fn evidence_only_type_arguments_still_require_discard() {
    let source = "trait Truth { logic fn law(n: Nat) -> @(n === n); }
#[derive(!Discard)] struct S {}
impl Truth for S { logic fn law(n: Nat) -> @(n === n) { _ } }
logic fn check<T: Truth>(n: Nat) -> @(n === n) { T::law(n) }
logic fn concrete(n: Nat) -> @(n === n) { check<S>(n) }";
    let (_, diagnostics) = elaborate(source);
    assert!(
        diagnostics.contains("does not satisfy `Discard`"),
        "{diagnostics}"
    );
}

#[test]
fn logical_member_type_indices_are_not_ignored() {
    let source = "trait HasType { logic fn member() -> Prop; }
logic fn wrong<T: HasType>() -> T::member(7) { _ }";
    let (_, diagnostics) = elaborate(source);
    assert!(
        diagnostics.contains("indexed logical call"),
        "{diagnostics}"
    );
}

#[test]
fn trait_logic_bodies_are_opaque_even_in_their_implementation_file() {
    let source = "trait Value { logic fn value() -> Nat; } struct S {} impl Value for S { logic fn value() -> Nat { 7 } } logic fn leak() -> @(S::value() === 7) { _ }";
    let (_, diagnostics) = elaborate(source);
    assert!(diagnostics.contains("cannot prove"), "{diagnostics}");
}

#[test]
fn default_logic_bodies_are_opaque_even_when_the_receiver_is_known() {
    let source = "trait Value { logic fn value() -> Nat { 7 } } struct S {} impl Value for S {} logic fn leak() -> @(S::value() === 7) { _ }";
    let (_, diagnostics) = elaborate(source);
    assert!(diagnostics.contains("cannot prove"), "{diagnostics}");
}

#[test]
fn defaults_reuse_their_checked_proof_across_file_opacity() {
    let source = "// file: library/definitions.prvb
logic fn id(n: Nat) -> Nat { n }
logic fn refl(n: Nat) -> @(n === n) { _ }
pub trait Truth { logic fn law(n: Nat) -> @(n === n) { rewrite id(n) => (n) using prove!(id(n) === unfold!(id(n))); refl(id(n)) } }
// file: library/client.prvb
struct S {}
impl Truth for S {}
logic fn client(n: Nat) -> @(n === n) { S::law(n) }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn logical_lookup_cannot_reach_a_private_trait_through_its_public_receiver() {
    let source = "// file: library/definitions.prvb
trait Hidden { logic fn secret() -> Nat; }
pub struct S {}
impl Hidden for S { logic fn secret() -> Nat { 7 } }
// file: library/client.prvb
logic fn leak() -> Nat { S::secret() }";
    let (_, diagnostics) = elaborate(source);
    assert!(diagnostics.contains("not visible here"), "{diagnostics}");
}

#[test]
fn runtime_and_logical_overrides_must_agree_with_the_declaration() {
    for source in [
        "trait Value { logic fn value() -> Nat; } struct S {} impl Value for S { fn value() -> u32 { 7 } }",
        "trait Value { fn value() -> u32 { 7 } } struct S {} impl Value for S { logic fn value() -> Nat { 8 } }",
    ] {
        let (_, diagnostics) = elaborate(source);
        assert!(
            diagnostics.contains("preserve whether this method is logical"),
            "{diagnostics}"
        );
    }
}

#[test]
fn a_logical_context_cannot_remove_runtime_candidates() {
    let source = "trait A { logic fn value() -> Nat; } trait B { fn value() -> u32; } struct S {} impl A for S { logic fn value() -> Nat { 7 } } impl B for S { fn value() -> u32 { 8 } } logic fn leak() -> Nat { S::value() }";
    let (_, diagnostics) = elaborate(source);
    assert!(
        diagnostics.contains("methods named `value`"),
        "{diagnostics}"
    );
    let source = source.replace("S::value()", "<S as A>::value()");
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn a_logical_context_cannot_remove_ordinary_own_candidates() {
    let source = "trait A { logic fn value() -> Nat; } struct S {} impl A for S { logic fn value() -> Nat { 7 } } impl S { fn value() -> u32 { 8 } } logic fn leak() -> Nat { S::value() }";
    let (_, diagnostics) = elaborate(source);
    assert!(
        diagnostics.contains("methods named `value`"),
        "{diagnostics}"
    );
}

#[test]
fn logical_trait_signatures_are_structural_not_just_provably_equivalent() {
    let (_, diagnostics) = elaborate(
        "trait Law { logic fn law(n: Nat) -> @(n === n); } struct S {} impl Law for S { logic fn law(n: Nat) -> @(n === n + 0) { _ } }",
    );
    assert!(
        diagnostics.contains("signature does not match"),
        "{diagnostics}"
    );
}

#[test]
fn a_default_dependency_uses_resolved_self_not_a_name_substring() {
    for call in ["helper<Selfish>(n)", "<Selfish as Other>::law(n)"] {
        let source = format!(
            "trait Other {{ logic fn law(n: Nat) -> @(n === n); }} struct Selfish {{}} impl Other for Selfish {{ logic fn law(n: Nat) -> @(n === n) {{ _ }} }} logic fn helper<T: Other>(n: Nat) -> @(n === n) {{ T::law(n) }} trait Truth {{ logic fn law(n: Nat) -> @(n === n) {{ {call} }} }} struct S {{}} impl Truth for S {{}}"
        );
        let (core, diagnostics) = elaborate(&source);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }
}

#[test]
fn a_qualified_logical_call_does_not_drop_trait_indices() {
    let source = LOGICAL_TRAIT.replace("check<S>(n)", "<S as Truth(7)>::law(n)");
    let (_, diagnostics) = elaborate(&source);
    assert!(
        diagnostics.contains("arguments on this logical member"),
        "{diagnostics}"
    );
}

#[test]
fn concrete_self_uses_all_visible_candidates_and_can_qualify_another_trait() {
    let source = "trait A { logic fn value() -> Nat; logic fn choose() -> Nat; } trait B { logic fn value() -> Nat; } struct S {} impl A for S { logic fn value() -> Nat { 7 } logic fn choose() -> Nat { Self::value() } } impl B for S { logic fn value() -> Nat { 8 } }";
    let (_, diagnostics) = elaborate(source);
    assert!(
        diagnostics.contains("methods named `value`"),
        "{diagnostics}"
    );
    let source = source.replace("Self::value()", "<Self as B>::value()");
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn a_required_logical_member_without_a_default_is_reported() {
    let (_, diagnostics) = elaborate(
        "trait Truth { logic fn earlier_default() -> Nat { 1 } logic fn law() -> Nat; } struct S {} impl Truth for S {}",
    );
    assert!(
        diagnostics.contains("does not provide required logical method"),
        "{diagnostics}"
    );
}

#[test]
fn explicit_optional_discard_allows_evidence_for_linear_types_without_a_value() {
    let source = "trait Truth { logic fn law(n: Nat) -> @(n === n); } #[derive(!Discard)] struct S {} impl Truth for S { logic fn law(n: Nat) -> @(n === n) { _ } } logic fn check<T: ?Discard + Truth>(n: Nat) -> @(n === n) { T::law(n) } logic fn concrete(n: Nat) -> @(n === n) { check<S>(n) }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn generic_runtime_contracts_use_abstract_models() {
    let source = "use std::logical::ModelOf; logic fn same<A: Logical + Copy>(a: A, b: A) -> Prop { a === b } fn identity<T: ?Discard>(x: T) -> (r: T) gives(@(same<ModelOf<T>>(r, x))) { rewrite same<ModelOf<T>>(x,x) => (x === x) using prove!(same<ModelOf<T>>(x,x) === unfold!(same<ModelOf<T>>(x,x))); x } fn main() -> u32 { identity<u32>(42) }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    assert!(
        core.program
            .generics
            .functions
            .iter()
            .any(|f| f.definition.typed_postcondition.is_some())
    );
    let specialized = proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();
    proverb_core::check_program(specialized.program()).unwrap();
}

#[test]
fn generic_model_binders_survive_branches_and_multiple_parameters() {
    let (core, diagnostics) = elaborate(include_str!("generic-proofs.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}
#[test]
fn a_generic_contract_cannot_reuse_a_certificate_for_another_input() {
    let source = "use std::logical::ModelOf; logic fn same<A: Logical + Copy>(a: A, b: A) -> Prop { a === b } fn wrong<T>(a: T, b: T) -> (r: T) gives(@(same<ModelOf<T>>(r, a))) { b }";
    let (core, diagnostics) = elaborate(source);
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(
        core.diags[0].1.code,
        proverb_elab::codes::PROOF_NOT_FOUND,
        "{diagnostics}"
    );
}

#[test]
fn generic_certificates_do_not_interchange_model_parameters() {
    let (mut core, diagnostics) = elaborate(include_str!("generic-proofs.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let second = core
        .program
        .generics
        .functions
        .iter_mut()
        .find(|f| f.definition.name.ends_with("second"))
        .unwrap();
    second
        .definition
        .typed_postcondition
        .as_mut()
        .unwrap()
        .models
        .swap(0, 1);
    assert!(proverb_core::check_program(&core.program).is_err());
}

const MODEL_TRAIT: &str = "use std::logical::ModelOf;
trait ModelIdentity {
    logic fn identity(value: ModelOf<Self>) -> ModelOf<Self>;
    logic fn forward(value: ModelOf<Self>) -> ModelOf<Self> { Self::identity(value) }
}
impl ModelIdentity for u32 { logic fn identity(value: Nat) -> Nat { value } }
impl ModelIdentity for bool { logic fn identity(value: bool) -> bool { value } }
logic fn helper<T: ModelIdentity>(value: ModelOf<T>) -> ModelOf<T> { T::forward(value) }
logic fn natural(value: Nat) -> Nat { helper<u32>(value) }
logic fn boolean(value: bool) -> bool { helper<bool>(value) }";

#[test]
fn logical_trait_models_reach_source_helpers_and_defaults() {
    let (core, diagnostics) = elaborate(MODEL_TRAIT);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    assert!(
        core.program
            .generics
            .traits
            .iter()
            .any(|t| t.logical_models == ["Self"])
    );
}

const DEPENDENT_TRAIT: &str = "use std::logical::ModelOf;
trait Relation {
    logic fn keep(a: ModelOf<Self>, proof: @(Self::rel(a,a))) -> @(Self::rel(a,a));
    logic fn rel(a: ModelOf<Self>, b: ModelOf<Self>) -> Prop;
    logic fn again(a: ModelOf<Self>, proof: @(Self::rel(a,a))) -> @(Self::rel(a,a)) { Self::keep(a,proof) }
}
impl Relation for u32 {
    logic fn rel(a: Nat, b: Nat) -> Prop { a === b }
    logic fn keep(a: Nat, proof: @(Self::rel(a,a))) -> @(Self::rel(a,a)) { proof }
}
logic fn helper<T: Relation>(a: ModelOf<T>, proof: @(T::rel(a,a))) -> @(T::rel(a,a)) { T::again(a,proof) }
logic fn concrete(a: Nat, proof: @(u32::rel(a,a))) -> @(u32::rel(a,a)) { helper<u32>(a,proof) }";

#[test]
fn dependent_logical_signatures_are_checked_in_dependency_order() {
    let (core, diagnostics) = elaborate(DEPENDENT_TRAIT);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn a_model_family_call_cannot_interchange_bool_and_nat() {
    let (_, diagnostics) =
        elaborate(&MODEL_TRAIT.replace("helper<bool>(value)", "helper<u32>(value)"));
    // the type checker knows `ModelOf<u32>` is `Nat` and rejects it first
    assert!(
        diagnostics.contains("expected `Nat`, found `bool`"),
        "{diagnostics}"
    );
}

#[test]
fn a_dependent_law_cannot_return_a_fact_about_a_different_operation() {
    let source = DEPENDENT_TRAIT.replace("{ proof }", "{ _ }");
    let (_, diagnostics) = elaborate(&source);
    // Its matching premise remains enough; opacity does not hide signatures.
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let source = DEPENDENT_TRAIT.replace("proof: @(Self::rel(a,a))", "proof: @(a === a)");
    let (_, diagnostics) = elaborate(&source);
    assert!(
        diagnostics.contains("does not have the required type"),
        "{diagnostics}"
    );
}

#[test]
fn sharing_nat_models_does_not_share_logical_implementation_identity() {
    let source = DEPENDENT_TRAIT.replace("logic fn helper<T", "impl Relation for u64 { logic fn rel(a: Nat,b: Nat) -> Prop { a === b } logic fn keep(a: Nat,proof: @(Self::rel(a,a))) -> @(Self::rel(a,a)) { proof } }\nlogic fn helper<T");
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let (_, diagnostics) =
        elaborate(&source.replace("helper<u32>(a,proof)", "helper<u64>(a,proof)"));
    assert!(
        diagnostics.contains("does not have the required type"),
        "{diagnostics}"
    );
}

#[test]
fn closed_and_model_dependent_evidence_keep_their_binder_order() {
    let source = format!(
        "{MODEL_TRAIT}\ntrait Truth {{ logic fn law() -> @(0 === 0); }} impl Truth for u32 {{ logic fn law() -> @(0 === 0) {{ _ }} }}\nlogic fn mixed<T: Truth + ModelIdentity>(value: ModelOf<T>) -> ModelOf<T> {{ T::identity(value) }}\nlogic fn mix(value: Nat) -> Nat {{ mixed<u32>(value) }}"
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn a_concrete_model_in_a_trait_does_not_require_the_receivers_model() {
    let source = "use std::logical::ModelOf; trait Identity { logic fn identity(value: ModelOf<u32>) -> Nat; } struct S {} impl Identity for S { logic fn identity(value: Nat) -> Nat { value } } logic fn concrete(n: Nat) -> Nat { S::identity(n) }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    assert!(
        core.program
            .generics
            .traits
            .iter()
            .all(|t| t.logical_models.is_empty())
    );
}

#[test]
fn interleaved_models_and_witnesses_preserve_two_receivers() {
    let source = format!(
        "{DEPENDENT_TRAIT}\nimpl Relation for u64 {{ logic fn rel(a: Nat,b: Nat) -> Prop {{ a === b }} logic fn keep(a: Nat,proof: @(Self::rel(a,a))) -> @(Self::rel(a,a)) {{ proof }} }}\nlogic fn pair<T: Relation,U: Relation>(a: ModelOf<T>,b: ModelOf<U>,p: @(T::rel(a,a)),q: @(U::rel(b,b))) -> @(U::rel(b,b)) {{ U::again(b,q) }}\nlogic fn call(a: Nat,b: Nat,p: @(u32::rel(a,a)),q: @(u64::rel(b,b))) -> @(u64::rel(b,b)) {{ pair<u32,u64>(a,b,p,q) }}"
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for wrong in [
        source.replace("U::again(b,q)", "T::again(a,p)"),
        source.replace("pair<u32,u64>(a,b,p,q)", "pair<u32,u64>(a,b,q,p)"),
    ] {
        let (_, diagnostics) = elaborate(&wrong);
        assert!(
            diagnostics.contains("does not have the required type"),
            "{diagnostics}"
        );
    }
}

#[test]
fn a_generic_runtime_body_proves_its_guarantee_from_a_declared_trait_law() {
    let source = include_str!("generic-trait-certificates.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let function = core
        .program
        .generics
        .functions
        .iter()
        .find(|f| f.definition.name.ends_with("identity"))
        .unwrap();
    assert_eq!(
        function
            .definition
            .typed_postcondition
            .as_ref()
            .unwrap()
            .evidence
            .len(),
        1
    );
    let (_, diagnostics) =
        elaborate(&source.replace("logic fn refl(a: ModelOf<Self>) -> @(Self::rel(a,a));", ""));
    assert!(diagnostics.contains("cannot establish"), "{diagnostics}");
}

#[test]
fn source_runtime_member_contracts_use_the_declared_predicate() {
    let source = include_str!("generic-member-certificates.prvb");
    for source in [
        source.to_owned(),
        source.replace(
            "fn identity(x: u32) -> (r: u32) gives(@(same<Nat>(x,r))) { rewrite same<Nat>(x,x) => (x === x) using prove!(same<Nat>(x,x) === unfold!(same<Nat>(x,x))); x }",
            "fn identity(renamed: u32) -> (r: u32) gives(@(same<Nat>(renamed,r))) { rewrite same<Nat>(renamed,renamed) => (renamed === renamed) using prove!(same<Nat>(renamed,renamed) === unfold!(same<Nat>(renamed,renamed))); renamed }",
        ),
    ] {
        let (core, diagnostics) = elaborate(&source);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }
}

#[test]
fn runtime_member_contracts_preserve_their_own_logical_declarations() {
    let source = include_str!("generic-own-operation-contracts.prvb");
    for source in [
        source.to_owned(),
        include_str!("own-operation-dependent.prvb").to_owned(),
        source
            .replace(
                "trait Identity {",
                "trait Identity { logic fn refl(a: ModelOf<Self>) -> @(a === a);",
            )
            .replace(
                "impl Identity for u32 {",
                "impl Identity for u32 { logic fn refl(a: ModelOf<Self>) -> @(a === a) { _ }",
            ),
        source
            .replace("fn identity(x: u32)", "fn identity(renamed: u32)")
            .replace(
                "gives(@(Self::same(x,r))) {",
                "gives(@(Self::same(renamed,r))) {",
            )
            .replace("Self::same(x,x)", "Self::same(renamed,renamed)")
            .replace("(x === x)", "(renamed === renamed)")
            .replace("        x\n", "        renamed\n"),
    ] {
        let (core, diagnostics) = elaborate(&source);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }
}

#[test]
fn own_member_contract_matching_does_not_unfold_or_compute() {
    let source = include_str!("generic-own-operation-contracts.prvb")
        .split("fn forward")
        .next()
        .unwrap();
    let different_helper = source
        .replace("gives(@(Self::same(x,r))) {", "gives(@(other(x,r))) {")
        .replace("Self::same(x,x)", "other(x,x)");
    let different_helper =
        format!("{different_helper}\nlogic fn other(a: Nat,b: Nat) -> Prop {{ a === b }}");
    let arithmetic = source
        .replace("Self::same(x,r)", "Self::same(x,r) && 1+2 === 3")
        .replace("&& 1+2 === 3)) {", "&& 2+1 === 3)) {");
    for rejected in [
        different_helper,
        arithmetic,
        include_str!("own-operation-mismatch.prvb").to_owned(),
    ] {
        let (_, diagnostics) = elaborate(&rejected);
        assert!(
            diagnostics.contains("the guarantee does not match the trait declaration"),
            "{diagnostics}"
        );
        assert!(!diagnostics.contains("P0900"), "{diagnostics}");
    }
}

#[test]
fn source_member_guarantees_require_structure_not_equivalence() {
    let source = include_str!("generic-member-certificates.prvb");
    for guarantee in [
        "same<Nat>(x,x)",
        "same<Nat>(x,r) && 0 === 0",
        "other<Nat>(x,r)",
    ] {
        let source = format!(
            "{}\nlogic fn other<A: Logical + Copy>(a: A,b: A) -> Prop {{ a === b }}",
            source.replace("same<Nat>(x,r)", guarantee).replace(
                "rewrite same<Nat>(x,x) => (x === x) using prove!(same<Nat>(x,x) === unfold!(same<Nat>(x,x)));",
                if guarantee.starts_with("other") {
                    "rewrite other<Nat>(x,x) => (x === x) using prove!(other<Nat>(x,x) === unfold!(other<Nat>(x,x)));"
                } else {
                    "rewrite same<Nat>(x,x) => (x === x) using prove!(same<Nat>(x,x) === unfold!(same<Nat>(x,x)));"
                }
            )
        );
        let (_, diagnostics) = elaborate(&source);
        assert!(
            diagnostics.contains("the guarantee does not match the trait declaration"),
            "{diagnostics}"
        );
    }
}

#[test]
fn a_source_typed_trait_default_proves_the_declared_predicate() {
    let source = include_str!("generic-member-certificates.prvb");
    let source = source
        .replace(
            "gives(@(same<ModelOf<Self>>(x,r)));",
            "gives(@(same<ModelOf<Self>>(x,r))) { rewrite same<ModelOf<Self>>(x,x) => (x === x) using prove!(same<ModelOf<Self>>(x,x) === unfold!(same<ModelOf<Self>>(x,x))); x }",
        )
        .replace(
            "fn identity(x: u32) -> (r: u32) gives(@(same<Nat>(x,r))) { rewrite same<Nat>(x,x) => (x === x) using prove!(same<Nat>(x,x) === unfold!(same<Nat>(x,x))); x }",
            "",
        );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn source_member_contracts_preserve_entry_boundaries_and_operators() {
    let prefix = "use std::logical::ModelOf; logic fn same<A: Logical + Copy>(a: A,b: A) -> Prop { a === b }";
    for (declared, implemented) in [
        (
            "gives(@(same<ModelOf<Self>>(x,r)), @(same<ModelOf<Self>>(x,r)))",
            "gives(@(same<Nat>(x,r) && same<Nat>(x,r)))",
        ),
        (
            "gives(@(same<ModelOf<Self>>(x,r) && x === r))",
            "gives(@(same<Nat>(x,r) && x == r))",
        ),
        ("gives(@(same<ModelOf<Self>>(x,r)))", ""),
    ] {
        let source = format!(
            "{prefix} trait Identity {{ fn identity(x: Self) -> (r: Self) {declared}; }} impl Identity for u32 {{ fn identity(x: u32) -> (r: u32) {implemented} {{ x }} }}"
        );
        let (_, diagnostics) = elaborate(&source);
        assert!(
            diagnostics.contains("the guarantee does not match the trait declaration"),
            "{diagnostics}"
        );
        assert!(!diagnostics.contains("P0900"), "{diagnostics}");
    }
}

#[test]
fn a_runtime_trait_predicate_uses_its_declared_logical_witness() {
    let source = "use std::logical::ModelOf; trait R { logic fn rel(a: ModelOf<Self>,b: ModelOf<Self>) -> Prop; fn id(x: Self) -> (r: Self) gives(@(Self::rel(x,r))); }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn generic_max_uses_checked_comparison_and_reflexivity() {
    let source = include_str!("generic-max.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for rejected in [
        source.replace("{ b } else { a }", "{ a } else { b }"),
        source.replace("if a { b } else { true }", "if a { true } else { b }"),
        source.replace("r === true ==> Self::below(a,b)", "r === true ==> Self::below(a,a)"),
        source.replace("logic fn refl(a: ModelOf<Self>) -> @(Self::below(a,a));", "")
            .replace("    logic fn refl(a: ModelOf<Self>) -> @(Self::below(a,a)) {\n        rewrite Self::below(a,a) => (a === true ==> a === true) using prove!(Self::below(a,a) === unfold!(Self::below(a,a)));\n        _\n    }\n", ""),
    ] {
        assert_ne!(rejected, source);
        let (core, diagnostics) = elaborate(&rejected);
        assert!(core.diags.iter().any(|(_, d)| d.code == proverb_elab::codes::PROOF_NOT_FOUND), "{diagnostics}");
        assert!(!diagnostics.contains("P0900"), "{diagnostics}");
    }
}

#[test]
fn implication_and_branch_facts_produce_checked_proofs() {
    let (core, diagnostics) = elaborate(include_str!("fact-proofs.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for source in [
        "logic fn missing(p: Prop,q: Prop,h: @(p ==> q)) -> @q { _ }",
        "logic fn compatible(b: bool,t: @(b === true),f: @(b === true)) -> @False { _ }",
        "logic fn different(a: bool,b: bool,t: @(a === true),f: @(b === false)) -> @False { _ }",
        "logic fn same_constructor(h: @(true === true)) -> @False { _ }",
        "logic fn missing_premise(p: Prop,q: Prop,h: @(p ==> q ==> False),hp: @p) -> @False { _ }",
        "logic fn no_instantiation(n: Nat,h: Nat -> @False) -> @False { _ }",
    ] {
        let (core, diagnostics) = elaborate(&format!("use std::logical::False; {source}"));
        assert_eq!(core.diags.len(), 1, "{diagnostics}");
        assert_eq!(
            core.diags[0].1.code,
            proverb_elab::codes::PROOF_NOT_FOUND,
            "{diagnostics}"
        );
    }
}

#[test]
fn irrelevant_implications_do_not_establish_a_missing_proposition() {
    let mut parameters = vec!["q: Prop".to_owned()];
    parameters.extend((0..48).map(|i| format!("p{i}: Prop")));
    parameters.extend((0..48).map(|i| format!("h{i}: @(p{i} ==> p{i})")));
    let source = format!("logic fn missing({}) -> @q {{ _ }}", parameters.join(","));
    let (core, diagnostics) = elaborate(&source);
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(
        core.diags[0].1.code,
        proverb_elab::codes::PROOF_NOT_FOUND,
        "{diagnostics}"
    );
}

#[test]
fn typed_receiver_contracts_capture_self_and_follow_method_dispatch() {
    let source = include_str!("generic-max-method.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let (core, diagnostics) =
        elaborate(&source.replace("if self { b } else { true }", "if self { true } else { b }"));
    assert!(
        core.diags
            .iter()
            .any(|(_, d)| d.code == proverb_elab::codes::PROOF_NOT_FOUND),
        "{diagnostics}"
    );
    let source = include_str!("generic-member-certificates.prvb")
        .split("fn forward")
        .next()
        .unwrap()
        .replace("fn identity(x: Self)", "fn identity(self)")
        .replace("fn identity(x: u32)", "fn identity(self)")
        .replace("(x,r)", "(self,r)")
        .replace("(x,x)", "(self,self)")
        .replace("(x === x)", "(self === self)")
        .replace("; x }", "; self }");
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let (core, diagnostics) = elaborate(&source.replace("; self }", "; 0 }"));
    assert!(
        core.diags
            .iter()
            .any(|(_, d)| d.code == proverb_elab::codes::PROOF_NOT_FOUND),
        "{diagnostics}"
    );
}

#[test]
fn unfolding_equations_use_ordinary_proof_values_and_equality_lemmas() {
    let (core, diagnostics) = elaborate(include_str!("unfold-equations.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn proof_bodies_get_equations_for_aliases_and_deferred_members() {
    let source = r#"
// file: example/definitions.prvb
pub logic fn opened(n: Nat) -> @(n === n) { _ }
logic fn unused_proof(n: Nat) -> @(n === n) { _ }

// file: example/uses.prvb
use example::opened as aliased;

logic fn alias_proof(n: Nat) -> @(n === n) {
    let evidence = prove!(aliased(n) === unfold!(aliased(n)));
    aliased(n)
}

struct State {}
trait Claims {
    logic fn member(n: Nat) -> @(n === n);
}
impl Claims for State {
    logic fn member(n: Nat) -> @(n === n) { _ }
}
impl State {
    logic fn member_proof(n: Nat) -> @(n === n) {
        let evidence = prove!(<State as Claims>::member(n) === unfold!(<State as Claims>::member(n)));
        <State as Claims>::member(n)
    }
}

fn main() -> u32 { 42 }
"#;
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let definitions = &core.program.logical_definitions;
    for opened in ["opened", "member"] {
        assert!(definitions.iter().any(|definition| {
            definition.name.starts_with("$unfold equation ") && definition.name.ends_with(opened)
        }));
    }
    assert!(definitions.iter().any(|definition| {
        definition.name.ends_with("unused_proof")
            && definition.opaque_body
            && !definition.name.starts_with("$unfold")
    }));
    assert!(!definitions.iter().any(|definition| {
        definition.name.starts_with("$unfold") && definition.name.contains("unused_proof")
    }));
}

#[test]
fn equation_values_do_not_assert_their_propositions_or_open_calls_implicitly() {
    for body in [
        "let h = prove!(relation(n) === unfold!(relation(n))); _",
        "prove!(relation(n) === unfold!(relation(n))); _",
        "prove!(relation(n) === unfold!(relation(n)))",
    ] {
        let source = format!(
            "logic fn relation(n: Nat) -> Prop {{ n === n }} logic fn bad(n: Nat) -> @(relation(n)) {{ {body} }}"
        );
        let (core, diagnostics) = elaborate(&source);
        assert_eq!(core.diags.len(), 1, "{diagnostics}");
        assert!(
            matches!(
                core.diags[0].1.code,
                proverb_elab::codes::PROOF_NOT_FOUND | proverb_types::codes::MISMATCH
            ),
            "{diagnostics}"
        );
    }
}

#[test]
fn an_equation_cannot_be_reused_for_a_different_rewrite_or_wrong_substitution() {
    for body in [
        "rewrite next(n) => n + 2 using prove!(next(n) === unfold!(next(n))); _",
        "rewrite next(n) => n + 1 using prove!(next(0) === unfold!(next(0))); _",
        "subst(prove!(next(n) === unfold!(next(n))), |value: Nat| value === 0, prove(n === n))",
        "trans(prove!(next(n) === unfold!(next(n))), prove!(next(n) === unfold!(next(n))))",
        "rewrite n => n + 1 using prove!(next(n) === unfold!(next(n))); _",
    ] {
        let source = format!(
            "use std::logical::{{subst,trans}}; logic fn next(n: Nat) -> Nat {{ n + 1 }} logic fn bad(n: Nat) -> @(next(n) === n + 1) {{ {body} }}"
        );
        let (core, diagnostics) = elaborate(&source);
        assert_eq!(core.diags.len(), 1, "{diagnostics}");
    }
}

#[test]
fn runtime_entry_proofs_can_bind_and_pass_unfolding_equations() {
    let source = "logic fn model(n: Nat) -> Nat { n } fn keep(n: u32) -> (r: u32) gives(@(r === model(n))) { let h = prove!(model(n) === unfold!(model(n))); rewrite model(n) => n using h; n }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn unfolding_uses_source_arity_when_the_result_is_a_function() {
    let source = "logic fn constant(n: Nat) -> Nat -> Nat { |x: Nat| n } logic fn law(n: Nat) -> @(constant(n) === (|x: Nat| n)) { prove!(constant(n) === unfold!(constant(n))) }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn explicit_rewrites_compare_after_ordinary_evaluation() {
    let source = "logic fn identity(n: Nat) -> Nat { n } logic fn law() -> @(identity(1) === 1) { rewrite identity(0 + 1) => 1 using prove!(identity(0 + 1) === unfold!(identity(0 + 1))); _ }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn prove_statements_retain_their_checked_fact_without_unfolding_anything_else() {
    let source = "use std::logical::{sym,subst}; logic fn relation(n: Nat) -> Prop { n === n } logic fn law(n: Nat) -> @(relation(n)) { prove(relation(n)) by subst(sym(prove!(relation(n) === unfold!(relation(n)))), |p: Prop| p, prove(n === n)); _ }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn rewriting_retains_compact_names_through_repeated_helper_calls() {
    let mut sizes = Vec::new();
    for depth in [4, 8] {
        let mut source = "logic fn f0(n: Nat) -> Nat { n }\n".to_owned();
        for i in 1..=depth {
            source += &format!(
                "logic fn f{i}(n: Nat) -> Nat {{ f{}(n) + f{}(n) }}\n",
                i - 1,
                i - 1
            );
        }
        source += &format!(
            "logic fn law(n: Nat) -> @(f{depth}(n) === f{}(n) + f{}(n)) {{ rewrite f{depth}(n) => f{}(n) + f{}(n) using prove!(f{depth}(n) === unfold!(f{depth}(n))); _ }}",
            depth - 1,
            depth - 1,
            depth - 1,
            depth - 1
        );
        let (core, diagnostics) = elaborate(&source);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
        sizes.push(
            serde_json::to_vec(&core.program.logical_definitions)
                .unwrap()
                .len(),
        );
    }
    assert!(
        sizes[1] < 3 * sizes[0],
        "equation certificates expanded a helper chain: {sizes:?}"
    );
}

#[test]
fn recursive_runtime_contracts_are_declared_before_body_certificates() {
    let source = include_str!("generic-recursive-contracts.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for rejected in [
        source.replace("recurse<T>(false,x,y)", "recurse<T>(false,y,x)"),
        source.replace("else { x }", "else { y }"),
    ] {
        let (core, diagnostics) = elaborate(&rejected);
        assert_eq!(core.diags.len(), 1, "{diagnostics}");
        assert_eq!(
            core.diags[0].1.code,
            proverb_elab::codes::PROOF_NOT_FOUND,
            "{diagnostics}"
        );
        assert!(core.program.logical_definitions.is_empty());
    }
}

#[test]
fn a_runtime_predicate_does_not_certify_an_unused_body() {
    let source = include_str!("generic-recursive-contracts.prvb");
    let rejected = source.replace("else { x }", "else { y }").replace(
        "fn main() -> u32 { recurse<u32>(true,42,7) }",
        "fn main() -> u32 { 42 }",
    );
    let (core, diagnostics) = elaborate(&rejected);
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(
        core.diags[0].1.code,
        proverb_elab::codes::PROOF_NOT_FOUND,
        "{diagnostics}"
    );
}

#[test]
fn required_mutable_member_accepts_a_typed_guarantee() {
    let source = "logic fn same(a: Nat,b: Nat) -> Prop { a === b } trait Mutate { fn change(&mut self,x: u32) -> (r: u32) gives(@(same(x,r))); }";
    let (core, diagnostics) = elaborate(source);
    assert!(core.diags.is_empty(), "{diagnostics}");
    let member = &core.program.generics.traits[0].members[0].definition;
    assert!(member.typed_postcondition.is_some());
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn mutual_runtime_contracts_check_both_bodies_across_files() {
    let source = include_str!("generic-mutual-contracts.prvb");
    let split = source
        .replace(
            "use std::logical::ModelOf;",
            "// file: library/shared.prvb\nuse std::logical::ModelOf;",
        )
        .replace("logic fn same", "pub logic fn same")
        .replace(
            "fn recurse",
            "// file: library/first.prvb\nuse std::logical::ModelOf;\npub fn recurse",
        )
        .replace(
            "fn second",
            "// file: library/second.prvb\nuse std::logical::ModelOf;\npub fn second",
        );
    for source in [source, split.as_str()] {
        let (core, diagnostics) = elaborate(source);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
        let (core, diagnostics) =
            elaborate(&source.replace("recurse<T>(false,x,y)", "recurse<T>(false,y,x)"));
        assert_eq!(core.diags.len(), 1, "{diagnostics}");
        assert_eq!(
            core.diags[0].1.code,
            proverb_elab::codes::PROOF_NOT_FOUND,
            "{diagnostics}"
        );
    }
}

#[test]
fn recursive_trait_default_uses_the_declared_contract() {
    let (core, diagnostics) = elaborate(include_str!("generic-recursive-member.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn inherited_logical_cycle_reports_the_original_declaration_file() {
    let source = "// file: library/main.prvb\nstruct S {}\nimpl Bad for S {}\n// file: library/trait.prvb\n// declaration belongs to this file\npub trait Bad { logic fn bad(n: Nat) -> @(n === n + 1) { Self::bad(n) } }";
    let (core, diagnostics) = elaborate(source);
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert!(diagnostics.contains("trait.prvb:2:"), "{diagnostics}");
    assert!(
        diagnostics.contains("calls itself without smaller arguments"),
        "{diagnostics}"
    );
}

#[test]
fn integer_max_uses_the_primitive_comparison_certificate() {
    let source = include_str!("generic-max-u32.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for rejected in [
        source.replace(
            "using prove!(Self::below(b,a) === unfold!(Self::below(b,a)));\n        a <= b",
            "using prove!(Self::below(b,a) === unfold!(Self::below(b,a)));\n        b <= a",
        ),
        source.replace(" { b } else { a }", " { a } else { b }"),
    ] {
        assert_ne!(rejected, source);
        let (core, diagnostics) = elaborate(&rejected);
        assert_eq!(core.diags.len(), 1, "{diagnostics}");
        assert_eq!(
            core.diags[0].1.code,
            proverb_elab::codes::PROOF_NOT_FOUND,
            "{diagnostics}"
        );
    }
}

#[test]
fn logical_equivalence_is_builtin_only_for_its_scalar_carriers() {
    for carrier in ["Int", "Nat", "bool"] {
        let source = format!(
            "use std::logical::False;
            logic fn same(a:{carrier},b:{carrier},h:@(a == b))->@(a === b) {{ h }}
            logic fn distinct(a:{carrier},b:{carrier},h:@(a != b))->@((a === b) ==> False) {{ h }}"
        );
        let (core, diagnostics) = elaborate(&source);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
        let (_, diagnostics) = elaborate(&source.replace("h:@(a != b)", "h:@(a == b)"));
        assert!(
            !diagnostics.is_empty(),
            "equality used as disequality on {carrier}"
        );
    }
    for op in ["==", "!="] {
        for source in [
            format!("logic fn bad<A:Logical + Copy>(x:A,y:A)->Prop {{ x {op} y }}"),
            format!(
                "use std::lifetime::Lifetime; logic fn bad(x:Lifetime,y:Lifetime)->Prop {{ x {op} y }}"
            ),
        ] {
            let (_, diagnostics) = elaborate(&source);
            assert!(
                diagnostics.contains("PartialEquiv"),
                "{source}: {diagnostics}"
            );
        }
    }
}

#[test]
fn enum_library_contracts_use_the_selected_tag_and_payload() {
    let source = include_str!("enum-library-contracts.prvb");
    let (out, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&out.program).unwrap();
    for bad in [
        source.replace(
            "match &x { Slot::Full(_) => true",
            "match &x { Slot::Full(_) => false",
        ),
        source.replace(
            "Slot::Full(v) => v, Slot::Empty => d",
            "Slot::Full(_) => d, Slot::Empty => d",
        ),
        source.replace("=> r === Slot<T>::Empty", "=> r !== Slot<T>::Empty"),
        source.replace(
            "needs(@(match x { Slot::Full(_) => true, Slot::Empty => false }))",
            "needs(@(match x { Slot::Full(_) => true, Slot::Empty => true }))",
        ),
        source.replace(
            "let one: Slot<u32> = Slot::Full(42)",
            "let one: Slot<u32> = Slot::Empty",
        ),
    ] {
        assert_ne!(bad, source);
        let (_, diagnostics) = elaborate(&bad);
        assert!(diagnostics.contains("P0312"), "{diagnostics}");
    }
}

#[test]
fn enum_tag_requirements_check_the_actual_and_forwarded_value() {
    let source = include_str!("match-tag-requirement.prvb");
    let (out, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&out.program).unwrap();
    for bad in [
        source.replace("Slot::Full(42)", "Slot::Empty"),
        source.replacen(
            "Full(_) => true, Slot::Empty => false",
            "Full(_) => false, Slot::Empty => true",
            1,
        ),
    ] {
        let (out, diagnostics) = elaborate(&bad);
        assert!(
            out.diags
                .iter()
                .any(|(_, d)| d.code == proverb_elab::codes::PROOF_NOT_FOUND),
            "accepted an unproved tag: {diagnostics}"
        );
    }
    // The correct premise is also in scope. The explicitly supplied witness
    // must itself prove the requested tag.
    let wrong = source.replace("false }) by h;", "false }) by prove(0 === 0);");
    assert_ne!(wrong, source);
    let (_, diagnostics) = elaborate(&wrong);
    assert!(diagnostics.contains("P0200"), "{diagnostics}");
}

#[test]
fn exact_disequality_uses_checked_negation_on_abstract_and_enum_values() {
    let source = include_str!("exact-disequality.prvb");
    let (out, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&out.program).unwrap();
    for bad in [
        source.replace("h:@(a !== b)", "h:@(a === b)"),
        source.replace("(!true) === false", "(!true) === true"),
        "logic fn bad(a:bool,n:Nat)->Prop { a !== n }".into(),
    ] {
        let (out, diagnostics) = elaborate(&bad);
        assert!(!out.diags.is_empty(), "accepted {bad}: {diagnostics}");
    }
}

#[test]
fn primitive_comparison_contracts_preserve_results_and_order() {
    let source = include_str!("primitive-comparison-contracts.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for rejected in [
        source.replace("    a == b\n}", "    a != b\n}"),
        source.replace("    a < b\n}", "    b < a\n}"),
        source.replace("-> @(a <= b) { _ }", "-> @(b <= a) { _ }"),
    ] {
        assert_ne!(rejected, source);
        let (core, diagnostics) = elaborate(&rejected);
        assert!(!core.diags.is_empty(), "{diagnostics}");
        assert!(
            core.diags
                .iter()
                .all(|(_, d)| d.code == proverb_elab::codes::PROOF_NOT_FOUND),
            "{diagnostics}"
        );
    }
}

#[test]
fn comparison_certificates_keep_only_the_actual_captured_result() {
    let all = include_str!("primitive-comparison-contracts.prvb");
    let source = &all[..all.find("fn different").unwrap()];
    for (body, accepted) in [
        (
            "let mut test = a == b; let old = test; test = a != b; old",
            true,
        ),
        ("let mut test = a == b; test = a != b; test", false),
    ] {
        let text = source.replace("    a == b\n}", &format!("    {body}\n}}"));
        assert_ne!(text, source);
        let (core, diagnostics) = elaborate(&text);
        if accepted {
            assert!(diagnostics.is_empty(), "{diagnostics}");
            proverb_core::check_program(&core.program).unwrap();
        } else {
            assert_eq!(core.diags.len(), 1, "{diagnostics}");
            assert_eq!(
                core.diags[0].1.code,
                proverb_elab::codes::PROOF_NOT_FOUND,
                "{diagnostics}"
            );
        }
    }
}

#[test]
fn unrelated_strict_order_facts_do_not_establish_an_arbitrary_proposition() {
    let mut parameters = vec!["q: Prop".to_string()];
    for i in 0..32 {
        parameters.push(format!("a{i}: Nat,b{i}: Nat,h{i}: @(a{i} < b{i})"));
    }
    let source = format!("logic fn missing({}) -> @q {{ _ }}", parameters.join(","));
    let (core, diagnostics) = elaborate(&source);
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(
        core.diags[0].1.code,
        proverb_elab::codes::PROOF_NOT_FOUND,
        "{diagnostics}"
    );
}

#[test]
fn natural_weakening_respects_rewrites_of_the_derived_proposition() {
    for source in [
        "logic fn test(a:Nat,b:Nat,p:Prop,h:@(a<b),e:@((a<=b)===p))->@p { rewrite (a<=b) => p using e; _ }",
        "logic fn test(a:Nat,b:Nat,p:Prop,q:Prop,h:@(q ==> a<b),hq:@q,e:@((a<=b)===p))->@p { rewrite (a<=b) => p using e; _ }",
    ] {
        let (core, diagnostics) = elaborate(source);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }
}

#[test]
fn generic_implementation_laws_use_declared_bound_evidence() {
    let (core, diagnostics) = elaborate(include_str!("generic-implementation-laws.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for source in [
        include_str!("generic-implementation-laws.prvb").replace("T::law(n)", "T::law(n + 1)"),
        include_str!("generic-implementation-laws.prvb").replace(
            "logic fn ok(n: Nat) -> Prop { T::ok(n) }",
            "logic fn ok(n: Nat) -> Prop { T::ok(n + 1) }",
        ),
    ] {
        let (core, diagnostics) = elaborate(&source);
        assert!(
            !core.diags.is_empty(),
            "a false generic implementation law was admitted: {diagnostics}"
        );
    }
}

#[test]
fn generic_implementation_defaults_and_aliases_keep_the_selected_witness() {
    let source = include_str!("generic-implementation-defaults.prvb");
    for source in [
        source.to_owned(),
        format!(
            "use example::Wrap as Alias;\n{}",
            source.replace("Wrap<u32>", "Alias<u32>")
        ),
    ] {
        let (core, diagnostics) = elaborate(&source);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }
}

#[test]
fn generic_implementation_contracts_keep_private_evidence_out_of_public_signatures() {
    let (core, diagnostics) = elaborate(include_str!("generic-implementation-contracts.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn generic_implementation_member_contracts_preserve_both_parameter_scopes() {
    let (core, diagnostics) =
        elaborate(include_str!("generic-implementation-member-contracts.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn inherited_static_contract_does_not_require_an_unused_aggregate_model() {
    let (core, diagnostics) =
        elaborate(include_str!("generic-implementation-runtime-default.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let specialized = proverb_core::generics::specialize::Specialized::new(&core.program).unwrap();
    proverb_core::check_program(specialized.program()).unwrap();
}

#[test]
fn generic_implementation_cannot_change_the_contract_or_return_an_unproved_value() {
    let source = include_str!("generic-implementation-contracts.prvb");
    let split = source.find("impl<T: Good>").unwrap();
    for (old, new, code) in [
        ("Self::ok(r)", "Self::ok(x)", proverb_types::codes::MISMATCH),
        ("Self::ok(r)", "T::ok(r)", proverb_types::codes::MISMATCH),
        (
            "        x\n",
            "        0\n",
            proverb_elab::codes::PROOF_NOT_FOUND,
        ),
    ] {
        let changed = format!(
            "{}{}",
            &source[..split],
            source[split..].replacen(old, new, 1)
        );
        let (core, diagnostics) = elaborate(&changed);
        assert_eq!(core.diags.len(), 1, "{diagnostics}");
        assert_eq!(core.diags[0].1.code, code, "{diagnostics}");
    }
}

#[test]
fn repeated_and_nested_joins_keep_one_source_context_per_arm() {
    for body in [
        "let x = if a { 7u32 } else { 9u32 }; let old = x; let h: @(old === x) = _; let y = if b { prove(old === x) by h; 13 } else { prove(old === x) by h; 17 }; prove(old === x) by h; prove(y === y); y",
        "let x = if a { let y = if b { 7u32 } else { 9u32 }; prove(y === y); y } else { 13 }; prove(x === x); x",
        "let x = if a { 7u32 } else { 9u32 }; let h: @(x === x) = _; if b { prove(x === x) by h; return x; } prove(b === false); prove(x === x) by h; x",
        "let x = if a { 7u32 } else { 9u32 }; let h: @(x === x) = _; if b { if a { return x; } else { return x; } } prove(x === x) by h; x",
        "let x = if a { 7u32 } else { 9u32 }; let y = if b { let z = if a { 13 } else { 17 }; prove(z === z); z } else { 19 }; prove(x === x); prove(y === y); y",
        "let x = if a { 7u32 } else { 9u32 }; let h: @(x === x) = _; let b = !b; if b && a { prove(x === x) by h; x } else { prove(x === x) by h; x }",
    ] {
        let source = format!("fn f(a:bool,b:bool)->u32 {{ let proof_mode: @(a===a) = _; {body} }}");
        let (core, diagnostics) = elaborate(&source);
        assert!(core.diags.is_empty(), "{source}\n{diagnostics}");
        assert!(
            core.program
                .fns
                .iter()
                .find(|f| f.name == "f")
                .unwrap()
                .typed_postcondition
                .is_some(),
            "the regression must exercise typed source control"
        );
        proverb_core::check_program(&core.program).unwrap();
    }
}

#[test]
fn repeated_joins_do_not_reveal_private_guarantees_or_retarget_proofs() {
    let prelude = "logic fn known(n:Nat)->Prop{n===n} fn learn(n:u32) gives(@(known(n))) {rewrite known(n)=>(n===n) using prove!(known(n) === unfold!(known(n)));}";
    for body in [
        "let x = if a { 7u32 } else { 9u32 }; if b { learn(x); } else { learn(x); } prove(known(x)); x",
        "let mut x = if a { 7u32 } else { 9u32 }; let old = x; let h: @(old === x) = _; if b { x = 13; } else { x = 17; } prove(old === x) by h; x",
        "let x = if a { if b { learn(n); 7u32 } else { learn(n); 9u32 } } else { learn(n); 13 }; prove(known(n)); x",
        "let x = if a { 7u32 } else { 9u32 }; if b { return x; } prove(b === true); x",
    ] {
        let source = format!(
            "{prelude} fn f(n:u32,a:bool,b:bool)->u32{{ let proof_mode: @(a===a) = _; {body} }}"
        );
        let (core, diagnostics) = elaborate(&source);
        assert_eq!(core.diags.len(), 1, "{source}\n{diagnostics}");
        assert!(
            matches!(
                core.diags[0].1.code,
                proverb_elab::codes::PROOF_NOT_FOUND | proverb_types::codes::MISMATCH
            ),
            "{source}\n{diagnostics}"
        );
    }
}

#[test]
fn explicit_kept_assignments_use_current_template_values_and_export_updates() {
    for (body, accepted) in [
        (
            "let mut x=1u32; let mut h:@(x===x)=_; x=2; h=_; prove(x===x) by h; x",
            true,
        ),
        (
            "let mut x=1u32; let mut h:@(x===x)=_; {x=2; h=_;}; prove(x===x) by h; x",
            true,
        ),
        (
            "let mut x=1u32; let mut h:@(x===x)=_; let old:@(x===x)=h; x=2; h=_; prove(x===x) by old; x",
            false,
        ),
        (
            "let mut x=1u32; let mut h:@(x===x)=_; x=2; prove(x===x) by h; x",
            false,
        ),
        ("let mut x=1u32; let mut h:@(x===1)=_; x=2; h=_; x", false),
        (
            "let mut x=1u32; let mut h:@(x===x)=_; { let h:@(x===x)=_; prove(x===x) by h; }; x=2; h=_; prove(x===x) by h; x",
            true,
        ),
        (
            "let mut x=if true {1u32}else{3u32}; let mut h:@(x===x)=_; {x=2; h=_;}; prove(x===x) by h; x",
            true,
        ),
        (
            "let mut x=1u32; let mut h:@(x===x)=_; {let x=2u32; h=_;}; prove(x===x) by h; x",
            true,
        ),
    ] {
        let source = format!("fn f()->u32{{{body}}}");
        let resolved = resolve(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let core = proverb_elab::elaborate(&resolved, &checked, 1);
        assert_eq!(
            core.diags.is_empty(),
            accepted,
            "{source}\n{}",
            core.render(&resolved)
        );
        if !accepted {
            assert!(
                core.diags
                    .iter()
                    .all(|(_, d)| d.code == proverb_types::codes::MISMATCH
                        || d.code == proverb_elab::codes::PROOF_NOT_FOUND),
                "{}",
                core.render(&resolved)
            );
        }
        if accepted {
            assert!(
                proverb_elab::check_core(&resolved, &core).is_none(),
                "{source}"
            );
        }
    }
}

#[test]
fn generic_kept_proofs_reach_checked_core() {
    let source = include_str!("generic-kept-proofs.prvb");
    let resolved = resolve(PackageSource::from_example(source));
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let core = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(core.diags.is_empty(), "{}", core.render(&resolved));
    assert!(proverb_elab::check_core(&resolved, &core).is_none());
}

#[test]
fn a_kept_update_must_reestablish_its_template_even_when_unused() {
    let source = "fn f()->u32 { let mut x=1u32; let mut h:@(x===1)=_; x=2; h=_; x }";
    let resolved = resolve(PackageSource::from_example(source));
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let core = proverb_elab::elaborate(&resolved, &checked, 1);
    assert_eq!(core.diags.len(), 1, "{}", core.render(&resolved));
    assert_eq!(core.diags[0].1.code, proverb_elab::codes::PROOF_NOT_FOUND);
    assert!(core.render(&resolved).contains("x===1"));
}

#[test]
fn named_kept_updates_cross_continuing_branches_with_current_captures() {
    for body in [
        "let mut x=1u32; let mut h:@(x===x)=_; if a { x=2; h=_; } else { x=3; h=_; } prove(x===x) by h; x",
        "let mut x=1u32; let mut h:@(x===x)=_; if a { x=2; h=_; } else {} prove(x===x) by h; x",
        "let mut x=1u32; let mut h:@(x===x)=_; if a { x=2; h=_; } else { return x; } prove(x===x) by h; x",
        "let mut x=if a {1u32}else{2u32}; let mut h:@(x===x)=_; if b { x=3; h=_; } else { x=4; h=_; } prove(x===x) by h; x",
        "let mut x=1u32; let mut h:@(x===x)=_; if a { if b {x=2;h=_;} else {x=3;h=_;} } else {x=4;h=_;} prove(x===x) by h; x",
        "let mut x=1u32; let mut h:@(x===x)=_; if a { x=2; h=_; } else { x=3; h=_; } if b {x=4;h=_;} else {x=5;h=_;} prove(x===x) by h; x",
    ] {
        let source = format!("fn f(a:bool,b:bool)->u32{{{body}}}");
        let resolved = resolve(PackageSource::from_example(&source));
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let core = proverb_elab::elaborate(&resolved, &checked, 1);
        assert!(
            core.diags.is_empty(),
            "{source}\n{}",
            core.render(&resolved)
        );
        assert!(
            proverb_elab::check_core(&resolved, &core).is_none(),
            "{source}"
        );
    }
}

#[test]
fn named_kept_joins_reject_stale_proofs_and_keep_old_copies() {
    for (body, accepted) in [
        (
            "let mut x=1u32; let mut h:@(x===x)=_; let old:@(x===x)=h; if a {x=2;h=_;}else{x=3;h=_;} prove(1===1) by old; x",
            true,
        ),
        (
            "let mut x=1u32; let mut h:@(x===x)=_; let old:@(x===x)=h; if a {x=2;h=_;}else{x=3;h=_;} prove(x===x) by old; x",
            false,
        ),
        (
            "let mut x=1u32; let mut h:@(x===x)=_; if a {x=2;h=_;}else{x=3;h=_;} x=4; prove(x===x) by h; x",
            false,
        ),
        (
            "let mut x=1u32; let mut h:@(x===1)=_; if a {x=2;h=_;}else{} x",
            false,
        ),
    ] {
        let source = format!("fn f(a:bool)->u32{{{body}}}");
        let (core, diagnostics) = elaborate(&source);
        assert_eq!(core.diags.is_empty(), accepted, "{source}\n{diagnostics}");
        if accepted {
            proverb_core::check_program(&core.program).unwrap();
        } else {
            assert!(
                core.diags.iter().all(|(_, d)| matches!(
                    d.code,
                    proverb_elab::codes::PROOF_NOT_FOUND | proverb_types::codes::MISMATCH
                )),
                "{diagnostics}"
            );
        }
    }
}

#[test]
fn generic_kept_joins_reach_checked_core() {
    let source = include_str!("generic-kept-joins.prvb");
    let resolved = resolve(PackageSource::from_example(source));
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let core = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(core.diags.is_empty(), "{}", core.render(&resolved));
    assert!(proverb_elab::check_core(&resolved, &core).is_none());
}

#[test]
fn historical_kept_proofs_survive_overwrites_on_every_predecessor() {
    let source = include_str!("generic-historical-proofs.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(core.diags.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    // The retained conjunction still describes the old flag. Its independent
    // consequence is usable, but its first component cannot be retargeted.
    let stale = source.replace(
        "prove(same<Nat>(version, version));",
        "prove(same<ModelOf<bool>>(flag, flag));",
    );
    let missing = source.replace("evidence = _;", "");
    for invalid in [stale, missing] {
        let (core, diagnostics) = elaborate(&invalid);
        assert!(!core.diags.is_empty(), "{diagnostics}");
        assert!(
            core.diags
                .iter()
                .all(|(_, d)| d.code == proverb_elab::codes::PROOF_NOT_FOUND),
            "{diagnostics}"
        );
    }
}

#[test]
fn generic_kept_loops_reach_checked_core() {
    let source = include_str!("generic-kept-loops.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(core.diags.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn generic_kept_loops_compose_with_branches_and_other_loops() {
    let source = include_str!("generic-kept-loops.prvb");
    let start = source.find("    loop {").unwrap();
    let end = source.find("    identity<T>(x)").unwrap();
    let body = &source[start..end];
    let cases=[
        source.replacen("    loop {","    while repeat {",1).replace("        if choice { break; } else { if repeat { repeat=false; continue; } else { break; } }","        repeat=false;"),
        source.replace("        if choice { break; } else { if repeat { repeat=false; continue; } else { break; } }","        if choice { flag=false; break; } else { continue; }"),
        source.replace("T: ?Discard","T: Copy").replace("        if choice { break; } else { if repeat { repeat=false; continue; } else { break; } }","        if choice { return identity<T>(x); } else { break; }"),
        source.replace("        if choice { break; } else { if repeat { repeat=false; continue; } else { break; } }","        if choice { return identity<T>(x); } else { break; }"),
        source.replace(body,&format!("if choice {{ flag=known(true,version); evidence=_; }} else {{ flag=known(false,version); evidence=_; }}\n{body}")),
        source.replace(body,&format!("{body}\n{body}")),
        source.replace("        prove(same<Nat>(version, version));", "loop { flag=known(false,version); evidence=_; break; } prove(same<Nat>(version,version));"),
        source.replace("        if choice { break; } else { if repeat { repeat=false; continue; } else { break; } }", "if choice { { flag=known(false,version); evidence=_; break; } } else { flag=known(true,version); evidence=_; continue; }"),
    ];
    for (i, text) in cases.iter().enumerate() {
        let (core, diagnostics) = elaborate(text);
        assert!(core.diags.is_empty(), "case {i}: {diagnostics}");
        proverb_core::check_program(&core.program).unwrap_or_else(|e| panic!("case {i}: {e}"));
    }
}

#[test]
fn generic_kept_loops_reject_stale_and_missing_exports() {
    let source = include_str!("generic-kept-loops.prvb");
    for (index, text) in [
        source.replace("        evidence = _;", ""),
        source.replace("        evidence = _;", "        evidence=evidence;"),
        source.replace("        evidence = _;", "        flag=false; evidence=_;"),
        source.replace(
            "    prove(same<Nat>(version, version));\n    identity<T>(x)",
            "    prove(version === 1); identity<T>(x)",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let (core, diagnostics) = elaborate(&text);
        assert!(!core.diags.is_empty(), "unexpected acceptance: {text}");
        assert!(
            core.diags.iter().all(|(_, d)| d.code
                == if index == 1 {
                    proverb_types::codes::MISMATCH
                } else {
                    proverb_elab::codes::PROOF_NOT_FOUND
                }),
            "{diagnostics}"
        );
    }
}

#[test]
fn loop_backedges_require_the_stored_template_even_without_a_head_use() {
    let source = include_str!("generic-kept-loops.prvb")
        .replace("        prove(same<Nat>(version, version));", "")
        .replace(
            "        evidence = _;",
            "        if choice { evidence = _; } else {}",
        )
        .replace("    prove(same<Nat>(version, version));", "");
    let (core, diagnostics) = elaborate(&source);
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(
        core.diags[0].1.code,
        proverb_elab::codes::PROOF_NOT_FOUND,
        "{diagnostics}"
    );
    assert!(
        diagnostics.contains("`evidence` does not establish its loop template"),
        "{diagnostics}"
    );
    assert!(
        diagnostics.contains("still describes earlier values"),
        "{diagnostics}"
    );
    assert!(diagnostics.contains("evidence = _;"), "{diagnostics}");
}

#[test]
fn while_false_exits_retain_current_conditions_and_lexical_scope() {
    let source = include_str!("generic-kept-loops.prvb");
    let source = source.replace(
        "    while repeat { loop { repeat = false; break; } }",
        "    while repeat { loop { repeat = false; break; } } prove(repeat === false);",
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(core.diags.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let early = source.replace(
        "while repeat { loop { repeat = false; break; } }",
        "while repeat { if flag { return identity<T>(x); } else { repeat=false; } }",
    );
    let (core, diagnostics) = elaborate(&early);
    assert!(core.diags.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for text in [
        source.replace(
            "while repeat { loop { repeat = false; break; } }",
            "while repeat { repeat=false; break; }",
        ),
        source.replace(
            "while repeat { loop { repeat = false; break; } }",
            "while repeat { if flag { break; } else { repeat=false; } }",
        ),
        source.replace(
            "} prove(repeat === false);",
            "} repeat=true; prove(repeat === false);",
        ),
        source
            .replace("    while repeat {", "    { while repeat {")
            .replace("} prove(repeat === false);", "} } prove(repeat === false);"),
    ] {
        let (core, diagnostics) = elaborate(&text);
        assert!(!core.diags.is_empty(), "unexpected acceptance: {text}");
        assert!(
            core.diags
                .iter()
                .all(|(_, d)| d.code == proverb_elab::codes::PROOF_NOT_FOUND),
            "{diagnostics}"
        );
    }
}

#[test]
fn while_comparison_exits_retain_the_negated_order() {
    let base = include_str!("generic-kept-loops.prvb");
    let source = format!(
        "{base}\nfn compare<T: ?Discard>(x:T, limit:u32) -> (r:T) gives(@(same<ModelOf<T>>(x,r))) {{ let mut count=0u32; while count < limit {{ count=limit; }} prove(limit <= count); identity<T>(x) }}"
    );
    for text in [
        source.clone(),
        source
            .replace("count < limit", "count != limit")
            .replace("prove(limit <= count)", "prove(count === limit)"),
        source.replace("count < limit", "!(count >= limit)"),
        source
            .replace("count < limit", "count > limit")
            .replace("prove(limit <= count)", "prove(count <= limit)"),
        source
            .replace("count < limit", "count <= limit")
            .replace("prove(limit <= count)", "prove(limit < count)"),
        source
            .replace("count < limit", "count >= limit")
            .replace("prove(limit <= count)", "prove(count < limit)"),
    ] {
        let (core, diagnostics) = elaborate(&text);
        assert!(core.diags.is_empty(), "{text}\n{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }
}

#[test]
fn generic_while_condition_fixture_reaches_checked_core() {
    let source = include_str!("generic-while-conditions.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(core.diags.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn generic_proof_exports_reach_checked_core() {
    let (core, diagnostics) = elaborate(include_str!("generic-proof-exports.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn compound_historical_captures_reach_checked_source_and_keep_known_conjuncts() {
    let source = include_str!("generic-compound-captures.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let (_, diagnostics) =
        elaborate(&source.replace("        evidence = learned(old, version);", ""));
    assert!(!diagnostics.is_empty(), "missing named updates must reject");
}

#[test]
fn conditional_proof_values_check_every_arm_and_export_only_the_result() {
    let prelude = format!(
        "{RUNTIME_POST} fn learn(n:u32)->u32 gives(@(model(n) === n)) {{ rewrite model(n) => n using prove!(model(n) === unfold!(model(n))); n }}"
    );
    for body in [
        "let h = if { b } { let y=learn(n); prove(model(n) === n) } else { let y=learn(n); prove(model(n) === n) }; prove(model(n) === n) by h; n",
        "fn choice(b:bool)->bool { b } let h = if choice(b) { let y=learn(n); prove(model(n) === n) } else { let y=learn(n); prove(model(n) === n) }; prove(model(n) === n) by h; n",
        "let count = if c { 3u32 } else { 7u32 }; let h = if b { let y=learn(count); prove(model(count) === count) } else { let y=learn(count); prove(model(count) === count) }; prove(model(count) === count) by h; n",
        "let h = if b { let y=learn(n); prove(model(n) === n) } else { let y=learn(n); prove(model(n) === n) }; prove(model(n) === n) by h; n",
        "let h = if b { return n; } else { let y=learn(n); prove(model(n) === n) }; prove(model(n) === n) by h; n",
        "let h = if b { let y=learn(n); prove(model(n) === n) } else { return n; }; prove(model(n) === n) by h; n",
        "let h = if b { let y=learn(n); prove(model(n) === n) } else if c { let y=learn(n); { prove(model(n) === n) } } else { return n; }; prove(model(n) === n) by h; n",
        "let h: @(model(n) === n) = if b { let y=learn(n); _ } else { let y=learn(n); _ }; prove(model(n) === n) by h; n",
        "let h = { let ignored=keep(n); if b { let y=learn(n); prove(model(n) === n) } else { let y=learn(n); prove(model(n) === n) } }; prove(model(n) === n) by h; n",
        "let mut old=n; let h=if b { let y=learn(old); prove(model(old) === old) } else { let y=learn(old); prove(model(old) === old) }; old=9; prove(model(n) === n) by h; n",
        "let mut h: @(model(n) === n) = { rewrite model(n) => n using prove!(model(n) === unfold!(model(n))); _ }; h = if b { let y=learn(n); prove(model(n) === n) } else { let y=learn(n); prove(model(n) === n) }; prove(model(n) === n) by h; n",
        "if b { let y=learn(n); prove(model(n) === n) } else { let y=learn(n); prove(model(n) === n) }; n",
        // Also retain the explicit unreachable-tail case; bare diverging initializers have their own fixture.
        "let h: @(model(n) === n) = if b { return n; } else { return n; }; n",
    ] {
        let (core, diagnostics) = elaborate(&format!(
            "{prelude} fn f(n:u32,b:bool,c:bool)->u32 {{ {body} }}"
        ));
        assert!(diagnostics.is_empty(), "{body}\n{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }
    for body in [
        "let h = if { let bad: @(false) = _; b } { let y=learn(n); prove(model(n) === n) } else { let y=learn(n); prove(model(n) === n) }; n",
        "let h = if b { let y=learn(n); prove(model(n) === n) } else { let y=keep(n); prove(model(n) === n) }; n",
        "let h = if b { let y=keep(n); prove(model(n) === n) } else { let y=learn(n); prove(model(n) === n) }; n",
        "let h = if b { let bad: @(false) = _; let y=learn(n); prove(model(n) === n) } else { let y=learn(n); prove(model(n) === n) }; n",
        "let h = if b { let y=learn(n); prove(model(n) === n) } else { let bad: @(false) = _; let y=learn(n); prove(model(n) === n) }; n",
        "if b { let y=learn(n); prove(model(n) === n) } else { let y=learn(n); prove(model(n) === n) }; prove(model(n) === n); n",
        "{ let h = if b { let y=learn(n); prove(model(n) === n) } else { let y=learn(n); prove(model(n) === n) }; }; prove(model(n) === n); n",
        "let h: @(model(n) === n) = if b { let y=learn(n); _ } else { let y=keep(n); _ }; n",
        "let mut old=n; let h=if b { let y=learn(old); prove(model(old) === old) } else { let y=learn(old); prove(model(old) === old) }; old=9; prove(model(old) === old) by h; n",
        "let h = if b { return n; prove(false) } else { let y=learn(n); prove(model(n) === n) }; n",
    ] {
        let (_, diagnostics) = elaborate(&format!(
            "{prelude} fn f(n:u32,b:bool,c:bool)->u32 {{ {body} }}"
        ));
        assert!(!diagnostics.is_empty(), "unexpectedly accepted {body}");
    }
    let (core, diagnostics) = elaborate(include_str!("generic-conditional-proofs.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}
#[test]
fn compound_loop_conditions_export_only_the_checked_failure_alternatives() {
    for (condition, updates, proposition) in [
        ("a && b", "a=false;", "a === false || b === false"),
        ("a || b", "a=false; b=false;", "a === false && b === false"),
        (
            "(a && b) || c",
            "a=false; c=false;",
            "(a === false || b === false) && c === false",
        ),
        ("!(a || b)", "a=true;", "a === true || b === true"),
        ("a && n < 7", "a=false;", "a === false || 7 <= n"),
    ] {
        let source = format!(
            "logic fn same(a:bool,b:bool)->Prop {{ a === b }} fn f(a:bool,b:bool,c:bool,n:u32)->bool {{ let mut a=a; let mut b=b; let mut c=c; let h=prove!(same(a,a) === unfold!(same(a,a))); while {condition} {{ {updates} }} prove({proposition}); a }}"
        );
        let (core, diagnostics) = elaborate(&source);
        assert!(diagnostics.is_empty(), "{condition}\n{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
        for invalid in [
            source.replace(
                &format!("{{ {updates} }} prove"),
                &format!("{{ {updates} break; }} prove"),
            ),
            source
                .replace(
                    &format!("while {condition}"),
                    &format!("{{ while {condition}"),
                )
                .replace("} prove(", "} } prove("),
        ] {
            let (_, diagnostics) = elaborate(&invalid);
            assert!(!diagnostics.is_empty(), "unexpectedly accepted {invalid}");
        }
    }
    for conclusion in ["a === false", "b === false", "a === false && b === false"] {
        let source = format!(
            "logic fn same(a:bool,b:bool)->Prop {{ a === b }} fn f(a:bool,b:bool)->bool {{ let mut a=a; let h=prove!(same(a,a) === unfold!(same(a,a))); while a && b {{ a=false; }} prove({conclusion}); a }}"
        );
        let (_, diagnostics) = elaborate(&source);
        assert!(
            !diagnostics.is_empty(),
            "unexpectedly accepted {conclusion}"
        );
    }
    let (_, diagnostics) = elaborate(
        "logic fn same(a:bool,b:bool)->Prop { a === b } fn f(a:bool,b:bool)->bool { let mut a=a; let mut b=b; let h=prove!(same(a,a) === unfold!(same(a,a))); while a && b { a=false; } a=true; b=true; prove(a === false || b === false); a }",
    );
    assert!(
        !diagnostics.is_empty(),
        "a loop's old failure cannot describe later mutations"
    );
}

#[test]
fn generic_compound_conditions_preserve_prior_named_values_and_check_ordinary_or_proofs() {
    for source in [
        include_str!("generic-compound-conditions.prvb"),
        "logic fn left(p:Prop,q:Prop,h:@p)->@(p || q) { _ } logic fn right(p:Prop,q:Prop,h:@q)->@(p || q) { _ }",
    ] {
        let (core, diagnostics) = elaborate(source);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }
    let (_, diagnostics) = elaborate("logic fn no(p:Prop,q:Prop)->@(p || q) { _ }");
    assert!(
        !diagnostics.is_empty(),
        "disjunction requires an actual witness"
    );
}

#[test]
fn ordered_boolean_matches_check_prior_guard_observations() {
    let source = include_str!("guarded-bool-match.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for (goal, opposite) in [
        ("first === false", "first === true"),
        ("b === false", "b === true"),
        ("b === true", "b === false"),
    ] {
        let changed = source.replace(goal, opposite);
        let (_, diagnostics) = elaborate(&changed);
        assert!(!diagnostics.is_empty(), "accepted the opposite of {goal}");
    }
}

#[test]
fn a_failed_enum_guard_preserves_the_constructor_and_the_observed_guard() {
    let source = include_str!("guarded-enum-match.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let stale = source
        .replacen("match event {", "let mut flag = flag; match event {", 1)
        .replace(
            "prove(flag === false);",
            "flag = true; prove(flag === false);",
        );
    for (invalid, expected) in [
        (source.replace("flag === false", "flag === true"), "P0312"),
        (
            source.replace("event === Reading::Value(m)", "event === Reading::Empty"),
            "P0200",
        ),
        (stale, "P0312"),
    ] {
        let (_, diagnostics) = elaborate(&invalid);
        assert!(diagnostics.contains(expected), "{diagnostics}");
    }
}

#[test]
fn typed_requirements_are_checked_at_source_calls_and_available_at_entry() {
    let source = include_str!("typed-call-requirement.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let reader = core.program.fns.iter().find(|f| f.name == "read").unwrap();
    assert!(
        reader
            .typed_postcondition
            .as_ref()
            .unwrap()
            .requirement
            .is_some()
    );
    for invalid in [
        source.replace("read(7)", "read(8)"),
        source.replace("    x\n", "    8\n"),
    ] {
        let (_, diagnostics) = elaborate(&invalid);
        assert!(diagnostics.contains("P0312"), "{diagnostics}");
    }
}

#[test]
fn implicit_call_proofs_follow_source_scope() {
    let library = r#"
        logic fn P()->Prop { 0 === 0 }
        fn learn()->u32 gives(@(P())) {
            rewrite P() => 0 === 0 using prove!(P() === unfold!(P()));
            7
        }
        fn need()->u32 needs(@(P())) { prove(P()); 7 }
    "#;
    for (body, accepted) in [
        ("learn(); need()", true),
        ("need()", false),
        ("{ learn(); }; need()", false),
        ("if b { learn(); } else { learn(); }; need()", false),
        ("if b { learn(); need() } else { 0 }", true),
    ] {
        let source = format!("{library} fn call(b:bool)->u32 {{ {body} }}");
        let (core, diagnostics) = elaborate(&source);
        assert_eq!(diagnostics.is_empty(), accepted, "{body}: {diagnostics}");
        if accepted {
            proverb_core::check_program(&core.program).unwrap();
        }
    }
}

#[test]
fn a_generic_body_must_prove_an_ordinary_callees_requirement() {
    let reader = include_str!("typed-call-requirement.prvb")
        .split("fn main")
        .next()
        .unwrap();
    let good = format!(
        "{reader} fn relay<T>(unused:T)->u32 {{ read(7) }} fn main()->u32 {{ relay<bool>(true) }}"
    );
    let (core, diagnostics) = elaborate(&good);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let (_, diagnostics) = elaborate(&good.replace("read(7)", "read(8)"));
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn generic_requirements_preserve_the_parameter_model_in_callers_and_callees() {
    let source = include_str!("generic-call-requirement.prvb");
    let without_guarantee = source.replace("    gives(@(r === b))\n", "");
    for valid in [source, &without_guarantee] {
        let (core, diagnostics) = elaborate(valid);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
        let (_, diagnostics) = elaborate(&valid.replace("42, 42", "42, 41"));
        assert!(diagnostics.contains("P0312"), "{diagnostics}");
    }
}

#[test]
fn generic_call_requirements_use_the_selected_trait_witness() {
    let (order, _) = include_str!("generic-max-u32.prvb")
        .split_once("fn max<")
        .unwrap();
    let client = r#"
        fn ordered<T: Copy + Order>(a:T,b:T)->(r:T)
            needs(@(T::below(a,b))) gives(@(T::below(a,r))) { b }
        fn diagonal<T: Copy + Order>(x:T,y:T)->T {
            let proof = T::refl(x);
            ordered<T>(x,x)
        }
        fn main()->u32 { diagonal<u32>(42,0) }
    "#;
    let source = format!("{order}{client}");
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let (_, diagnostics) = elaborate(&source.replace("ordered<T>(x,x)", "ordered<T>(x,y)"));
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn mutable_contracts_keep_entry_and_final_models_distinct() {
    let source = include_str!("typed-mutable-finals.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for invalid in [
        source.replace("n = 42;", "n = 8;"),
        source.replace("key(final(n)) === key(42)", "key(n) === key(42)"),
        source.replace("prove(key(n) === key(42))", "prove(key(n) === key(7))"),
        source.replace("key(old) === key(7)", "key(old) === key(42)"),
        source.replace("mut n: u32 = 7", "mut n: u32 = 8"),
    ] {
        let (_, diagnostics) = elaborate(&invalid);
        assert!(diagnostics.contains("P0312"), "{diagnostics}");
    }
}

#[test]
fn two_mutable_outputs_keep_formal_order_when_actuals_are_reversed() {
    let source = r#"
        logic fn key(x:Nat)->Nat { x }
        fn update(a:&mut u32,b:&mut u32)->u32
            gives(@(key(final(a)) === key(b)), @(key(final(b)) === key(a))) {
            let old=a; a=b; b=old; old
        }
        fn main()->u32 {
            let mut x:u32=1; let mut y:u32=42;
            update(&mut y,&mut x);
            prove(key(x) === key(42));
            prove(key(y) === key(1));
            x
        }
    "#;
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let (_, diagnostics) = elaborate(&source.replace("key(y) === key(1)", "key(y) === key(42)"));
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn a_mutable_callee_without_a_guarantee_forgets_the_callers_old_value() {
    let source = r#"
        logic fn key(x:Nat)->Nat { x }
        fn change(x:&mut u32) { x=42; }
        fn main()->u32 {
            let mut n:u32=7;
            change(&mut n);
            prove(key(n) === key(7));
            n
        }
    "#;
    let (_, diagnostics) = elaborate(source);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
    let (core, diagnostics) = elaborate(&source.replace("key(7)", "key(n)"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn a_borrowed_permission_and_a_typed_proof_are_independent_call_obligations() {
    let source = include_str!("borrowed-typed-requirement.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for name in ["checked", "relay"] {
        let f = core
            .program
            .generics
            .functions
            .iter()
            .map(|g| &g.definition)
            .find(|f| f.name == name)
            .unwrap();
        assert_eq!(f.needs.len(), 1);
        assert_eq!(f.needs[0].mode, proverb_core::Mode::Shr);
        assert_eq!(
            f.typed_postcondition
                .as_ref()
                .unwrap()
                .requirement
                .is_some(),
            name == "checked"
        );
    }
    let (_, wrong_value) = elaborate(&source.replace("checked<k>(42)", "checked<k>(41)"));
    assert!(wrong_value.contains("P0312"), "{wrong_value}");
    let (_, no_loan) = elaborate(&source.replace("    needs(&Alive(k))", ""));
    assert!(
        !no_loan.is_empty() && no_loan.contains("Alive"),
        "{no_loan}"
    );
}

#[test]
fn trait_members_enforce_typed_requirements_at_concrete_and_abstract_calls() {
    let source = include_str!("generic-member-requirement.prvb");
    let concrete = source.replace("relay<u32>(42)", "<u32 as Read>::read(42)");
    let (declaration, rest) = source.split_once("impl Read for u32").unwrap();
    let (_, client) = rest.split_once("fn relay").unwrap();
    let default = format!(
        "{}impl Read for u32 {{}}\nfn relay{client}",
        declaration.replace("key(r) === key(42)));", "key(r) === key(42))) { n }")
    );
    for good in [source, &concrete, &default] {
        let (core, diagnostics) = elaborate(good);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }
    for bad in [
        concrete.replace("<u32 as Read>::read(42)", "<u32 as Read>::read(41)"),
        source.replace("<T as Read>::read(n)", "<T as Read>::read(41)"),
        default.replace("relay<u32>(42)", "relay<u32>(41)"),
        source.replace("))) { value }", "))) { 41 }"),
    ] {
        let (_, diagnostics) = elaborate(&bad);
        assert!(diagnostics.contains("P0312"), "{diagnostics}");
    }
    for bad in [
        source.replace("key(value) === key(42)", "key(value) === key(41)"),
        source.replace("needs(@(key(value) === key(42))) ", ""),
        source.replace("key(value) === key(42)", "key(42) === key(value)"),
    ] {
        let (_, diagnostics) = elaborate(&bad);
        assert!(
            diagnostics.contains("P0200") && diagnostics.contains("requirement"),
            "{diagnostics}"
        );
    }
}

#[test]
fn loop_entry_and_repeated_call_requirements_follow_place_versions() {
    let source = include_str!("loop-call-requirement.prvb");
    let no_explicit_proof = source.replace("        prove(key(n) === key(42));\n", "");
    for good in [source, &no_explicit_proof] {
        let (core, diagnostics) = elaborate(good);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }
    let missing = no_explicit_proof.replace(
        "    needs(@(key(n) === key(42))) gives(@(key(r) === key(42))) {\n    loop",
        "    gives(@(key(r) === key(42))) {\n    loop",
    );
    let stale = no_explicit_proof
        .replace("fn relay(n:", "fn relay(mut n:")
        .replace("repeat = false;", "n = 41; repeat = false;");
    for bad in [
        missing,
        stale,
        source.replace("relay(42, true)", "relay(41, true)"),
    ] {
        let (_, diagnostics) = elaborate(&bad);
        assert!(diagnostics.contains("P0312"), "{diagnostics}");
    }
}

#[test]
fn loops_check_mutable_finals_and_count_mutable_calls_as_backedge_writes() {
    let source = include_str!("loop-mutable-finals.prvb");
    let after_break = source.replace(
        "write(&mut n);\n        return old;\n    }",
        "n = 42;\n        break;\n    }\n    old",
    );
    for good in [source, &after_break] {
        let (core, diagnostics) = elaborate(good);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }
    let backedge = source.replace(
        "if repeat { n = 8;",
        "prove(key(n) === key(7)); if repeat { write(&mut n);",
    );
    let mutator_without_guarantee = source.replace(
        "gives(@(key(final(n)) === key(42)), @(key(old) === key(n)))",
        "",
    );
    for bad in [
        backedge,
        mutator_without_guarantee,
        after_break.replace("n = 42;\n        break;", "n = 8;\n        break;"),
    ] {
        let (_, diagnostics) = elaborate(&bad);
        assert!(diagnostics.contains("P0312"), "{diagnostics}");
    }
}

#[test]
fn integer_pattern_proofs_use_the_matched_value_and_the_observed_outcome() {
    let source = include_str!("scalar-match.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for (before, after) in [
        ("n === 7) by hit", "n === 8) by hit"),
        ("(n === 7) ==> False", "(n === 8) ==> False"),
        ("let min: i8 = -128i8", "let min: i8 = 127i8"),
        ("n === 18446744073709551615", "n === 18446744073709551614"),
    ] {
        let changed = source.replace(before, after);
        assert_ne!(source, changed);
        let (_, diagnostics) = elaborate(&changed);
        let expected = if before.contains("==>") {
            "P0312"
        } else {
            "P0200"
        };
        assert!(diagnostics.contains(expected), "{after}: {diagnostics}");
    }
}

#[test]
fn character_match_proofs_keep_the_scalar_observed_at_dispatch() {
    let source = include_str!("character-match-proofs.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let (_, diagnostics) = elaborate(&source.replace("128578) by face", "128579) by face"));
    assert!(diagnostics.contains("P0200"), "{diagnostics}");
}

#[test]
fn borrowed_scalar_matches_preserve_the_place_and_check_the_requested_access() {
    let source = include_str!("borrowed-scalar-match.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let readonly = "fn bad(n: &u32) -> u32 { match &mut n { 7 => 42, _ => 0 } }";
    let resolved = resolve(PackageSource::from_example(readonly));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    let diagnostics = checked.render(&resolved);
    assert!(diagnostics.contains("borrowed by `&mut`"), "{diagnostics}");

    let conflicting = r#"fn bad(mut n: u32) -> u32 {
        let alias = &n;
        match &mut n { 7 => alias, _ => 0 }
    }"#;
    let (_, diagnostics) = elaborate(conflicting);
    assert!(diagnostics.contains("P0307"), "{diagnostics}");
}

#[test]
fn borrowed_enum_guards_dispatch_on_the_original_tag_and_preserve_ownership() {
    let source = include_str!("borrowed-enum-match.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let alias = source.replacen("Reading::Value(_) => 1", "Reading::Value(n) => n", 1);
    let (core, diagnostics) = elaborate(&alias);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let mutable_alias = alias
        .replace("r: &Reading", "r: &mut Reading")
        .replace("match &r", "match &mut r")
        .replace("observe(&r)", "observe(&mut r)");
    let (core, diagnostics) = elaborate(&mutable_alias);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let conflict =
        "enum E { V(u32), Z } fn bad(n: &E) -> u32 { match &mut n { E::V(_) => 1, _ => 0 } }";
    let resolved = resolve(PackageSource::from_example(conflict));
    let checked = proverb_types::check_with_locals(&resolved, 1);
    let diagnostics = checked.render(&resolved);
    assert!(diagnostics.contains("borrowed by `&mut`"), "{diagnostics}");
}

#[test]
fn borrowed_constructor_proofs_describe_the_value_at_dispatch() {
    let source = include_str!("borrowed-enum-proofs.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let invalid = source.replace(
        "Reading::Pair(_, _) => 42",
        "h: Reading::Pair(_, _) => { prove(r === Reading::Pair(6, 7)) by h; 42 }",
    );
    let (_, diagnostics) = elaborate(&invalid);
    assert!(diagnostics.contains("P0200"), "{diagnostics}");
}

#[test]
fn tag_only_value_matches_preserve_places_and_check_access() {
    let source = include_str!("enum-tag-keeps-place.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let bind_through_shared = source.replace("Parcel::Item(_) => 1", "Parcel::Item(n) => n");
    let (_, diagnostics) = elaborate(&bind_through_shared);
    assert!(diagnostics.contains("P0308"), "{diagnostics}");

    let read_after_move = source.replace(
        "let p = keep(Parcel::Item(42u32));",
        "let old = Parcel::Item(42u32); let p = keep(old); match old { _ => {} }",
    );
    let (core, diagnostics) = elaborate(&read_after_move);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let error = proverb_core::check_program(&core.program).unwrap_err();
    assert!(error.contains("requires a whole place"), "{error}");
}

#[test]
fn mixed_value_match_moves_only_in_the_binding_arm() {
    let source = include_str!("enum-arm-move.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    assert!(
        core.program
            .generics
            .functions
            .iter()
            .any(|f| f.definition.name == "choose" && f.definition.typed_postcondition.is_some())
    );
    proverb_core::check_program(&core.program).unwrap();

    for invalid in [
        source.replace("return Parcel::Keep(value);", "return p;"),
        source.replace("prove(value === value);", "prove(p === p);"),
        source.replace("return p;", "return Parcel<T>::Empty;"),
    ] {
        let (core, diagnostics) = elaborate(&invalid);
        assert!(
            !diagnostics.is_empty() || proverb_core::check_program(&core.program).is_err(),
            "invalid mixed match was admitted: {invalid}"
        );
    }
}

#[test]
fn an_empty_logical_match_requires_a_proof_of_false() {
    let source = r#"
        use std::logical::False;
        logic fn absurd_value(p: @False) -> Nat { match p {} }
        logic fn absurd_proof(p: @False) -> @(1 === 2) { match p {} }
        logic fn identity(p: @False) -> @False { p }
        logic fn composed(p: @False) -> Nat { match identity(p) {} }
    "#;
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for wrong in [
        "logic fn missing(p: @(0 === 0)) -> Nat { match p {} }",
        "logic fn not_a_proof(p: Prop) -> Nat { match p {} }",
    ] {
        let (_, report) = elaborate(wrong);
        assert!(!report.is_empty(), "{wrong}");
    }
}

#[test]
fn runtime_proof_inputs_are_checked_at_calls_and_erased() {
    let source = include_str!("runtime-proof-input.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let keep = core.program.fns.iter().find(|f| f.name == "keep").unwrap();
    assert_eq!(keep.params.len(), 1);
    assert!(
        keep.typed_postcondition
            .as_ref()
            .unwrap()
            .requirement
            .is_some()
    );

    let (_, wrong) = elaborate(&source.replace("both(42, _, _)", "both(41, _, _)"));
    assert!(wrong.contains("P0312"), "{wrong}");
    let (_, wrong_witness) =
        elaborate(&source.replace("prove(n === 42) by a", "prove(n === 42) by b"));
    assert!(!wrong_witness.is_empty());
    let (main, diagnostics) = elaborate("fn main(p: @(42 === 42)) -> u32 { 42 }");
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&main.program).unwrap();
    assert!(proverb_core::foreign::check_test_entry(&main.program).is_err());
}

#[test]
fn runtime_empty_proof_match_checks_its_actual_subject() {
    let source = r#"
        use std::logical::False;
        fn unreachable(p: @False) -> ! { match p {} }
        fn dead(p: @False) -> u32 { unreachable(_) }
        fn main() -> u32 { 42 }
    "#;
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for bad in [
        source.replace("fn main() -> u32 { 42 }", "fn main() -> u32 { dead(_) }"),
        source
            .replace(
                "unreachable(p: @False)",
                "unreachable(p: @(0 === 0), q: @False)",
            )
            .replace("unreachable(_)", "unreachable(_, _)"),
    ] {
        let (_, diagnostics) = elaborate(&bad);
        assert!(!diagnostics.is_empty(), "{bad}");
    }
}

#[test]
fn runtime_calls_check_each_written_witness_against_the_actual_input() {
    let source = include_str!("explicit-call-witness.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for wrong in [
        source.replace("sink(h)", "sink(prove(0 === 0))"),
        source.replacen("f(n, h, _)", "f(n, z, _)", 1),
        source.replace("f(n, _, z)", "f(n, _, h)"),
        source.replace(
            "let copy = if flag { n } else { n };",
            "let copy = if flag { 41u32 } else { n };",
        ),
        source.replace("loop { break; }", "let n = 41u32; loop { break; }"),
    ] {
        let (_, diagnostic) = elaborate(&wrong);
        assert!(!diagnostic.is_empty(), "{wrong}");
    }
    let delayed = source.replace(
        "proof_first(h, id(42))",
        "proof_first(prove(0 === 0), id(42))",
    );
    let (core, diagnostic) = elaborate(&delayed);
    assert!(diagnostic.is_empty(), "{diagnostic}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn call_witnesses_capture_the_version_before_a_later_argument_changes_it() {
    let source = include_str!("proof-argument-evaluation.prvb");
    let (core, diagnostic) = elaborate(source);
    assert!(diagnostic.is_empty(), "{diagnostic}");
    proverb_core::check_program(&core.program).unwrap();
    for wrong in [
        source
            .replace("let mut n: u32 = 42;", "let mut n: u32 = 41;")
            .replace("n = 41;", "n = 42;")
            .replace("key(final(n)) === key(41)", "key(final(n)) === key(42)"),
        source.replace("prove(n === 42)", "prove(0 === 0)"),
    ] {
        let (_, diagnostic) = elaborate(&wrong);
        assert!(!diagnostic.is_empty(), "{wrong}");
    }
}

#[test]
fn private_call_witnesses_do_not_discharge_other_goals() {
    let declarations = r#"
        logic fn known(n: Nat) -> Prop { n === n }
        logic fn certificate(n: Nat) -> @(known(n)) {
            rewrite known(n) => (n === n) using prove!(known(n) === unfold!(known(n))); _
        }
        fn consume(p: @(known(42)), n: u32) -> u32 { n }
        fn id(n: u32) -> u32 { n }
    "#;
    let valid = "consume(certificate(42), if flag { id(42) } else { id(42) })";
    let program = |body: &str| format!("{declarations} fn test(flag: bool) -> u32 {{ {body} }}");
    let (core, diagnostics) = elaborate(&program(valid));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for wrong in [
        valid.replace("id(42)", "consume(_, 42)"),
        format!("let n = {valid}; prove(known(42)); n"),
    ] {
        let (_, diagnostic) = elaborate(&program(&wrong));
        assert!(!diagnostic.is_empty(), "{wrong}");
    }
}

#[test]
fn proof_requirements_propagate_through_intermediate_callers_and_cycles() {
    let source = include_str!("transitive-proof-requirement.prvb");
    let (core, diagnostic) = elaborate(source);
    assert!(diagnostic.is_empty(), "{diagnostic}");
    proverb_core::check_program(&core.program).unwrap();
    for wrong in [
        source.replace("outer(42)", "outer(41)"),
        source.replace("middle(n)", "middle(41)"),
    ] {
        let (core, diagnostic) = elaborate(&wrong);
        assert!(!diagnostic.is_empty() || proverb_core::check_program(&core.program).is_err());
    }
}

#[test]
fn resolved_false_and_explicit_models_select_typed_contracts() {
    let source = include_str!("typed-model-final-requirements.prvb");
    let (core, diagnostic) = elaborate(source);
    assert!(diagnostic.is_empty(), "{diagnostic}");
    proverb_core::check_program(&core.program).unwrap();
    for name in ["write", "required", "only_if_false"] {
        let f = core.program.fns.iter().find(|f| f.name == name).unwrap();
        assert!(f.typed_postcondition.is_some(), "{name}");
    }
    for wrong in [
        source.replace("required(42)", "required(41)"),
        source.replace("model!(n) < 18446744073709551616", "model!(n) < 42"),
        source.replace("n = 41;", "n = 40;"),
        source.replace("needs(@Empty) gives(@Empty)", "gives(@Empty)"),
        source.replace(
            "fn main() -> u32 { entry(_) }",
            "fn main() -> u32 { only_if_false() }",
        ),
    ] {
        let (core, diagnostic) = elaborate(&wrong);
        assert!(
            !diagnostic.is_empty() || proverb_core::check_program(&core.program).is_err(),
            "{wrong}"
        );
    }
}

#[test]
fn a_field_write_must_establish_the_claimed_final_model() {
    let source = include_str!("generic-record-edit.prvb");
    let (_, diagnostics) = elaborate(&source.replace("x.flag = true;", "x.flag = false;"));
    assert!(diagnostics.contains("P0312"), "{diagnostics}");

    let stale = source.replace("flag === true),", "flag === model!(x).flag),");
    let (_, diagnostics) = elaborate(&stale);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn a_nested_constructor_cannot_be_elaborated_as_a_fresh_binding() {
    let runtime = "enum Envelope { Payload(Option<u32>) }
        fn read(x: Envelope) -> u32 {
            match { x } { Envelope::Payload(None) => 7, Envelope::Payload(_) => 42 }
        }
        fn main() -> u32 { read(Envelope::Payload(Some(1u32))) }";
    let logical = "use std::logical::ModelOf;
        enum Envelope { Payload(Option<u32>) }
        logic fn read(x: ModelOf<Envelope>) -> Nat {
            match x { Envelope::Payload(None) => 7, Envelope::Payload(_) => 42 }
        }";
    let proposition = "prop One() { Intro(n: Nat) => { n === n } }
        logic fn read(h: @One()) -> @(0 === 0) {
            match h { One::Intro(None) @ fact => _ }
        }";
    for (source, explanation) in [
        (logical, "nested logical match pattern"),
        (proposition, "nested proof witness pattern"),
    ] {
        let (_, diagnostics) = elaborate(source);
        assert!(diagnostics.contains(explanation), "{diagnostics}");
    }

    let (program, diagnostics) = elaborate(runtime);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&program.program).unwrap();
    // A parameter can shadow the prelude constructor. The nested spelling then binds.
    let shadowed = runtime.replace("read(x:", "read(None: bool, x:").replace(
        "read(Envelope::Payload(Some",
        "read(true, Envelope::Payload(Some",
    );
    let diagnostics = rejected(&shadowed);
    assert!(diagnostics.contains("P0241"), "{diagnostics}");
}

#[test]
fn a_nested_arm_equation_refines_only_the_captured_payload_and_version() {
    let source = include_str!("nested-constructor-match.prvb");
    let statement = "prove(p === Pair::Both(a, Signal::Off)) by h";
    for invalid in [
        "prove(p === Pair::Both(Signal::Off, a)) by h",
        "prove(current === Pair::Both(a, Signal::Off)) by h",
        "prove(p === Pair::Both(a, Signal::On)) by h",
    ] {
        let (_, diagnostics) = elaborate(&source.replace(statement, invalid));
        assert!(diagnostics.contains("error[P0200]"), "{diagnostics}");
    }
}

#[test]
fn a_nested_value_binding_checks_the_actual_payload_and_guarded_copy_evidence() {
    let source = include_str!("nested-constructor-match.prvb");
    let (_, diagnostic) = elaborate(&source.replace(
        "prove(x === Message::Packet(i, Reading::Value(b))) by hit",
        "prove(x === Message::Packet(b, Reading::Value(i))) by hit",
    ));
    assert!(diagnostic.contains("error[P0200]"), "{diagnostic}");

    let start = source.find("enum Container<T>").unwrap();
    let end = source.find("fn main()").unwrap();
    let inner = "enum Reading { Value(u32), Missing }";
    let guarded = source[start..end].replace(
        "Container::Item(Reading::Value(n)) => n,",
        "Container::Item(Reading::Value(n)) if n == 0 => n, Container::Item(Reading::Value(m)) => m,",
    );
    for prefix in ["", "#[derive(Copy)] "] {
        let (program, diagnostic) = elaborate(&format!("{prefix}{inner}\n{guarded}"));
        assert!(diagnostic.is_empty(), "{diagnostic}");
        proverb_core::check_program(&program.program).unwrap();
    }
}

#[test]
fn a_single_expression_arm_does_not_export_its_anonymous_call_facts() {
    let source = r#"
        logic fn P() -> Prop { 0 === 0 }
        fn learn() -> () gives(@(P())) { rewrite P() => 0 === 0 using prove!(P() === unfold!(P())); () }
        fn check(mut n: u32) -> u32 { match &mut n { slot => learn() }; prove(P()); 42 }
    "#;
    for program in [source.to_owned(), source.replace("match &mut n", "match n")] {
        let (_, diags) = elaborate(&program);
        assert!(diags.contains("error[P0312]"), "{diags}");
        let (core, diags) = elaborate(&program.replace("prove(P());", ""));
        assert!(diags.is_empty(), "{diags}");
        proverb_core::check_program(&core.program).unwrap();
    }
}

#[test]
fn a_shared_field_hold_proves_only_the_projection_it_borrows() {
    let source = include_str!("shared-match-field.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for name in ["left", "ordered"] {
        assert!(
            core.program
                .fns
                .iter()
                .find(|f| f.name == name)
                .unwrap()
                .typed_postcondition
                .is_some()
        );
    }
    let (_, sibling) = elaborate(&source.replace("let value = &p.left;", "let value = &p.right;"));
    assert!(sibling.contains("error[P0312]"), "{sibling}");
    let overlapping = rejected(&source.replace("p.right = 42u32;", "p.left = 42u32;"));
    assert!(overlapping.contains("P0243"), "{overlapping}");
}

#[test]
fn ordered_borrowed_bindings_separate_the_tested_value_from_the_current_place() {
    let source = include_str!("ordered-borrow-binding.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for name in ["read", "fallthrough"] {
        assert!(
            core.program
                .fns
                .iter()
                .find(|f| f.name == name)
                .unwrap()
                .typed_postcondition
                .is_some()
        );
    }
    let (_, held) = elaborate(&source.replace("{ slot = 42u32; slot }", "{ n = 42u32; slot }"));
    assert!(
        held.contains("error[P0307]") && held.contains("`slot`, an alias of `n`"),
        "{held}"
    );
}

#[test]
fn a_borrowed_match_binding_holds_the_place_until_its_arm_exits() {
    let source = include_str!("borrowed-match-binding.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    for name in ["replace", "read"] {
        let f = core.program.fns.iter().find(|f| f.name == name).unwrap();
        assert!(f.typed_postcondition.is_some());
    }
    proverb_core::check_program(&core.program).unwrap();
    let (_, overlapping) = elaborate(&source.replace("slot = 42u32;", "n = 42u32;"));
    assert!(
        overlapping.contains("error[P0307]") && overlapping.contains("`slot`, an alias of `n`"),
        "{overlapping}"
    );
    let (_, stale) =
        elaborate(&source.replace("key(final(n)) === key(42)", "key(final(n)) === key(n)"));
    assert!(stale.contains("error[P0312]"), "{stale}");
}

#[test]
fn a_scalar_arm_binding_keeps_its_value_when_the_scrutinee_is_overwritten() {
    let source = include_str!("scalar-arm-bindings.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let capture = core
        .program
        .fns
        .iter()
        .find(|f| f.name == "capture")
        .unwrap();
    assert!(capture.typed_postcondition.is_some());
    proverb_core::check_program(&core.program).unwrap();
    let (_, stale) = elaborate(&source.replace("prove(saved === before)", "prove(saved === n)"));
    assert!(
        stale.contains("error[P0312]: cannot prove `(saved === n)`"),
        "{stale}"
    );
}

#[test]
fn guarded_payloads_retain_their_match_time_identity() {
    let source = include_str!("guard-binding-isolation.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let changed = rejected(&source.replace("ready(&s)", "{ s = Sample::Value(7); false }"));
    assert!(changed.contains("P0243"), "{changed}");
    let (_, moved) = elaborate(
        &source
            .replace("s: &Sample", "s: Sample")
            .replace("ready(&s)", "ready(s)"),
    );
    assert!(
        moved.contains("changing or moving a non-Copy payload in a match guard"),
        "{moved}"
    );
}

#[test]
fn a_nested_linear_match_transfers_its_payload_exactly_once() {
    let source = include_str!("nested-linear-match.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let arm = "Delivery::Boxed(Reading::Later(t)) => t,";
    let (moved, diagnostics) =
        elaborate(&source.replace(arm, "Delivery::Boxed(Reading::Later(t)) => unpack(d),"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let error = proverb_core::check_program(&moved.program).unwrap_err();
    assert!(error.to_string().contains("not whole: d"), "{error}");
    let (_, diagnostics) =
        elaborate(&source.replace(arm, "Delivery::Boxed(Reading::Later(_)) => unpack(d),"));
    assert!(
        diagnostics.contains("needs the whole non-Copy place"),
        "{diagnostics}"
    );
    // Failure would still need the original Reading for finish(rest).
    let (_, diagnostics) =
        elaborate(&source.replace("Envelope::Item(Reading::Ready(next)) => next,", ""));
    assert!(
        diagnostics.contains("nested non-Copy enum payload across a guard"),
        "{diagnostics}"
    );
    let (bad, diagnostics) =
        elaborate(&source.replace("Ready(t)) => t,", "Ready(t)) => { let other = t; t },"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let error = proverb_core::check_program(&bad.program).unwrap_err();
    assert!(error.to_string().contains("not whole"), "{error}");
}

#[test]
fn a_guard_that_changes_what_its_match_tests_is_rejected() {
    // `ops.match.order`: a guard sees the scrutinee and the arm's bindings
    // as shared borrows. These were once accepted, with the guard working
    // on a private copy or the arms after it matching the old value.
    for source in [
        r#"
        #[derive(!Discard)] enum Ticket { Seat(u32), Row(u32) }
        fn read(t: Ticket) -> u32 { match t { Ticket::Seat(n) => n, Ticket::Row(n) => n } }
        fn choose(t: Ticket, take: bool) -> u32 {
            match t { Ticket::Seat(mut n) if { n = 42; take } => n, _ => read(t) }
        }"#,
        r#"
        fn effects(n: &mut u32, pick: bool) -> u32 {
            match &mut n { 3 if { n = 9u32; pick } => 2u32, v => v }
        }"#,
        r#"
        fn failed(n: &mut u32) -> u32 {
            match &mut n { slot if { slot = 42u32; false } => 0u32, current => current }
        }"#,
        r#"
        enum Reading { Pair(u32, u32), Empty }
        fn replace(r: &mut Reading) -> u32 {
            match &mut r { Reading::Empty if { r = Reading::Pair(6, 7); false } => 1, _ => 3 }
        }"#,
        r#"
        #[derive(!Discard)] struct Ticket { seat: u32 }
        fn consume(t: Ticket) -> u32 { let Ticket { seat } = t; seat }
        fn reset(t: &mut Ticket) -> bool { t.seat = 0; false }
        fn restore(mut t: Ticket) -> u32 {
            match t { Ticket { seat: 1 } if reset(&mut t) => consume(t), _ => consume(t) }
        }"#,
    ] {
        let diagnostics = rejected(source);
        assert!(diagnostics.contains("P0243"), "{source}\n{diagnostics}");
    }
}

#[test]
fn an_exclusive_reborrow_restores_its_last_value_to_typed_contracts() {
    let source = include_str!("exclusive-writeback.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let change = core
        .program
        .fns
        .iter()
        .find(|f| f.name == "change")
        .unwrap();
    assert!(change.typed_postcondition.is_some());
    proverb_core::check_program(&core.program).unwrap();

    let (_, stale) = elaborate(&source.replace("key(r) === key(42)", "key(r) === key(n)"));
    assert!(stale.contains("error[P0312]"), "{stale}");
    let (_, held) = elaborate(&source.replace("inner = 42u32;", "inner = 42u32; prove(n === n);"));
    assert!(
        held.contains("error[P0307]: `n` is used while `outer`, an alias of `n`, lasts"),
        "{held}"
    );
}

#[test]
fn inspecting_nested_tags_by_mutable_borrow_requires_exclusive_access_in_core() {
    let source = "
enum Light { On, Off }
enum Device { Signal(Light) }
fn observe(x: &mut Device) -> u32 {
    match &mut x { Device::Signal(Light::On) => 42, _ => 0 }
}";
    let (mut core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let observer = core
        .program
        .fns
        .iter_mut()
        .find(|f| f.name == "observe")
        .unwrap();
    observer.params[0].mode = proverb_core::Mode::Shr;
    let err = proverb_core::check_program(&core.program).unwrap_err();
    assert!(
        err.to_string().contains("&mut of a place held by &"),
        "{err}"
    );
}

#[test]
fn inspecting_nested_tags_keeps_the_owner_and_the_captured_equation() {
    let source = r#"
#[derive(Copy)]
enum Signal { On, Off }
#[derive(!Discard)]
enum Envelope { Packet(Signal) }
fn confirm(mut x: Envelope) -> Envelope {
    match x {
        h: Envelope::Packet(Signal::On) => { prove(x === Envelope::Packet(Signal::On)) by h; },
        _ => {},
    };
    x
}
"#;
    for subject in ["x", "&x", "&mut x"] {
        let source = source.replace("match x", &format!("match {subject}"));
        let (good, diagnostics) = elaborate(&source);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&good.program).unwrap();
        let (_, diagnostics) = elaborate(&source.replace("On)) by h", "Off)) by h"));
        assert!(diagnostics.contains("error[P0200]"), "{diagnostics}");
    }
}

#[test]
fn a_shared_pattern_proof_carries_the_selected_payload() {
    let source = r#"#[derive(Copy)] enum Reading { Sample(u32), Empty }
fn view(x: &Reading) -> u32 {
    match &x {
        h: Reading::Sample(n) => { prove(x === Reading::Sample(n)) by h; n },
        Reading::Empty => 0,
    }
}
fn main() -> u32 { let x = Reading::Sample(42); view(&x) }
"#;
    let (program, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&program.program).unwrap();
    let (_, diagnostics) = elaborate(&source.replace("Sample(n)) by h", "Sample(0)) by h"));
    assert!(diagnostics.contains("P0200"), "{diagnostics}");
}

#[test]
fn explicit_receiver_never_lowers_as_an_argument_of_the_method_owner() {
    let source = r#"
struct Bag {}
struct Handle {}
impl Bag { fn identity(self: Self) -> Bag { self } }
fn main() -> u32 { let b = Bag::identity(Bag {}); 42 }
"#;
    let (accepted, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&accepted.program).unwrap();

    let wrapped = source
        .replace("self: Self) -> Bag", "self: Handle) -> Handle")
        .replace("identity(Bag {})", "identity(Handle {})");
    let (_, diagnostics) = elaborate(&wrapped);
    assert!(diagnostics.contains("Deref target"), "{diagnostics}");
}

#[test]
fn indexed_match_borrows_require_bounds_and_exclude_overlapping_access() {
    let source = include_str!("indexed-match-holds.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let (unbounded, diagnostics) = elaborate(&source.replace("index < items.len()", "true"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let missing_bound = proverb_core::check_program(&unbounded.program).unwrap_err();
    assert!(
        format!("{missing_bound:?}").contains("bound"),
        "{missing_bound:?}"
    );
    let (_, conflict) =
        elaborate(&source.replace("cell => { cell = 42u32; }", "cell => { a[i] = 42u32; }"));
    assert!(conflict.contains("error[P0307]"), "{conflict}");
}

#[test]
fn mutable_field_match_arms_check_access_until_release() {
    let source = include_str!("mutable-field-match.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let changed = rejected(&source.replace("p.remaining = 7u32; false", "p.value = 1u32; false"));
    assert!(changed.contains("P0243"), "{changed}");
    let (_, conflict) =
        elaborate(&source.replace("p.remaining = 7u32; false", "let snapshot = p; false"));
    assert!(conflict.contains("error[P0307]"), "{conflict}");
}

#[test]
fn exclusive_field_models_restore_only_the_last_value_in_each_field() {
    let source = include_str!("exclusive-field-model.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for (from, to) in [
        ("flag = true;", "flag = false;"),
        ("right = old;", "right = left;"),
    ] {
        let (_, stale) = elaborate(&source.replace(from, to));
        assert!(stale.contains("error[P0312]"), "{stale}");
    }
}

#[test]
fn releasing_one_shared_field_reader_keeps_the_other_active() {
    let source = include_str!("exclusive-field-model.prvb");
    let (_, conflict) = elaborate(&source.replace("    sink = a;", "    p.first = a;"));
    assert!(conflict.contains("error[P0307]"), "{conflict}");
    let (_, stale) = elaborate(&source.replace("let field = &p.first;", "let field = &p.second;"));
    assert!(stale.contains("error[P0312]"), "{stale}");
}

#[test]
fn proofs_in_a_shared_scalar_return_arm_need_to_hold_on_every_path() {
    let source = include_str!("common-match-return.prvb");
    let (elab, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&elab.program).unwrap();
    let (_, conditional) = elaborate(&source.replace(
        "value = 42u32; prove(value === 42);",
        "prove(value === 9); value = 42u32;",
    ));
    assert!(conditional.contains("error[P0312]"), "{conditional}");
}

#[test]
fn a_branch_inside_an_open_record_retains_its_own_field_models() {
    let source = include_str!("open-record-branch.prvb");
    let (elab, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&elab.program).unwrap();
    for stale in [
        source.replace("else { slot = v; }", "else { slot = u; }"),
        source.replace("sibling = u;", "sibling = v;"),
        source.replace("flag = b;", "flag = true;"),
    ] {
        let (_, diagnostics) = elaborate(&stale);
        assert!(diagnostics.contains("error[P0312]"), "{diagnostics}");
    }
}

#[test]
fn field_comparisons_use_the_current_sibling_and_check_each_match_write() {
    let source = include_str!("open-record-comparison.prvb");
    let (elab, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&elab.program).unwrap();
    for stale in [
        source.replace("other = n;", "other = 7u32;"),
        source.replace("p.second == 7u32 {", "p.keep == 7u32 {"),
        source.replace("item => { item = 42u32; }", "item => { item = 11u32; }"),
    ] {
        let (_, diagnostics) = elaborate(&stale);
        assert!(diagnostics.contains("error[P0312]"), "{diagnostics}");
    }
}

#[test]
fn implications_in_scalar_contracts_and_local_proofs_reach_the_kernel() {
    let source = include_str!("implication-contracts.prvb");
    let (elab, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&elab.program).unwrap();
    for invalid in [
        source.replace("if n == 7u32", "if n == 8u32"),
        source.replace("require(selected, true)", "require(6u32, true)"),
        source.replace("require(selected, true)", "require(selected, false)"),
        source.replace(
            "prove!((n === 7) ==> (n === 7))",
            "prove!((n === 8) ==> (n === 7))",
        ),
    ] {
        let (elab, diagnostics) = elaborate(&invalid);
        assert!(
            elab.diags
                .iter()
                .any(|(_, d)| d.code == proverb_elab::codes::PROOF_NOT_FOUND),
            "{diagnostics}"
        );
    }
}

#[test]
fn explicit_computation_uses_conversion_and_the_opened_definitions_only() {
    let source = include_str!("../../resolve/tests/ui/proof-procedure/app/main.prvb");
    let (elab, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&elab.program).unwrap();
    for invalid in [
        source.replace(
            "rewrite identity(n) => n using prove!(identity(n) === unfold!(identity(n)));",
            "",
        ),
        source.replace("by (compute)", "by compute"),
        source.replace("2 + 5 === 7", "2 + 5 === 8"),
    ] {
        let (elab, diagnostics) = elaborate(&invalid);
        assert!(
            elab.diags
                .iter()
                .any(|(_, d)| d.code == proverb_elab::codes::PROOF_NOT_FOUND),
            "{diagnostics}"
        );
        assert!(diagnostics.contains("by compute"), "{diagnostics}");
    }
}

#[test]
fn borrowing_a_nested_enum_through_a_reference_requires_its_capability() {
    let source = include_str!("shared-nested-projection.prvb");
    let (good, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&good.program).unwrap();

    let (_, diagnostics) = elaborate(&source.replace("needs(&Alive(k))", ""));
    assert!(
        !diagnostics.is_empty() && diagnostics.contains("Alive"),
        "{diagnostics}"
    );
}

#[test]
fn selecting_a_generic_enum_from_a_shared_array_checks_bounds_and_class_descent() {
    let source = include_str!("borrowed-array-projection.prvb");
    let (mut lowered, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let program = &mut lowered.program;
    proverb_core::check_program(program).unwrap();

    let table = program
        .generics
        .structs
        .iter_mut()
        .find(|s| s.definition.name == "Table")
        .unwrap();
    let (_, rows) = &mut table.definition.fields[0];
    let proverb_core::Ty::Array(entry, _) = rows else {
        panic!("expected array field")
    };
    let proverb_core::Ty::Apply(_, arguments, _) = entry.as_mut() else {
        panic!("expected enum element")
    };
    // Table<T> would now contain an Entry<Table<T>> by value.
    arguments[0] = proverb_core::Ty::Apply(
        "Table".into(),
        vec![proverb_core::Ty::Param("T".into())],
        vec![],
    );
    let error = proverb_core::generics::termination::check(program).unwrap_err();
    assert!(
        error.contains("cycle without size-change descent"),
        "{error}"
    );

    let (unchecked, diagnostics) = elaborate(&source.replace("i < 2usize", "true"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let error = proverb_core::check_program(&unchecked.program).unwrap_err();
    assert!(error.to_string().contains("bound"), "{error}");
}

#[test]
fn shared_accessor_temporaries_live_as_long_as_their_dependent_borrow() {
    let source = r#"
        struct Pair { value: u32 }
        fn identity(pair: &Pair) -> &Pair { pair }
        fn field(pair: &Pair) -> &u32 { pair.value }
        fn main() -> u32 {
            let mut pair = Pair { value: 7u32 };
            let old = field(&pair);
            { let kept = &field(&identity(&pair)); let seen = kept; }
            pair.value = 42u32;
            if old == 7u32 { field(&pair) } else { 0u32 }
        }
    "#;
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let conflicting = source.replace("let seen = kept;", "pair.value = 8u32; let seen = kept;");
    let (_, diagnostics) = elaborate(&conflicting);
    assert!(diagnostics.contains("is changed while"), "{diagnostics}");
}

#[test]
fn shared_element_accessors_require_a_bound_in_the_body_and_at_the_call() {
    let source = include_str!("shared-accessor-element.prvb");
    let slice = include_str!("shared-accessor-slice-element.prvb");
    for (bad, expected) in [
        (
            slice.replace("1usize..3usize", "1usize..2usize"),
            "cannot prove",
        ),
        (
            source.replace("@(index < 2usize)", "@(index < 3usize)"),
            "in bounds",
        ),
        (
            source.replace("index = 1usize", "index = 2usize"),
            "cannot prove",
        ),
        (
            source.replace("values[index]", "values[2usize]"),
            "in bounds",
        ),
    ] {
        let (core, diagnostics) = elaborate(&bad);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        let error = proverb_core::check_program(&core.program).unwrap_err();
        assert!(error.to_string().contains(expected), "{error}");
    }
}

#[test]
fn shared_payload_guarantee_identifies_the_returned_field() {
    let source = include_str!("generic-shared-accessor-payload.prvb");
    let wrong = source.replace(
        "Packet::Pair(_, second) => second",
        "Packet::Pair(first, _) => first",
    );
    let (elab, diagnostics) = elaborate(&wrong);
    assert!(
        elab.diags
            .iter()
            .any(|(_, d)| d.code == proverb_elab::codes::PROOF_NOT_FOUND),
        "{diagnostics}"
    );
}

#[test]
fn shared_enum_extraction_checks_both_sides_of_the_call() {
    let source = include_str!("shared-enum-extraction.prvb");
    for wrong in [
        source.replace(
            "let slot = Slot::Full(7u32);",
            "let slot: Slot<u32> = Slot::Empty;",
        ),
        source.replace("= Outcome::Error(42u32);", "= Outcome::Value(true);"),
        source.replace("Slot::Empty => false", "Slot::Empty => true"),
        source.replace("::Full(one)", "::Full(error)"),
    ] {
        let (elab, diagnostics) = elaborate(&wrong);
        assert!(
            elab.diags
                .iter()
                .any(|(_, d)| d.code == proverb_elab::codes::PROOF_NOT_FOUND),
            "{diagnostics}"
        );
    }
}

#[test]
fn shared_accessor_keeps_the_explicit_proof_with_its_call() {
    let source = r#"fn select<T: ?Discard>(x: &T, b: bool, h: @(b === true)) -> (r: &T)
    gives(@(r === x)) { x }
fn main() -> u32 {
    let x = 42u32;
    let h = prove!(true === true);
    let a = &select(&x, true, h);
    prove!(a === x);
    a
}
"#;
    let (elab, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&elab.program).unwrap();
}

#[test]
fn exchanging_linear_values_distinguishes_entry_and_final_contents() {
    let source = include_str!("generic-linear-exchange.prvb");
    for wrong in [
        source.replacen("@(old === slot)", "@(old === incoming)", 1),
        source.replace("@(final(a) === b)", "@(final(a) === a)"),
        source.replace(
            "exchange(&mut slot, incoming)",
            "let moved = exchange(&mut slot, incoming); exchange(&mut slot, moved)",
        ),
    ] {
        let (elab, diagnostics) = elaborate(&wrong);
        assert!(
            elab.diags
                .iter()
                .any(|(_, d)| d.code == proverb_elab::codes::PROOF_NOT_FOUND),
            "{diagnostics}"
        );
    }
}

#[test]
fn record_pattern_proofs_distinguish_an_entry_value_from_a_moved_parent() {
    let source = include_str!("typed-linear-destruct.prvb");
    for wrong in [
        source.replace("prove!(row === original_row)", "prove!(row === 42)"),
        source.replace("prove!(row === original_row)", "prove!(row === t.row)"),
    ] {
        let (elab, diagnostics) = elaborate(&wrong);
        assert!(!elab.diags.is_empty(), "{diagnostics}");
    }
}

#[test]
fn sibling_tag_decisions_keep_the_missing_combination_and_shadowed_proof_checks() {
    let source = include_str!("sibling-tag-match.prvb");
    for omitted in [
        "Pair::Both(_, Side::Right) => 21,",
        "Wrapper::Inner(Pair::Both(Side::Right, Side::Right)) => 42,",
    ] {
        let incomplete = source.replace(omitted, "");
        let resolved =
            proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&incomplete));
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert!(checked.render(&resolved).contains("P0214"));
    }
    let shadowed = source.replace("Pair::Both(_, Side::Right) => 21,", "Pair::Both(_, Side::Right) => 21, Pair::Both(Side::Right, Side::Right) => { prove!(false); 1 },");
    let diagnostics = rejected(&shadowed);
    assert!(diagnostics.contains("P0241"), "{diagnostics}");
}

#[test]
fn mutable_enum_bindings_exclude_the_parent_and_require_replacement() {
    let source = include_str!("mutable-enum-binding.prvb");
    for (change, code) in [
        (
            source.replace("b = a;", "owner = Pair::Empty; b = a;"),
            "P0307",
        ),
        (source.replace("value = incoming; old", "old"), "P0309"),
        (
            source.replace(
                "p === Wrapped<T>::Full(old)",
                "p === Wrapped<T>::Full(incoming)",
            ),
            "P0312",
        ),
        (
            source.replace(
                "final(p) === Wrapped<T>::Full(incoming)",
                "final(p) === Wrapped<T>::Full(old)",
            ),
            "P0312",
        ),
    ] {
        let (_, diagnostics) = elaborate(&change);
        assert!(diagnostics.contains(code), "{diagnostics}");
    }
}

#[test]
fn mutable_payload_accessor_keeps_the_owner_exclusive_until_restored() {
    let source = include_str!("mutable-accessor-payload.prvb");
    for (change, code) in [
        (
            source.replace(
                "let mut p = Slot::Full(Ticket { code: 7u32 });",
                "let mut p: Slot<Ticket> = Slot::Empty;",
            ),
            "P0312",
        ),
        (
            source.replace("let saved = view;", "let duplicate = p; let saved = view;"),
            "P0307",
        ),
        (source.replace("Full(final(out))", "Full(out)"), "P0312"),
        (source.replace("Full(next)))", "Full(old)))"), "P0312"),
        (
            source.replace("p === Slot<T>::Full(old)", "p === Slot<T>::Full(next)"),
            "P0312",
        ),
        (
            source.replace(
                "final(p) === Slot<T>::Full(final(out))",
                "final(out) === final(out)",
            ),
            "P0312",
        ),
        (
            source.replace(
                "p === Slot<T>::Full(out)",
                "p === Slot<T>::Full(final(out))",
            ),
            "P0312",
        ),
        (source.replace("view = next;", ""), "P0309"),
    ] {
        let (_, diagnostics) = elaborate(&change);
        assert!(diagnostics.contains(code), "{diagnostics}");
    }
}

#[test]
fn mutable_accessor_yield_proofs_require_a_current_field_and_a_public_guarantee() {
    let source = include_str!("mutable-accessor-yield.prvb");
    for changed in [
        source.replace("@(p === Packet::Full(out)), ", ""),
        source.replace(
            "prove(before === Packet::Full(v));",
            "v = 11u32; prove(before === Packet::Full(v));",
        ),
    ] {
        let (_, diagnostics) = elaborate(&changed);
        assert!(diagnostics.contains("P0312"), "{diagnostics}");
    }
    let reordered = source.replace(
        "@(p === Packet::Full(out)), @(final(p) === Packet::Full(final(out)))",
        "@(final(p) === Packet::Full(final(out))), @(p === Packet::Full(out))",
    );
    let (_, diagnostics) = elaborate(&reordered);
    assert!(diagnostics.is_empty(), "{diagnostics}");
}

#[test]
fn accessor_with_an_owned_input_must_prove_its_release_contract() {
    let source = include_str!("accessor-owned-input.prvb");
    for changed in [
        source.replace("Full(final(out))", "Full(next)"),
        source.replace(
            "let mut p: Slot<Ticket> = Slot::Empty;",
            "let mut p = Slot::Full(Ticket { code: 3u32 });",
        ),
    ] {
        let (_, diagnostics) = elaborate(&changed);
        assert!(diagnostics.contains("P0312"), "{diagnostics}");
    }
}

#[test]
fn inserted_value_proof_depends_on_the_stored_field_and_public_contract() {
    let source = include_str!("accessor-inserted-value.prvb");
    for changed in [
        source.replace("@(out === next), ", ""),
        source.replace("prove(v === 7);", "prove(v === 8);"),
    ] {
        let (_, diagnostics) = elaborate(&changed);
        assert!(diagnostics.contains("P0312"), "{diagnostics}");
    }
}

#[test]
fn conditional_accessor_checks_both_entry_tags_and_discard_evidence() {
    let source = include_str!("accessor-conditional-initialization.prvb");
    for (changed, code) in [
        (source.replace("out === v", "out === next"), "P0312"),
        (
            source
                .replace("Slot<T> { Empty", "Slot<T: ?Discard> { Empty")
                .replace("get_or_put<T>", "get_or_put<T: ?Discard>"),
            "P0320",
        ),
    ] {
        let (_, diagnostics) = elaborate(&changed);
        assert!(diagnostics.contains(code), "{diagnostics}");
    }
}

#[test]
fn boolean_payload_patterns_check_each_result_against_the_declared_contract() {
    let source = include_str!("sibling-bool-match.prvb");
    for wrong in [
        source.replace("Flags::Empty => 0,", "Flags::Empty => 1,"),
        source.replace("Both(true, false) => 3,", "Both(true, false) => 2,"),
    ] {
        let (_, diagnostics) = elaborate(&wrong);
        assert!(diagnostics.contains("P0312"), "{diagnostics}");
    }
}

#[test]
fn failed_guard_keeps_the_non_discardable_parent_live() {
    let source = include_str!("guarded-place-transfer.prvb");
    let (positive, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&positive.program).unwrap();
    let (negative, diagnostics) = elaborate(&source.replace("-> (r: u32) gives(@(match t { Ticket::Seat(n) => r === n, Ticket::Row(n) => r === n }))", "-> u32").replace("_ => redeem(t)", "_ => 0"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let message = proverb_core::check_program(&negative.program)
        .unwrap_err()
        .to_string();
    assert!(
        message.contains("t still holds a value that cannot be discarded"),
        "{message}"
    );
}

#[test]
fn provisional_generic_payload_cannot_be_consumed_by_its_guard() {
    let source = include_str!("guarded-generic-transfer.prvb");
    let changed = source
        .replace("inspect<T: ?Discard>(t: &T", "inspect<T: ?Discard>(t: T")
        .replace("inspect(&t", "inspect(t");
    let (_, diagnostics) = elaborate(&changed);
    assert!(diagnostics.contains("P0308"), "{diagnostics}");
}

#[test]
fn later_guard_cannot_move_its_provisional_payload() {
    let source = include_str!("ordered-guard-transfer.prvb");
    let changed = source
        .replace(
            "fn collect",
            "fn transfer<T: ?Discard>(t: T) -> T { t }\nfn collect",
        )
        .replace(
            "inspect(&b, second)",
            "{ let moved = transfer(b); inspect(&moved, second) }",
        );
    let (_, diagnostics) = elaborate(&changed);
    assert!(diagnostics.contains("P0308"), "{diagnostics}");
}

#[test]
fn guarded_place_evidence_names_the_tested_parent_and_payload() {
    let source = include_str!("guarded-place-evidence.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    // a name is not in scope in its arm's guard, so only the body can use it,
    // after the payload moved (`ops.match.named`)
    let moved = source.replace("prove(h === h)", "prove(t === Ticket::Seat(n) && go) by h");
    let (_, errors) = elaborate(&moved);
    assert!(errors.contains("P0303"), "{errors}");
}

#[test]
fn a_mutable_arm_binding_still_borrows_its_noncopy_payload_in_the_guard() {
    let source = include_str!("mutable-after-guard.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let wrong = source.replace(
        "if ready(&ticket, accept)",
        "if { ticket.seat = 10; accept }",
    );
    let diagnostics = rejected(&wrong);
    assert!(diagnostics.contains("P0243"), "{diagnostics}");
}

#[test]
fn a_bound_equality_checks_its_contract_and_keeps_the_left_shared() {
    let source = include_str!("partial-eq-dispatch.prvb");
    let check = |text: &str| {
        let mut sources = PackageSource::from_example(text);
        sources
            .iter_mut()
            .find(|p| p.name == "std")
            .unwrap()
            .standard = true;
        let resolved = resolve(sources);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
        elaborated.render(&resolved)
    };

    let wrong = source.replace("self.code == other.code", "self.code != other.code");
    let diagnostics = check(&wrong);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");

    let wrong_field = source.replace(
        "self.payload == other.payload",
        "self.payload == self.payload",
    );
    let diagnostics = check(&wrong_field);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");

    let overlaps = source.replace(
        "fn main() -> u32 {",
        "fn invalid<T: Compare + Copy>(mut a: T, next: T) -> bool { a == { a = next; next } }
fn main() -> u32 {",
    );
    let diagnostics = check(&overlaps);
    assert!(
        diagnostics.contains("P0307") && diagnostics.contains("an alias of `a` by `&`"),
        "{diagnostics}"
    );
}

#[test]
fn an_implementation_model_keeps_its_parameters_distinct() {
    let source = include_str!("parametric-implementation-model.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let wrong = source.replace("a.second === b.second", "a.first === b.second");
    let (_, diagnostics) = elaborate(&wrong);
    assert!(diagnostics.contains("P0200"), "{diagnostics}");
}

#[test]
fn a_typed_requirement_uses_the_actual_shared_field_argument() {
    let source = r#"
        struct Record { important: u32, ignored: u32 }
        fn demand(n: &u32) needs(@(model!(n) === 42)) {}
        fn pass(a: &Record) needs(@(model!(a.important) === 42)) { demand(&a.important); }
        fn main() -> u32 {
            let a = Record { important: 42, ignored: 0 };
            pass(&a);
            42
        }
    "#;
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let wrong = source.replace("demand(&a.important)", "demand(&a.ignored)");
    let (_, diagnostics) = elaborate(&wrong);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn logical_equivalence_calls_the_selected_relation() {
    let source = r#"
        use std::logical::PartialEquiv;
        #[derive(Logical, Copy)]
        enum Flag { On, Off }
        impl PartialEquiv for Flag {
            logic fn equiv(a: Self, b: Self) -> Prop { 0 === 0 }
        }
        logic fn same(a: Flag, b: Flag, h: @(a == b)) -> @(Flag::equiv(a,b)) { h }
        logic fn apart(a: Flag, b: Flag, h: @(a != b)) -> @(!Flag::equiv(a,b)) { h }
        logic fn generic<T: Logical + Copy + PartialEquiv>(a:T,b:T,h:@(a == b))->@(T::equiv(a,b)) { h }
        logic fn related<T: Logical + Copy + PartialEquiv>(a:T,b:T)->Prop { a == b }
        logic fn natural(a: Nat, b: Nat) -> Prop { related<Nat>(a,b) }
        logic fn flags(a: Flag, b: Flag) -> Prop { related<Flag>(a,b) }
    "#;
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let (_, diagnostics) = elaborate(&source.replace("@(Flag::equiv(a,b))", "@(a === b)"));
    assert!(!diagnostics.is_empty());
}

#[test]
fn logical_equivalence_on_a_structural_model() {
    let source = r#"
        use std::logical::{PartialEquiv, ModelOf};
        struct Record { key: u32, ignored: u32 }
        impl PartialEquiv for ModelOf<Record> {
            logic fn equiv(a: Self, b: Self) -> Prop { a.key === b.key }
        }
        logic fn compare(a: ModelOf<Record>, b: ModelOf<Record>) -> Prop { a == b }
        struct Pair<T> { key: T, ignored: u32 }
        impl<T: PartialEq> PartialEquiv for ModelOf<Pair<T>> {
            logic fn equiv(a: Self, b: Self) -> Prop { a.key == b.key }
        }
        logic fn pairs(a: ModelOf<Pair<u32>>, b: ModelOf<Pair<u32>>) -> Prop { a == b }
    "#;
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn logical_equivalence_follows_partial_eq_on_the_model() {
    let source = r#"
        use std::logical::ModelOf;
        logic fn same<T: PartialEq>(a: ModelOf<T>, b: ModelOf<T>) -> Prop { a == b }
        logic fn ints(a: Nat, b: Nat) -> Prop { same<u32>(a, b) }
        logic fn options(a: ModelOf<Option<u32>>, b: ModelOf<Option<u32>>) -> Prop { a == b }
    "#;
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let (_, diagnostics) = elaborate(&source.replace("T: PartialEq", "T"));
    assert!(diagnostics.contains("PartialEquiv"), "{diagnostics}");
}

#[test]
fn logical_equivalence_exact_bound_permits_sameness() {
    let source = r#"
        use std::logical::{ExactEquiv, Equiv};
        logic fn exact<T: Logical + Copy + ExactEquiv>(a:T,b:T,h:@(a == b))->@(a === b) { h }
        logic fn converse<T: Logical + Copy + ExactEquiv>(a:T,b:T,h:@(a === b))->@(a == b) { h }
    "#;
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let (_, diagnostics) = elaborate(&source.replace("+ ExactEquiv", "+ Equiv"));
    assert!(!diagnostics.is_empty());
    let bad = format!(
        r#"{source}
        use std::logical::PartialEquiv;
        #[derive(Logical, Copy)]
        enum Flag {{ On, Off }}
        impl PartialEquiv for Flag {{
            logic fn equiv(a: Self,b: Self) -> Prop {{ 0 === 0 }}
        }}
        impl Equiv for Flag {{}}
        logic fn wrong(a:Flag,b:Flag,h:@(a == b))->@(a === b) {{ exact<Flag>(a,b,h) }}
    "#
    );
    let (_, diagnostics) = elaborate(&bad);
    assert!(diagnostics.contains("ExactEquiv"), "{diagnostics}");
}

#[test]
fn logical_equivalence_derived_record() {
    let source = include_str!("../../../../litmus/gen-std/exact-point.accept.prvb").to_owned()
        + r#"
        logic fn exact<T: Logical + Copy + ExactEquiv>(a:T,b:T,h:@(a == b))->@(a === b) { h }
        logic fn recover(a:Point,b:Point,h:@(a == b))->@(a === b) { exact<Point>(a,b,h) }
        #[derive(Logical, Copy, PartialEquiv)]
        struct Pair { x: Nat, y: Nat }
        logic fn pairs(a:Pair,b:Pair)->Prop { a == b }
    "#;
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

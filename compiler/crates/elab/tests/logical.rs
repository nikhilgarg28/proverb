use proverb_core::proof_kernel::{CheckedLogicEnv, Term};
use proverb_resolve::{PackageSource, resolve};

#[test]
fn runtime_captures_use_the_declared_model_witness() {
    let source = include_str!("runtime-model-snapshot-capture.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let outdated = source.replace(
        "model!(input) === <T as View>::model(after)",
        "snap!(input) === before",
    );
    let (_, diagnostics) = elaborate(&outdated);
    assert!(
        diagnostics.contains("P0312") && diagnostics.contains("snap!(input) === before"),
        "{diagnostics}"
    );
    let outdated = source.replace(
        "model!(result) === <T as View>::model(after)",
        "snap!(result) === before",
    );
    let (_, diagnostics) = elaborate(&outdated);
    assert!(
        diagnostics.contains("P0312") && diagnostics.contains("snap!(result) === before"),
        "{diagnostics}"
    );
}

#[test]
fn a_runtime_contract_uses_the_snapshot_type_of_its_model_bound() {
    let source = include_str!("runtime-model-snapshot-bound.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let wrong = source.replace(
        "forward<Lamp>(lamp, reflexivity<Lamp>())",
        "forward<Lamp>(lamp, reflexivity<Byte>())",
    );
    let (_, diagnostics) = elaborate(&wrong);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("reflexivity<Byte>()"),
        "{diagnostics}"
    );
}

#[test]
fn generic_structural_models_use_the_associated_field_model() {
    let source = include_str!("generic-structural-model.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let raw_field = source.replace("-> ModelOf<T> { row.item }", "-> Snap<T> { row.item }");
    let (_, diagnostics) = elaborate(&raw_field);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("row.item"),
        "{diagnostics}"
    );

    let wrong_variant = source.replace("    Choice<T>::Here(item)\n}", "    Choice<T>::Empty\n}");
    let (_, diagnostics) = elaborate(&wrong_variant);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("unfold!(present<T>(item))"),
        "{diagnostics}"
    );
}

#[test]
fn structural_enums_compose_the_model_of_the_selected_payload() {
    let source = include_str!("enum-model-composition.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let wrong_tag = source.replace("{ Choice::Here(input) }", "{ input; Choice::Empty }");
    let (_, diagnostics) = elaborate(&wrong_tag);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");

    let raw_payload = source.replace("Choice::Here(lit) => lit", "Choice::Here(lit) => lit.blink");
    let (_, diagnostics) = elaborate(&raw_payload);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("lit.blink"),
        "{diagnostics}"
    );
}

#[test]
fn structural_records_compose_their_fields_declared_models() {
    let source = include_str!("record-model-composition.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let wrong = source.replace("    other;\n    input", "    input;\n    other");
    let (_, diagnostics) = elaborate(&wrong);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");

    let raw = source.replace("-> bool { p.lamp }", "-> Snap<Light> { p.lamp }");
    let (_, diagnostics) = elaborate(&raw);
    assert!(diagnostics.contains("P0200"), "{diagnostics}");
}

#[test]
fn model_of_a_bound_parameter_uses_its_associated_type() {
    let source = include_str!("model-bound-alias.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let wrong = source.replace(
        "-> ModelOf<T> { <T as View>::model(s) }",
        "-> Snap<T> { <T as View>::model(s) }",
    );
    let (_, diagnostics) = elaborate(&wrong);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("<T as View>::model(s)"),
        "{diagnostics}"
    );

    let associated = include_str!("snapshot-bearing-trait-bound.prvb")
        .replace(
            "use std::logical::Model;",
            "use std::logical::{Model, ModelOf};",
        )
        .replace("<B as Model>::M", "ModelOf<B>");
    let (checked, diagnostics) = elaborate(&associated);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();
}

#[test]
fn a_terminal_nested_arm_can_replace_its_mutable_scrutinee() {
    let source = include_str!("nested-mutable-terminal-fallback.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let overlap = source.replacen("Boxed::Item(_)) =>", "Boxed::Item(held)) =>", 1);
    let (_, diagnostics) = elaborate(&overlap);
    assert!(
        diagnostics.contains("P0307") && diagnostics.contains("while `held`"),
        "{diagnostics}"
    );
}

#[test]
fn a_fieldless_constructor_does_not_move_a_linear_place() {
    let source = include_str!("fieldless-linear-match.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let abandon = source.replace("match { ticket } {", "match ticket {");
    let resolved = resolve(PackageSource::from_example(&abandon));
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let core = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(core.diags.is_empty(), "{}", core.render(&resolved));
    let (_, diagnostic) = proverb_elab::check_core(&resolved, &core).unwrap();
    assert!(
        diagnostic
            .message
            .contains("redeem: at return, ticket still holds a value that cannot be discarded"),
        "{diagnostic:?}"
    );
}

#[test]
fn a_failed_nested_mutable_guard_keeps_the_updated_payload() {
    let source = include_str!("nested-mutable-payload-guard.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let early = source.replace(
        "value = 42u32; accept",
        "value = 42u32; if accept { return value; } false",
    );
    let (_, diagnostics) = elaborate(&early);
    assert!(diagnostics.is_empty(), "{diagnostics}");

    let stale = source.replace("prove(current === 42)", "prove(current === 7)");
    let resolved = resolve(PackageSource::from_example(&stale));
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let core = proverb_elab::elaborate(&resolved, &checked, 1);
    assert!(core.diags.is_empty(), "{}", core.render(&resolved));
    let (_, diagnostic) = proverb_elab::check_core(&resolved, &core).unwrap();
    assert_eq!(diagnostic.code, proverb_elab::codes::PROOF_NOT_FOUND);
    assert_eq!(
        diagnostic.primary.span.start as usize,
        stale.find("(current === 7)").unwrap()
    );

    let overlap = source.replace("prove(current === 42);", "x = Outer::Empty;");
    let (_, diagnostics) = elaborate(&overlap);
    assert!(
        diagnostics.contains("P0307") && diagnostics.contains("while `current`"),
        "{diagnostics}"
    );
    assert!(!diagnostics.contains("$match payload"), "{diagnostics}");
}

#[test]
fn a_nested_mutable_payload_restores_each_enclosing_enum() {
    let source = include_str!("nested-mutable-payload.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let stale = source.replace("prove(value === 42)", "prove(value === 7)");
    let (_, diagnostics) = elaborate(&stale);
    assert!(
        diagnostics.contains("P0312") && diagnostics.contains("value === 7"),
        "{diagnostics}"
    );

    let overlap = source.replace("value = 42u32;", "x = Outer::Empty; value = 42u32;");
    let (_, diagnostics) = elaborate(&overlap);
    assert!(
        diagnostics.contains("P0307") && diagnostics.contains("while `value`"),
        "{diagnostics}"
    );
    assert!(!diagnostics.contains("$match payload"), "{diagnostics}");
}

#[test]
fn a_failed_mutable_payload_guard_preserves_the_edit_for_the_next_arm() {
    let source = include_str!("mutable-payload-guard.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let early_return = source.replace(
        "value = 42u32; passes",
        "value = 42u32; if passes { return value; } false",
    );
    let (_, diagnostics) = elaborate(&early_return);
    assert!(diagnostics.is_empty(), "{diagnostics}");

    let stale = source.replace("prove(later === 42)", "prove(later === 7)");
    let (_, diagnostics) = elaborate(&stale);
    assert!(
        diagnostics.contains("P0312") && diagnostics.contains("later === 7"),
        "{diagnostics}"
    );

    let overlap = source.replace(
        "value = 42u32; passes",
        "slot = Slot::Empty; value = 42u32; passes",
    );
    let (_, diagnostics) = elaborate(&overlap);
    assert!(
        diagnostics.contains("P0307") && diagnostics.contains("while `value`"),
        "{diagnostics}"
    );
}

#[test]
fn captures_select_the_declared_model_and_keep_the_raw_snapshot() {
    let source = include_str!("custom-model-capture.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let wrong = source.replacen("    other;\n    input", "    input;\n    other", 1);
    let (_, diagnostics) = elaborate(&wrong);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");

    let no_snapshot = source.replace("snap!(output).blink", "model!(output).blink");
    let (_, diagnostics) = elaborate(&no_snapshot);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("model!(output).blink"),
        "{diagnostics}"
    );
}

#[test]
fn logical_equivalence_selects_the_standard_relation_without_using_identity() {
    let source = include_str!("logical-equivalence.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let wrong = source.replace("-> @(a == b) { h }", "-> @(a === b) { h }");
    let (_, diagnostics) = elaborate(&wrong);
    assert!(diagnostics.contains("P0200"), "{diagnostics}");

    let other_width = source.replace(
        "bounded_uses_identity(a: Snap<u8>, b: Snap<u8>",
        "bounded_uses_identity(a: Snap<u8>, b: Snap<u16>",
    );
    let (_, diagnostics) = elaborate(&other_width);
    assert!(diagnostics.contains("P0200"), "{diagnostics}");
}

#[test]
fn conditional_logical_witnesses_receive_the_bound_snapshot_type() {
    let source = include_str!("snapshot-bearing-trait-bound.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let wrong = source.replace("as Model>::model(s.second)", "as Model>::model(s.first)");
    let (_, diagnostics) = elaborate(&wrong);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("s.first"),
        "{diagnostics}"
    );
}

#[test]
fn generic_logical_witnesses_use_the_receiver_snapshot_parameters() {
    let source = include_str!("generic-receiver-snapshot-witness.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let wrong = source.replace("-> Out { s.second }", "-> Out { s.first }");
    let (_, diagnostics) = elaborate(&wrong);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("s.first"),
        "{diagnostics}"
    );
}

#[test]
fn opaque_enum_snapshots_use_the_actual_entry_payload_ranges() {
    let source = include_str!("opaque-enum-snapshot.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let looping = source.replace(
        "    let saved = snap!(packet);\n    prove(is_write(saved) === is_write(saved));",
        "    loop {\n        let saved = snap!(packet);\n\
         prove(is_write(saved) === is_write(saved));\n        break;\n    }",
    );
    let (checked, diagnostics) = elaborate(&looping);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let narrower = source.replace(
        "    let saved = snap!(packet);",
        "    prove(match packet { Packet::Read(byte) => byte <= 254, _ => true === true });\n\
         let saved = snap!(packet);",
    );
    let (_, diagnostics) = elaborate(&narrower);
    assert!(
        diagnostics.contains("byte <= 254") && !diagnostics.contains("without range evidence"),
        "{diagnostics}"
    );
}

#[test]
fn opaque_enum_snapshots_use_the_selected_target_width_for_payloads() {
    let template = include_str!("opaque-enum-snapshot.prvb")
        .replace("Packet<u8>", "Packet<usize>")
        .replace("Write(i8)", "Write(isize)");
    for (width, max, min) in [
        (32, "4294967295usize", "-2147483648isize"),
        (64, "18446744073709551615usize", "-9223372036854775808isize"),
    ] {
        let source = template.replace("255u8", max).replace("-128i8", min);
        let resolved = resolve(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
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
}

#[test]
fn opaque_enum_snapshots_use_nested_record_field_ranges() {
    let source = include_str!("nested-enum-snapshot.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let narrower = source.replace(
        "    let saved = snap!(packet);",
        "    prove(match packet { Packet::Read(row, _) => row.item.code <= 254, _ => true === true });\n\
         let saved = snap!(packet);",
    );
    let (_, diagnostics) = elaborate(&narrower);
    assert!(
        diagnostics.contains("P0312") && diagnostics.contains("row.item.code <= 254"),
        "{diagnostics}"
    );
}

#[test]
fn opaque_enum_call_results_have_ranges_for_the_actual_returned_model() {
    let source = include_str!("opaque-enum-call-snapshot.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let direct = include_str!("opaque-enum-snapshot.prvb");
    let result = direct
        .replace(
            "fn snapshot<T>(tag: T, packet: &Packet<u8>) {",
            "fn opaque(packet: Packet<u8>) -> Packet<u8> { packet }\n\
             fn snapshot<T>(tag: T, input: Packet<u8>) {\n    let packet = opaque(input);",
        )
        .replace(", &", ", ");
    let (checked, diagnostics) = elaborate(&result);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let looped = source
        .replacen("    let mut status = false;", "    loop {\n    let mut status = false;", 1)
        .replace(
            "    let packet = select(input, take_input, &mut status);",
            "    let fresh: Packet<Row<Leaf>> = Packet::Empty;\n    let packet = select(fresh, take_input, &mut status);",
        )
        .replace(
            "    prove(read_code(saved, fallback) === read_code(saved, fallback));",
            "    prove(read_code(saved, fallback) === read_code(saved, fallback));\n    break;\n    }\n    input;",
        );
    let (checked, diagnostics) = elaborate(&looped);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let narrower = source
        .replace(
            "take_input: bool) {",
            "take_input: bool) needs(@(match input { Packet::Read(row, _) => row.item.code <= 254, _ => true === true })) {",
        )
        .replace(
            "    prove(status === true);",
            "    prove(match packet { Packet::Read(row, _) => row.item.code <= 254, _ => true === true });",
        );
    let (_, diagnostics) = elaborate(&narrower);
    assert!(
        diagnostics.contains("P0312") && diagnostics.contains("row.item.code <= 254"),
        "{diagnostics}"
    );
}

#[test]
fn opaque_scalar_and_record_results_have_ranges_for_the_actual_returned_value() {
    let source = include_str!("opaque-field-call-snapshot.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    for (binding, goal) in [
        ("bounded", "byte <= 254"),
        ("saved", "row.item.code <= 254"),
    ] {
        let narrower = source
            .replace(
                "row_input: Row<Leaf>, use_input: bool) {",
                "row_input: Row<Leaf>, use_input: bool) needs(@(byte_input <= 254), @(row_input.item.code <= 254)) {",
            )
            .replace(
                &format!("    let {binding} = snap!("),
                &format!("    prove({goal});\n    let {binding} = snap!("),
            );
        let (_, diagnostics) = elaborate(&narrower);
        assert!(
            diagnostics.contains("P0312") && diagnostics.contains(goal),
            "{diagnostics}"
        );
    }
}

#[test]
fn opaque_call_result_ranges_use_the_selected_target_width() {
    let template = include_str!("opaque-field-call-snapshot.prvb").replace("u8", "usize");
    for (width, max) in [(32, "4294967295usize"), (64, "18446744073709551615usize")] {
        let source = template.replace("255usize", max);
        let resolved = resolve(PackageSource::from_example(&source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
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
}

#[test]
fn mutable_call_final_ranges_follow_the_current_places_in_formal_order() {
    let source = include_str!("opaque-mutable-final-snapshot.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let looped = r#"logic fn same(x: Snap<u8>) -> @(x === x) { _ }
fn overwrite(value: &mut u8) { value = 255u8; }

fn main() -> u32 {
    let mut byte = 0u8;
    loop {
        overwrite(&mut byte);
        let saved = snap!(byte);
        prove(saved === saved) by same(saved);
        break;
    }
    42
}
"#;
    let (checked, diagnostics) = elaborate(looped);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    for invalid in ["byte <= 1", "word <= 255"] {
        let source = source.replace(
            "    prove(answer === 42);",
            &format!("    prove({invalid});"),
        );
        let (_, diagnostics) = elaborate(&source);
        assert!(
            diagnostics.contains("P0312") && diagnostics.contains(invalid),
            "{diagnostics}"
        );
    }
}

#[test]
fn scalar_snapshot_contracts_preserve_entry_final_and_return_identity() {
    let source = include_str!("scalar-snapshot-contract.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let signed = source.replace("u8", "i8").replace("255i8", "-128i8");
    let (checked, diagnostics) = elaborate(&signed);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    for (width, max) in [(32, "4294967295usize"), (64, "18446744073709551615usize")] {
        let target_source = source.replace("u8", "usize").replace("255usize", max);
        let resolved = resolve(PackageSource::from_example(&target_source));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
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

    let wrong_input = source.replace("keep(&mut byte, value);", "keep(&mut byte, 0u8);");
    let (_, diagnostics) = elaborate(&wrong_input);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");

    let changed = source.replace(
        "gives(@(snap!(final!(out)) === snap!(out))) {}",
        "gives(@(snap!(final!(out)) === snap!(out))) { out = 255u8; }",
    );
    let (_, diagnostics) = elaborate(&changed);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn record_snapshot_contracts_keep_nested_field_identity() {
    let source = include_str!("record-snapshot-contract.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let mutates = source.replace(
        "gives(@(snap!(final!(out)) === snap!(out))) {}",
        "gives(@(snap!(final!(out)) === snap!(out))) { out.item = Leaf { code: 255u8, bias: -128i8 }; }",
    );
    let (_, diagnostics) = elaborate(&mutates);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");

    let wrong_input = source.replace(
        "keep(&mut current, &row);",
        "let other = Row { item: Leaf { code: 0u8, bias: 0i8 }, valid: true }; keep(&mut current, &other);",
    );
    let (_, diagnostics) = elaborate(&wrong_input);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn enum_snapshot_contracts_check_the_selected_variant_and_payload() {
    let source = include_str!("enum-snapshot-contract.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    for changed in [
        source.replace(
            "gives(@(snap!(final!(packet)) === snap!(packet))) {}",
            "gives(@(snap!(final!(packet)) === snap!(packet))) { packet = Packet::Empty; }",
        ),
        source.replace(
            "let expected = Packet::Read(42u8);",
            "let expected = Packet::Read(7u8);",
        ),
    ] {
        let (_, diagnostics) = elaborate(&changed);
        assert!(diagnostics.contains("P0312"), "{diagnostics}");
    }
}

#[test]
fn abstract_entry_snapshots_follow_the_selected_value() {
    let (checked, diagnostics) = elaborate(include_str!("abstract-entry-snapshot.prvb"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let (_, diagnostics) = elaborate("fn bad<T>(a: &T, b: &T) { prove(snap!(a) === snap!(b)); }");
    assert!(diagnostics.contains("P0312"), "{diagnostics}");

    let (_, diagnostics) = elaborate(
        "fn bad<T>(value: &mut T, replacement: T) {
             let before = snap!(value);
             value = replacement;
             prove(snap!(value) === before);
         }",
    );
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn constructed_generic_snapshots_preserve_payloads_and_tags() {
    let source = include_str!("constructed-generic-snapshots.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let wrong_payload = source.replace(
        "prove(item<T>(row_image) === original)",
        "prove(item<T>(row_image) === replacement)",
    );
    let (_, diagnostics) = elaborate(&wrong_payload);
    assert!(diagnostics.contains("P0200"), "{diagnostics}");

    let wrong_tag = source.replace(
        "let mut packet = Packet::Read(row);",
        "let mut packet = Packet::Write(row);",
    );
    let (_, diagnostics) = elaborate(&wrong_tag);
    assert!(diagnostics.contains("P0200"), "{diagnostics}");
}

#[test]
fn abstract_record_entry_snapshots_select_the_exact_field_and_version() {
    let source = include_str!("abstract-record-entry-snapshot.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    for (from, to, code) in [
        (
            "let selected = snap!(input.row.item);",
            "let selected = snap!(other.row.item);",
            "P0200",
        ),
        (
            "let selected = snap!(input.row.item);",
            "let selected = snap!(input.row.other);",
            "P0200",
        ),
        (
            "prove(snap!(slot.row.item) === replacement);",
            "prove(snap!(slot.row.item) === before);",
            "P0312",
        ),
    ] {
        let (_, diagnostics) = elaborate(&source.replace(from, to));
        assert!(diagnostics.contains(code), "{diagnostics}");
    }
}

#[test]
fn abstract_enum_entry_snapshots_require_the_actual_entry_value() {
    let source = include_str!("abstract-enum-entry-snapshot.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let wrong = source.replace("=== retained)", "=== other_image)");
    let (_, diagnostics) = elaborate(&wrong);
    assert!(diagnostics.contains("P0200"), "{diagnostics}");

    let (_, diagnostics) = elaborate(
        "enum Packet<T> { Full(T), Empty }
         fn stale<T>(slot: &mut Packet<T>) {
             let before = snap!(slot);
             slot = Packet::Empty;
             prove(snap!(slot) === before);
         }",
    );
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn matched_enum_snapshots_follow_the_selected_payload() {
    let source = include_str!("matched-enum-payload-snapshot.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let sibling = source.replace(
        "snap!(carried.left) === before",
        "snap!(carried.right) === before",
    );
    let (_, diagnostics) = elaborate(&sibling);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");

    let nested = "enum Packet<T> { Read(T), Empty }
        fn compare<T>(first: &Packet<T>, second: &Packet<T>) {
            match &first {
                Packet::Read(outer) => {
                    let saved = snap!(outer);
                    match &second {
                        Packet::Read(inner) => { prove(snap!(outer) === saved); },
                        Packet::Empty => {},
                    };
                },
                Packet::Empty => {},
            };
        }";
    let (_, diagnostics) = elaborate(nested);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let wrong_argument = nested.replace("snap!(outer) === saved", "snap!(inner) === saved");
    let (_, diagnostics) = elaborate(&wrong_argument);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn generic_call_snapshots_follow_the_actual_result_version() {
    let source = include_str!("generic-call-snapshots.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    for prior in ["earlier", "before"] {
        let wrong = source.replace(
            "prove(snap!(row.item) === captured);",
            &format!("prove(snap!(row.item) === {prior});"),
        );
        let (_, diagnostics) = elaborate(&wrong);
        assert!(diagnostics.contains("P0312"), "{diagnostics}");
    }
    let wrong = source.replace(
        "prove(snap!(result) === image);",
        "prove(snap!(result) === saved);",
    );
    let (_, diagnostics) = elaborate(&wrong);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn generic_record_call_snapshots_use_exact_field_provenance() {
    let source = include_str!("generic-record-call-snapshots.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let wrong = source.replace(
        "snap!(moved.row.left) === saved",
        "snap!(moved.row.right) === saved",
    );
    let (_, diagnostics) = elaborate(&wrong);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");

    let another_call = source
        .replace(
            "fn keep<T: ?Discard>",
            "fn relay<T: ?Discard>(packet: Packet<T>) -> Packet<T> { packet }\n\nfn keep<T: ?Discard>",
        )
        .replace("let moved = packet;", "let moved = relay(packet);")
        .replace(
            "prove(snap!(moved) === previous);",
            "let now = snap!(moved); prove(snap!(moved) === now);",
        );
    let (_, diagnostics) = elaborate(&another_call);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn generic_enum_call_snapshots_follow_actual_constructor_payloads() {
    let source = include_str!("generic-enum-call-snapshots.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let another_call = source.replace("let carried = packet;", "let carried = relay(packet);");
    let (_, diagnostics) = elaborate(&another_call);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn conditional_mutable_payload_overwrites_restore_the_parent() {
    let source = include_str!("conditional-mutable-payload-overwrite.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let stale = source.replace("=== final_value", "=== entry");
    let (_, diagnostics) = elaborate(&stale);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn abstract_mutable_call_finals_are_distinct_from_entry_siblings_and_return() {
    let source = include_str!("abstract-mutable-final-snapshot.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    for unrelated in ["before", "other", "old_first"] {
        let wrong = source.replace(
            "prove(snap!(a) === after);",
            &format!("prove(snap!(a) === {unrelated});"),
        );
        let (_, diagnostics) = elaborate(&wrong);
        assert!(diagnostics.contains("P0312"), "{unrelated}: {diagnostics}");
    }

    let wrong = source.replace(
        "prove(snap!(old) === returned);",
        "prove(snap!(old) === image);",
    );
    let (_, diagnostics) = elaborate(&wrong);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn typed_trait_body_proofs_leave_an_absent_contract_absent() {
    let source = include_str!("private-trait-body-snapshot.prvb");
    let (checked, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&checked.program).unwrap();

    let wrong = source.replace("snap!(value) === image", "snap!(other) === image");
    let (_, diagnostics) = elaborate(&wrong);
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn opaque_enum_call_results_can_have_fieldless_variants() {
    let (_, diagnostics) = elaborate(
        "enum Packet<T> { Read(T), Empty }
         fn relay<T>(p: Packet<T>) -> Packet<T> { p }
         fn capture<T>(x: T) -> Packet<T> {
             let opaque = relay(Packet::Read(x));
             let image = snap!(opaque);
             prove(snap!(opaque) === image);
             opaque
         }",
    );
    assert!(diagnostics.is_empty(), "{diagnostics}");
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
        diagnostics.contains("P0200") && diagnostics.contains("signature does not match"),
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

    let wrong_abstract_type = source.replace("-> <T as Family>::Out", "-> Nat");
    let (_, diagnostics) = elaborate(&wrong_abstract_type);
    assert!(
        diagnostics.contains("P0200") && diagnostics.contains("T::lift(a)"),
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
fn source_resource_laws_are_checked_and_available_to_generic_code() {
    let source = include_str!("resource-laws.prvb");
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
fn resource_locations_retain_their_carrier() {
    let source = r#"
        use std::perm::{Loc, Resource};
        logic fn preserve<R: ?Discard + Resource, S: ?Discard + Resource>(slot: Loc<R>)
            -> Loc<R> { slot }
    "#;
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let (_, diagnostics) = elaborate(&source.replace("-> Loc<R>", "-> Loc<S>"));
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
            using (key, reference) = n.lend();
            multiple<key>();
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
        fn bad(n: u32) { using (key, r) = n.lend() { Ticket { n: r.get() } }; }"#;
    let (_, diagnostics) = elaborate(source);
    assert!(diagnostics.contains("P0320"), "{diagnostics}");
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
fn a_mutable_lending_scope_excludes_the_owner_and_forgets_the_old_value() {
    let source = r#"
        fn main() -> u32 {
            let mut x = 5u32;
            {
                using mut r = x.lend_mut();
                let view = &mut r.deref_mut();
                view = 42u32;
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
            using (k, r) = x.lend();
            forward<k>();
            r.get()
        }
    "#;
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    assert!(
        core.program
            .fns
            .iter()
            .any(|f| f.name == "observe" && f.resource_step)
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
        "fn bad(n: u32) { let out; { using r = n.lend(); out = r; } }",
        "fn bad(n: u32) { let out = using r = n.lend() { r }; }",
        "fn bad(n: u32) { let out = { using r = n.lend(); r }; }",
    ] {
        let resolved = resolve(PackageSource::from_example(text));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = proverb_types::check_with_locals(&resolved, 1);
        let errors = &checked.files[0].diags;
        assert_eq!(errors.len(), 1, "{}", checked.render(&resolved));
        assert_eq!(errors[0].code, USING_KEY_ESCAPE);
        assert!(
            checked
                .render(&resolved)
                .contains("this value carries a scope's lifetime outside that scope")
        );
    }
    let (_, report) = elaborate("fn bad() { let mut n = 0u32; using r = n.lend(); n = 1; }");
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

    for (bad, expected) in [
        ("logic fn forge(n: Nat) -> Lifetime { n }", "P0200"),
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
        "prove(capture(before) === before) by old",
        "prove(capture(n) === before) by old",
    );
    let (_, diagnostics) = elaborate(&stale);
    assert!(diagnostics.contains("P0200"), "{diagnostics}");

    let alias = "logic fn model(x: Nat) -> Nat { x + 1 } logic fn check(x: Nat) -> @(model(x + 1) === x + 2) { rewrite model(x + 1) => (x + 2) using unfold!(model(x + 1)); _ }";
    let (_, diagnostics) = elaborate(alias);
    assert!(diagnostics.is_empty(), "{diagnostics}");

    let private = "// file: library/store/value.prvb\npub struct Value { n: u32 }\n// file: library/client.prvb\nuse library::store::Value; fn bad(x: &Value) -> (r: u32) gives(@(r === model(x.n))) { 0 }";
    let (_, diagnostics) = elaborate(private);
    assert!(diagnostics.contains("P0204"), "{diagnostics}");
}

#[test]
fn model_forms_respect_place_identity_and_scope() {
    let (_, diagnostics) = elaborate(
        "logic fn model(x:Nat)->Nat { x+1 } logic fn keep(x:Nat)->@(model!(x) === x) { _ } logic fn other(x:Nat)->@(model(x) === x+1) { rewrite model(x) => (x+1) using unfold!(model(x)); _ }",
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

    let through_helper = "prop Through(n:Nat) { At => { condition(n) } } logic fn condition(n:Nat)->Prop { n===0 } logic fn build()->@Through(0) { rewrite condition(0) => (0===0) using unfold!(condition(0)); Through::At @ _ }";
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
    let (bad, diagnostics) =
        elaborate("fn bad<T:?Discard+Copy>(a:T,b:T)->T { let mut x=a; x=b; x }");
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
        "logic fn p(n:Nat)->Prop { n === n } logic fn bad(n:Nat)->@(p(n)) { let q=forall |x:Nat| { rewrite p(n) => (n === n) using unfold!(p(n)); prove(p(n)); x === x }; _ }",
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
            "logic fn f(x:ModelOf<E>)->Nat { match x { E::Some(n)=>n, E::Some(m)=>m, _=>0 } }",
            "P0300",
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
        ("logic fn f()->ModelOf<E> { E::Some }", "P0201"),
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
        ("logic fn pending(b:bool)->Nat { if b { 1 } }", "P0300"),
        (
            "logic fn same(n:Nat)->Prop { n === n } logic fn leak(b:bool,n:Nat)->@(same(n)) { let v=if b { rewrite same(n) => (n === n) using unfold!(same(n)); prove(same(n)); n } else { n }; _ }",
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
            rewrite P() => 0 === 0 using unfold!(P());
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
            rewrite P() => 0 === 0 using unfold!(P());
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
        "=> p.n using unfold!(number(p))",
        "=> p.other using unfold!(number(p))",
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
    let source = "// file: library/definitions.prvb\npub struct Pair { n:u32 }\n// file: library/client.prvb\nlogic fn same(a:Nat,b:Nat)->Prop { a === b }\nfn read(p:Pair)->(r:u32) gives(@(same(p.n,r))) { let h = unfold!(same(0,0)); 0 }";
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
        "{RUNTIME_POST} fn learn(n:u32)->u32 gives(@(model(n) === n)) {{ rewrite model(n) => n using unfold!(model(n)); n }}"
    );
    for body in [
        "let h: @(0 === 0) = { let k: Nat = 0; prove(k === k) }; prove(0 === 0) by h; n",
        "{ let y = learn(n); prove(model(n) === n) }; n",
        "let h = { if b { return n; } let y = learn(n); prove(model(n) === n) }; prove(model(n) === n) by h; n",
        "let h = { let mut c = b; while c { c = false; } let y = learn(n); prove(model(n) === n) }; prove(model(n) === n) by h; n",
        "let h = { let y = learn(n); prove(model(n) === n) }; prove(model(n) === n) by h; n",
        "let h = { let y = learn(n); let z = learn(y); prove((model(y) === y) && (model(n) === n)) }; prove(model(n) === n); n",
        "let mut old = n; let h = { let y = learn(old); prove(model(old) === old) }; old = 9; prove(model(n) === n) by h; n",
        "let h: @(model(n) === n) = { let y = keep(n); rewrite model(n) => n using unfold!(model(n)); _ }; prove(model(n) === n) by h; n",
        "let h = { let y = keep(n); { let z = learn(n); prove(model(n) === n) } }; prove(model(n) === n) by h; n",
        "let mut x = n; let h = { x = keep(n); prove(x === model(n)) }; prove(x === model(n)) by h; n",
        "let x = if b { n } else { n }; let h = { let y = learn(x); prove(model(x) === x) }; prove(model(x) === x) by h; n",
        "let mut h: @(model(n) === n) = { rewrite model(n) => n using unfold!(model(n)); _ }; { h = { let y = keep(n); rewrite model(n) => n using unfold!(model(n)); _ }; }; prove(model(n) === n) by h; n",
        "let h: @(model(n) === n) = { let y = if b { n } else { n }; rewrite model(n) => n using unfold!(model(n)); _ }; prove(model(n) === n) by h; n",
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
        "{ let h = { let y = keep(n); rewrite model(n) => n using unfold!(model(n)); prove(model(n) === n) }; }; prove(model(n) === n); n",
        "let h = { let y = keep(n); prove(false) }; n",
        "let h: @(model(n) === n) = { if b { let y = keep(n); rewrite model(n) => n using unfold!(model(n)); prove(model(n) === n); } else {} _ }; n",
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
        "let h: @(model(0) === 0) = { rewrite model(0) => 0 using unfold!(model(0)); _ }; { let x: u32 = if b { 7 } else { 9 }; prove(x === x); }; prove(model(0) === 0) by h; 0",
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
        "{ rewrite model(0) => 0 using unfold!(model(0)); let x: u32 = if b { 7 } else { 9 }; prove(model(0) === 0); }; prove(model(0) === 0); 0",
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
    rewrite known(n) => (n === n) using unfold!(known(n));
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
        "let h = { rewrite known(n) => (n === n) using unfold!(known(n)); prove(known(n)) }; prove(known(n)) by h;",
        "let h: @(known(n)) = { rewrite known(n) => (n === n) using unfold!(known(n)); prove(known(n)) }; prove(known(n)) by h;",
        "let h: @(known(n)) = { rewrite known(n) => (n === n) using unfold!(known(n)); prove(known(n)) }; { prove(known(n)) by h; }; prove(known(n)) by h;",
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
        "{ rewrite known(n) => (n === n) using unfold!(known(n)); prove(known(n)); }; prove(known(n));",
        "{ let hidden: @(known(n)) = { rewrite known(n) => (n === n) using unfold!(known(n)); _ }; }; prove(known(n));",
        "{ rewrite known(n) => (n === n) using unfold!(known(n)); }; prove(known(n));",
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
        "{SCOPE_PRELUDE} fn f(n: u32) -> () gives(@(known(n))) {{ let h: @(known(n)) = {{ rewrite known(n) => (n === n) using unfold!(known(n)); _ }}; }}"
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
    let source = "logic fn same(a: Nat,b: Nat) -> Prop { a === b } fn f(x: u32) -> (r: u32) gives(@(same(x,r))) { let y = x; let h: @(0 === 1) = _; rewrite same(x,y) => (x === y) using unfold!(same(x,y)); y }";
    let (core, diagnostics) = elaborate(source);
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_elab::codes::PROOF_NOT_FOUND);
    assert!(diagnostics.contains("0 === 1"), "{diagnostics}");
}

#[test]
fn proofs_after_calls_do_not_assume_unpromised_results() {
    let source = "logic fn same(a: Nat,b: Nat) -> Prop { a === b } fn arbitrary(x: u32) -> u32 { x } fn f(x: u32) -> (r: u32) gives(@(same(x,r))) { let y = arbitrary(x); rewrite same(x,y) => (x === y) using unfold!(same(x,y)); y }";
    let (core, diagnostics) = elaborate(source);
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_elab::codes::PROOF_NOT_FOUND);
}

#[test]
fn captured_equations_survive_moves_but_fresh_reads_do_not() {
    let prelude = "use std::logical::ModelOf; logic fn same<A: Logical + Copy>(a: A,b: A) -> Prop { a === b } ";
    let accepted = "fn f<T: ?Discard>(x: T) -> (r: T) gives(@(same<ModelOf<T>>(x,r))) { let h = unfold!(same<ModelOf<T>>(x,x)); let y = x; rewrite same<ModelOf<T>>(y,y) => (y === y) using h; y }";
    let (core, diagnostics) = elaborate(&format!("{prelude}{accepted}"));
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let rejected = "fn f<T: ?Discard>(x: T) -> (r: T) gives(@(same<ModelOf<T>>(x,r))) { let y = x; let h = unfold!(same<ModelOf<T>>(x,x)); y }";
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
    let accepted = "fn f(x: u32) -> (r: u32) gives(@(same(r,1))) { let mut y = x; let old = unfold!(same(y,x)); y = 1; rewrite same(x,x) => (x === x) using old; prove(same(x,x)); let y = y; rewrite same(y,1) => (y === 1) using unfold!(same(y,1)); y }";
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
        "fn f(x: u32) { let y = arbitrary(x); let h = unfold!(same(y,y)); rewrite same(y,y) => (y === y) using h; prove(same(y,y)); }",
        "fn f(x: u32) -> u32 { let y = arbitrary(x); let h = unfold!(same(y,y)); prove(y === y); y }",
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
        "unfold!(same(0,0)); prove(0 === 1);",
    ] {
        let source = format!(
            "{prelude}fn f(x: u32) {{ let y = arbitrary(x); let ok = unfold!(same(y,y)); {statement} }}"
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
        "let h = (unfold!(same(y,y)));",
    ] {
        let source = format!(
            "logic fn same(a: Nat,b: Nat) -> Prop {{ a === b }} logic fn refl(n: Nat) -> @(n === n) {{ _ }} fn f(x: u32) {{ let y = x; {statement} }}"
        );
        let (core, diagnostics) = elaborate(&source);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }
    let prelude = "logic fn same(a: Nat,b: Nat) -> Prop { a === b } fn identity(x: u32) -> (r: u32) gives(@(same(x,r))) { rewrite same(x,x) => (x === x) using unfold!(same(x,x)); x } ";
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
    let source = "logic fn opaque(n:Nat)->Nat { n } logic fn law(n:Nat)->@(opaque(n)===n) { rewrite opaque(n)=>(n) using unfold!(opaque(n)); _ } fn f(x:u32)->(r:u32) gives(@(opaque(x)===x)) { let y=x; (prove(opaque(y)===y) by law(y)); y }";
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
            "{prelude}fn f<T: {bound}>(x: T) {{ x; let h = unfold!(same<ModelOf<T>>(x,x)); }}"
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
    let source = "logic fn identity(n: Nat) -> Nat { n }\nlogic fn law(n: Nat) -> @(identity(n) === n) { rewrite identity(n) => (n) using unfold!(identity(n)); _ }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for rejected in [
        source.replace("rewrite identity(n) => (n) using unfold!(identity(n));", ""),
        source.replace(
            "rewrite identity(n) => (n) using unfold!(identity(n));",
            "rewrite identity(0) => (0) using unfold!(identity(0));",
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
    let source = "logic fn le(a: Nat, b: Nat) -> Prop { a <= b }\nlogic fn reflexive(n: Nat) -> @(le(n,n)) { rewrite le(n,n) => (n <= n) using unfold!(le(n,n)); _ }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn opening_keeps_nested_helpers_opaque() {
    let source = "logic fn first(n: Nat) -> Nat { n }\nlogic fn second(n: Nat) -> Nat { first(n) }\nlogic fn law(n: Nat) -> @(second(n) === n) { rewrite second(n) => (first(n)) using unfold!(second(n)); rewrite first(n) => (n) using unfold!(first(n)); _ }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let reversed = source.replace(
        "rewrite second(n) => (first(n)) using unfold!(second(n)); rewrite first(n) => (n) using unfold!(first(n));",
        "rewrite first(n) => (n) using unfold!(first(n)); rewrite second(n) => (first(n)) using unfold!(second(n));",
    );
    let (core, diagnostics) = elaborate(&reversed);
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_elab::codes::PROOF_NOT_FOUND);
    // Ordinary rewrites run once in source order; obtaining a later equation
    // does not re-run an earlier rewrite on the newly introduced helper.
    let (core, diagnostics) =
        elaborate(&source.replace("rewrite first(n) => (n) using unfold!(first(n));", ""));
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_elab::codes::PROOF_NOT_FOUND);
}

#[test]
fn logical_let_values_are_known_when_opening_or_proving() {
    for source in [
        "logic fn law() -> @(0 === 0) { let zero: Nat = 0; let proof: @(zero === 0) = _; _ }",
        "logic fn identity(n: Nat) -> Nat { n } logic fn law(n: Nat) -> @(identity(n) === n) { let alias = n; rewrite identity(alias) => (alias) using unfold!(identity(alias)); _ }",
    ] {
        let (core, diagnostics) = elaborate(source);
        assert!(diagnostics.is_empty(), "{diagnostics}");
        proverb_core::check_program(&core.program).unwrap();
    }
}

#[test]
fn a_known_local_function_value_still_has_no_openable_declaration() {
    let source = "logic fn identity(n: Nat) -> Nat { n } logic fn law(n: Nat) -> @(identity(n) === n) { let f = identity; rewrite f(n) => (n) using unfold!(f(n)); _ }";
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
    let source = "logic fn identity(n: Nat) -> Nat { n }\nlogic fn law(n: Nat) -> @(identity(n) === n) { let h: @(identity(n) === n) = { rewrite identity(n) => (n) using unfold!(identity(n)); _ }; h }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let leak = "logic fn identity(n: Nat) -> Nat { n }\nlogic fn law(n: Nat) -> @(identity(n) === n) { let unrelated: @(n === n) = { rewrite identity(n) => (n) using unfold!(identity(n)); _ }; _ }";
    let (core, diagnostics) = elaborate(leak);
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_elab::codes::PROOF_NOT_FOUND);
}

#[test]
fn openings_transport_proof_parameters_and_call_arguments() {
    let source = "logic fn same(a: Nat,b: Nat) -> Prop { a === b }\nlogic fn take(n: Nat,h: @(same(n,n))) -> @(same(n,n)) { h }\nlogic fn law(n: Nat,h: @(n === n)) -> @(same(n,n)) { rewrite same(n,n) => (n === n) using unfold!(same(n,n)); take(n,h) }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn implementation_laws_can_open_their_own_logical_operations() {
    let source = "trait Order { logic fn le(a: Nat,b: Nat) -> Prop; logic fn refl(a: Nat) -> @(Self::le(a,a)); }\nstruct S {}\nimpl Order for S { logic fn le(a: Nat,b: Nat) -> Prop { a <= b } logic fn refl(a: Nat) -> @(Self::le(a,a)) { rewrite Self::le(a,a) => (a <= a) using unfold!(Self::le(a,a)); _ } }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn explicit_openings_apply_to_generic_runtime_entry_captures() {
    let source = "use std::logical::ModelOf; logic fn same<A: Logical + Copy>(a: A,b: A) -> Prop { a === b } fn identity<T: ?Discard>(x: T) -> (r: T) gives(@(same<ModelOf<T>>(r,x))) { rewrite same<ModelOf<T>>(x,x) => (x === x) using unfold!(same<ModelOf<T>>(x,x)); x }";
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
            "// file: {definition}\npub logic fn identity(n: Nat) -> Nat {{ n }}\n// file: {caller}\nuse {path}::identity as alias;\nlogic fn law(n: Nat) -> @(alias(n) === n) {{ rewrite alias(n) => (n) using unfold!(alias(n)); _ }}"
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
    let source = "struct S {} impl S { logic fn identity(n: Nat) -> Nat { n } logic fn law(n: Nat) -> @(S::identity(n) === n) { rewrite S::identity(n) => (n) using unfold!(S::identity(n)); _ } }";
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

fn elaborate(text: &str) -> (proverb_elab::Elaborated, String) {
    let resolved = resolve(PackageSource::from_example(text));
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = proverb_types::check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
    let elaborated = proverb_elab::elaborate(&resolved, &checked, 1);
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
        let (core, diagnostics) = elaborate(source);
        assert!(!core.diags.is_empty(), "accepted {source}: {diagnostics}");
    }
}

#[test]
fn generic_snapshot_observers_use_a_distinct_carrier() {
    let source = include_str!("generic-snapshot-observer.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    for invalid in [
        "use std::logical::ModelOf; logic fn bad<T>(value: ModelOf<T>) -> Snap<T> { value }",
        "logic fn bad<T, U>(value: Snap<T>) -> Snap<U> { value }",
    ] {
        let (core, diagnostics) = elaborate(invalid);
        assert_eq!(core.diags.len(), 1, "{invalid}: {diagnostics}");
        assert_eq!(core.diags[0].1.code, proverb_types::codes::MISMATCH);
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
                let checked = proverb_types::check_for_target(&resolved, 1, true, target);
                assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
                let core = proverb_elab::elaborate(&resolved, &checked, 1);
                assert_eq!(
                    core.diags.is_empty(),
                    width == fixed,
                    "{}",
                    core.render(&resolved)
                );
                if width == fixed {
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
        "logic fn law(n: Nat) -> @(identity(n) === n) { rewrite identity(n) => (n) using unfold!(identity(n)); _ }\nlogic fn identity(n: Nat) -> Nat { n }",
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
        let (core, diagnostics) = elaborate(source);
        assert_eq!(core.diags.len(), 1, "{diagnostics}");
        assert_eq!(core.diags[0].1.code, proverb_types::codes::MISMATCH);
        assert!(
            diagnostics.contains("semicolon discards this value"),
            "{diagnostics}"
        );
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
        let (out, diagnostics) = elaborate(bad);
        assert_eq!(out.diags.len(), 1, "{bad}: {diagnostics}");
        assert_eq!(out.diags[0].1.code, code, "{bad}: {diagnostics}");
    }
}

#[test]
fn logical_equivalence_is_not_unconditionally_sameness() {
    let (core, diagnostics) = elaborate("logic fn bad(p: Prop) -> @(p == p) { _ }");
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_elab::codes::NOT_YET);
    assert!(
        diagnostics.contains("declared equivalence"),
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
fn keep(n: u32) -> (r: u32) gives(@(r === model(n))) { rewrite model(n) => (n) using unfold!(model(n)); n }";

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
        "model(n))) { rewrite model(n) => (n) using unfold!(model(n)); n }",
        "model(n))) { rewrite model(n) => (n) using unfold!(model(n)); 7 }",
    );
    let (core, diagnostics) = elaborate(&source);
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_elab::codes::PROOF_NOT_FOUND);
}

#[test]
fn a_runtime_assignment_does_not_rebind_the_entry_snapshot_in_a_contract() {
    let source = RUNTIME_POST.replace("keep(n:", "keep(mut n:").replace(
        "model(n))) { rewrite model(n) => (n) using unfold!(model(n)); n }",
        "model(n))) { rewrite model(n) => (n) using unfold!(model(n)); n = 7; n }",
    );
    let (core, diagnostics) = elaborate(&source);
    assert_eq!(core.diags.len(), 1, "{diagnostics}");
    assert_eq!(core.diags[0].1.code, proverb_elab::codes::PROOF_NOT_FOUND);
}

#[test]
fn copying_a_snapshot_then_overwriting_the_original_retains_the_old_value() {
    let source = RUNTIME_POST.replace("keep(n:", "keep(mut n:").replace(
        "model(n))) { rewrite model(n) => (n) using unfold!(model(n)); n }",
        "model(n))) { rewrite model(n) => (n) using unfold!(model(n)); let old = n; n = 7; old }",
    );
    let (core, diagnostics) = elaborate(&source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn a_guard_on_a_typed_contract_is_not_dropped() {
    for guard in ["true", "false", "42"] {
        let source = RUNTIME_POST.replace("model(n)))", &format!("model(n)) if {guard})"));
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
            "model(n))) { rewrite model(n) => (n) using unfold!(model(n)); n }",
            "model(n))) { rewrite model(n) => (n) using unfold!(model(n)); let answer = if choose { n } else { n }; answer }",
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
            "model(n))) { rewrite model(n) => (n) using unfold!(model(n)); n }",
            "model(n))) { rewrite model(n) => (n) using unfold!(model(n)); if choose { return 7; } n }",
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
    let source = "// file: library/definitions.prvb\npub logic fn model(n: Nat) -> Nat { n }\npub fn keep(n: u32) -> (r: u32) gives(@(r === model(n))) { rewrite model(n) => (n) using unfold!(model(n)); n }\n// file: library/client.prvb\nfn forwarding(n: u32) -> (r: u32) gives(@(r === model(n))) { rewrite model(n) => (n) using unfold!(model(n)); keep(n) }";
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
    let source = "logic fn same(a: bool, b: bool) -> Prop { a === b }\nfn keep(b: bool) -> (r: bool) gives(@(same(r,b))) { rewrite same(b,b) => (b === b) using unfold!(same(b,b)); b }\nfn choose(b: bool) -> (r: bool) gives(@(same(r,b))) { let mut test = keep(b); let old = test; if test { test = false; } else { test = true; } old }";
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
pub trait Truth { logic fn law(n: Nat) -> @(n === n) { rewrite id(n) => (n) using unfold!(id(n)); refl(id(n)) } }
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
        diagnostics.contains("more than one method"),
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
        diagnostics.contains("more than one method"),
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
        diagnostics.contains("more than one method"),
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
    let source = "use std::logical::ModelOf; logic fn same<A: Logical + Copy>(a: A, b: A) -> Prop { a === b } fn identity<T: ?Discard>(x: T) -> (r: T) gives(@(same<ModelOf<T>>(r, x))) { rewrite same<ModelOf<T>>(x,x) => (x === x) using unfold!(same<ModelOf<T>>(x,x)); x } fn main() -> u32 { identity<u32>(42) }";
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
    assert!(
        diagnostics.contains("does not have the required type"),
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
            "fn identity(x: u32) -> (r: u32) gives(@(same<Nat>(x,r))) { rewrite same<Nat>(x,x) => (x === x) using unfold!(same<Nat>(x,x)); x }",
            "fn identity(renamed: u32) -> (r: u32) gives(@(same<Nat>(renamed,r))) { rewrite same<Nat>(renamed,renamed) => (renamed === renamed) using unfold!(same<Nat>(renamed,renamed)); renamed }",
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
                "rewrite same<Nat>(x,x) => (x === x) using unfold!(same<Nat>(x,x));",
                if guarantee.starts_with("other") {
                    "rewrite other<Nat>(x,x) => (x === x) using unfold!(other<Nat>(x,x));"
                } else {
                    "rewrite same<Nat>(x,x) => (x === x) using unfold!(same<Nat>(x,x));"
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
            "gives(@(same<ModelOf<Self>>(x,r))) { rewrite same<ModelOf<Self>>(x,x) => (x === x) using unfold!(same<ModelOf<Self>>(x,x)); x }",
        )
        .replace(
            "fn identity(x: u32) -> (r: u32) gives(@(same<Nat>(x,r))) { rewrite same<Nat>(x,x) => (x === x) using unfold!(same<Nat>(x,x)); x }",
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
        source.replace("r === true ==> Self::le(a,b)", "r === true ==> Self::le(a,a)"),
        source.replace("logic fn refl(a: ModelOf<Self>) -> @(Self::le(a,a));", "")
            .replace("    logic fn refl(a: ModelOf<Self>) -> @(Self::le(a,a)) {\n        rewrite Self::le(a,a) => (a === true ==> a === true) using unfold!(Self::le(a,a));\n        _\n    }\n", ""),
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
fn equation_values_do_not_assert_their_propositions_or_open_calls_implicitly() {
    for body in [
        "let h = unfold!(relation(n)); _",
        "unfold!(relation(n)); _",
        "unfold!(relation(n))",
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
        "rewrite next(n) => n + 2 using unfold!(next(n)); _",
        "rewrite next(n) => n + 1 using unfold!(next(0)); _",
        "subst(unfold!(next(n)), |value: Nat| value === 0, prove(n === n))",
        "trans(unfold!(next(n)), unfold!(next(n)))",
        "rewrite n => n + 1 using unfold!(next(n)); _",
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
    let source = "logic fn model(n: Nat) -> Nat { n } fn keep(n: u32) -> (r: u32) gives(@(r === model(n))) { let h = unfold!(model(n)); rewrite model(n) => n using h; n }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn unfolding_uses_source_arity_when_the_result_is_a_function() {
    let source = "logic fn constant(n: Nat) -> Nat -> Nat { |x: Nat| n } logic fn law(n: Nat) -> @(constant(n) === (|x: Nat| n)) { unfold!(constant(n)) }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn explicit_rewrites_compare_after_ordinary_evaluation() {
    let source = "logic fn identity(n: Nat) -> Nat { n } logic fn law() -> @(identity(1) === 1) { rewrite identity(0 + 1) => 1 using unfold!(identity(0 + 1)); _ }";
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
}

#[test]
fn prove_statements_retain_their_checked_fact_without_unfolding_anything_else() {
    let source = "use std::logical::{sym,subst}; logic fn relation(n: Nat) -> Prop { n === n } logic fn law(n: Nat) -> @(relation(n)) { prove(relation(n)) by subst(sym(unfold!(relation(n))), |p: Prop| p, prove(n === n)); _ }";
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
            "logic fn law(n: Nat) -> @(f{depth}(n) === f{}(n) + f{}(n)) {{ rewrite f{depth}(n) => f{}(n) + f{}(n) using unfold!(f{depth}(n)); _ }}",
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
            "using unfold!(Self::le(b,a));\n        a <= b",
            "using unfold!(Self::le(b,a));\n        b <= a",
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
                diagnostics.contains("declared equivalence"),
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
    let prelude = "logic fn known(n:Nat)->Prop{n===n} fn learn(n:u32) gives(@(known(n))) {rewrite known(n)=>(n===n) using unfold!(known(n));}";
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
        "{RUNTIME_POST} fn learn(n:u32)->u32 gives(@(model(n) === n)) {{ rewrite model(n) => n using unfold!(model(n)); n }}"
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
        "let mut h: @(model(n) === n) = { rewrite model(n) => n using unfold!(model(n)); _ }; h = if b { let y=learn(n); prove(model(n) === n) } else { let y=learn(n); prove(model(n) === n) }; prove(model(n) === n) by h; n",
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
            "logic fn same(a:bool,b:bool)->Prop {{ a === b }} fn f(a:bool,b:bool,c:bool,n:u32)->bool {{ let mut a=a; let mut b=b; let mut c=c; let h=unfold!(same(a,a)); while {condition} {{ {updates} }} prove({proposition}); a }}"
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
            "logic fn same(a:bool,b:bool)->Prop {{ a === b }} fn f(a:bool,b:bool)->bool {{ let mut a=a; let h=unfold!(same(a,a)); while a && b {{ a=false; }} prove({conclusion}); a }}"
        );
        let (_, diagnostics) = elaborate(&source);
        assert!(
            !diagnostics.is_empty(),
            "unexpectedly accepted {conclusion}"
        );
    }
    let (_, diagnostics) = elaborate(
        "logic fn same(a:bool,b:bool)->Prop { a === b } fn f(a:bool,b:bool)->bool { let mut a=a; let mut b=b; let h=unfold!(same(a,a)); while a && b { a=false; } a=true; b=true; prove(a === false || b === false); a }",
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
            rewrite P() => 0 === 0 using unfold!(P());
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
            needs(@(T::le(a,b))) gives(@(T::le(a,r))) { b }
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
        ("n = 9; false", "n = 9; prove(n === 7) by before; false"),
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

    for incorrect in [
        source.replace("128578) by face", "128579) by face"),
        source.replace("c = '!';", "c = '!'; prove(model!(c) === 128578) by face;"),
    ] {
        let (_, diagnostics) = elaborate(&incorrect);
        assert!(diagnostics.contains("P0200"), "{diagnostics}");
    }
}

#[test]
fn borrowed_scalar_matches_preserve_the_place_and_check_the_requested_access() {
    let source = include_str!("borrowed-scalar-match.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let (_, stale) =
        elaborate(&source.replace("n = 9; false", "n = 9; prove(n === 7) by initial; false"));
    assert!(stale.contains("P0200"), "{stale}");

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
fn a_boolean_payload_test_keeps_a_failed_guards_write_visible() {
    let source = include_str!("borrowed-boolean-payload-test.prvb");
    let (core, diagnostic) = elaborate(source);
    assert!(diagnostic.is_empty(), "{diagnostic}");
    proverb_core::check_program(&core.program).unwrap();

    let stale = source.replace(
        "Entry::Item(true, value) => {\n            prove(value === 42);",
        "Entry::Item(true, value) => {\n            prove(value === 7);",
    );
    assert_ne!(stale, source);
    let (core, diagnostic) = elaborate(&stale);
    assert!(diagnostic.is_empty(), "{diagnostic}");
    let error = proverb_core::check_program(&core.program).unwrap_err();
    assert!(error.contains("cannot prove (eq 42 7)"), "{error}");

    let wrong = source.replace(
        "prove(x === Entry<T>::Item(false, value)) by no;",
        "prove(x === Entry<T>::Item(true, value)) by no;",
    );
    assert_ne!(wrong, source);
    let (_, diagnostic) = elaborate(&wrong);
    assert!(diagnostic.contains("error[P0200]"), "{diagnostic}");
}

#[test]
fn typed_contracts_rebuild_a_mutable_enum_from_all_its_released_payloads() {
    let source = include_str!("mutable-sibling-payload-contract.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let altered = source.replace("right = 42;", "right = 8;");
    assert_ne!(altered, source);
    let (_, diagnostics) = elaborate(&altered);
    assert!(diagnostics.contains("error[P0312]"), "{diagnostics}");
}

#[test]
fn mutable_sibling_payloads_restore_before_loop_transfers() {
    let source = include_str!("loop-mutable-sibling-payloads.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let altered = source.replacen("right = 42;", "right = 8;", 1);
    assert_ne!(altered, source);
    let (_, diagnostics) = elaborate(&altered);
    assert!(diagnostics.contains("error[P0312]"), "{diagnostics}");
}

#[test]
fn an_explicit_kept_equation_describes_the_restored_enum_after_break() {
    let source = include_str!("kept-mutable-formal-exit.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let stale = source.replace(
        "        break;",
        "        match &mut p { Parcel::Full(_, right) => { right = 8; }, };\n        break;",
    );
    assert_ne!(stale, source);
    let (_, diagnostics) = elaborate(&stale);
    assert!(diagnostics.contains("error[P0200]"), "{diagnostics}");
}

#[test]
fn bound_runtime_models_keep_the_observed_value_in_logical_scope() {
    let source = include_str!("bound-runtime-model-capture.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let stale = source.replace(
        "prove(entry === Entry<u32>::Item(true, value)) by seen;\n            value = 42;",
        "value = 42;\n            prove(entry === Entry<u32>::Item(true, value)) by seen;",
    );
    assert_ne!(stale, source);
    let (_, diagnostics) = elaborate(&stale);
    assert!(diagnostics.contains("error[P0200]"), "{diagnostics}");

    let (_, diagnostics) =
        elaborate("fn leak(x: u32) -> u32 { let captured = model!(x); captured }");
    assert!(diagnostics.contains("error[P0300]"), "{diagnostics}");
}

#[test]
fn a_generic_snapshot_contract_uses_the_callers_snapshot_type() {
    let source = include_str!("generic-snapshot-contract.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let wrong = source.replace("let h = diagonal<u32>();", "let h = diagonal<u8>();");
    assert_ne!(wrong, source);
    let (_, diagnostics) = elaborate(&wrong);
    assert!(diagnostics.contains("error[P0312]"), "{diagnostics}");
}

#[test]
fn equivalence_uses_the_declared_logical_model_type() {
    let source = include_str!("declared-model-equivalence.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    for wrong in [
        source.replace(
            "result <==> model!(a) == model!(b)",
            "result <==> model!(a) === model!(b)",
        ),
        source.replace(
            "    let related = Label::related(model!(a), model!(b));\n",
            "",
        ),
    ] {
        assert_ne!(wrong, source);
        let (_, diagnostics) = elaborate(&wrong);
        assert!(diagnostics.contains("error[P0312]"), "{diagnostics}");
    }
}

#[test]
fn equivalence_keeps_distinct_model_type_identities() {
    let source = include_str!("declared-model-equivalence.prvb");
    let unrelated = format!(
        r#"{source}
        #[derive(Logical, Copy)]
        pub enum Other {{ On, Off }}
        struct Panel {{ on: bool }}
        impl Model for Panel {{
            type M = Other;
            logic fn model(s: Snap<Self>) -> M {{ if s.on {{ Other::On }} else {{ Other::Off }} }}
        }}
        fn compare_unrelated(a: &Lamp<u32>, b: &Panel) {{
            let bad = prove(model!(a) == model!(b));
        }}"#
    );
    let (_, diagnostics) = elaborate(&unrelated);
    assert!(diagnostics.contains("error[P0200]"), "{diagnostics}");
}

#[test]
fn borrowed_constructor_proofs_describe_the_value_at_dispatch() {
    let source = include_str!("borrowed-enum-proofs.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    for invalid in [
        source.replace(
            "r = Reading::Pair(6, 7);",
            "r = Reading::Pair(6, 7); prove(r === Reading::Empty) by before;",
        ),
        source.replace(
            "Reading::Empty => 3",
            "old: Reading::Empty => { prove(r === Reading::Empty) by old; 3 }",
        ),
        source.replace(
            "Reading::Pair(_, _) => 42",
            "h: Reading::Pair(_, _) => { prove(r === Reading::Pair(6, 7)) by h; 42 }",
        ),
    ] {
        let (_, diagnostics) = elaborate(&invalid);
        assert!(diagnostics.contains("P0200"), "{diagnostics}");
    }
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
            rewrite known(n) => (n === n) using unfold!(known(n)); _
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
        source.replace("capture(n) < 18446744073709551616", "capture(n) < 42"),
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
            match x { Envelope::Payload(None) => 7 }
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
    let (_, diagnostics) = elaborate(&shadowed);
    assert!(diagnostics.is_empty(), "{diagnostics}");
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
        fn learn() -> () gives(@(P())) { rewrite P() => 0 === 0 using unfold!(P()); () }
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
    let (_, overlapping) = elaborate(&source.replace("p.right = 42u32;", "p.left = 42u32;"));
    assert!(overlapping.contains("error[P0307]"), "{overlapping}");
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
    let (_, stale) = elaborate(&source.replace("prove(before === 7)", "prove(n === 7)"));
    assert!(stale.contains("error[P0200]"), "{stale}");
    for illegal in [
        source.replace("slot = 42u32; false", "n = 42u32; false"),
        source.replace("true } => slot,", "true } => n,"),
    ] {
        let (_, held) = elaborate(&illegal);
        assert!(
            held.contains("error[P0307]") && held.contains("`slot`, an alias of `n`"),
            "{held}"
        );
    }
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
    let (_, diagnostics) = elaborate(&source.replace(
        "visited = true;",
        "prove(x === Reading::Value(n)) by before; visited = true;",
    ));
    assert!(diagnostics.contains("P0200"), "{diagnostics}");
    for source in [
        source.replace("ready(&s)", "{ s = Sample::Value(7); false }"),
        source
            .replace("s: &Sample", "s: Sample")
            .replace("ready(&s)", "ready(s)"),
    ] {
        let (_, diagnostics) = elaborate(&source);
        assert!(
            diagnostics.contains("changing or moving a non-Copy payload in a match guard"),
            "{diagnostics}"
        );
    }
}

#[test]
fn a_nested_linear_match_transfers_its_payload_exactly_once() {
    let source = include_str!("nested-linear-match.prvb");
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();
    let double_use = source.replace(
        "Envelope::Item(Reading::Ready(_)) => consume(e),",
        "Envelope::Item(Reading::Ready(_)) => { let first = consume(e); consume(e) },",
    );
    let (bad, diagnostics) = elaborate(&double_use);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let error = proverb_core::check_program(&bad.program).unwrap_err();
    assert!(error.to_string().contains("not whole: e"), "{error}");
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
fn restoring_an_owned_local_requires_the_previous_linear_value_to_be_consumed() {
    let source = include_str!("nested-linear-match.prvb");
    let bad = source.replace("let original = consume(e);", "let original = 39u32;");
    let (core, diagnostics) = elaborate(&bad);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let error = proverb_core::check_program(&core.program).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("end e: it still holds a value that cannot be discarded"),
        "{error}"
    );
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
    for access in ["p.value = 1u32;", "let snapshot = p;"] {
        let (_, conflict) = elaborate(&source.replace("value = 21u32;", access));
        assert!(conflict.contains("error[P0307]"), "{conflict}");
    }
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
    let leaking = source
        .replace("{ b = false; false }", "{ b = true; false }")
        .replace(
            "value = true; prove(value === true);",
            "prove(value === true); value = true;",
        );
    let (_, guard_only) = elaborate(&leaking);
    assert!(guard_only.contains("error[P0312]"), "{guard_only}");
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
        source.replace("rewrite identity(n) => n using unfold!(identity(n));", ""),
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
    let (_, diagnostics) = elaborate(&shadowed);
    assert!(
        diagnostics.contains("a proof statement in unreachable source"),
        "{diagnostics}"
    );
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
    let wrong = source.replace(
        "prove(t === Ticket::Seat(n))",
        "prove(t === Ticket::Row(n))",
    );
    let (_, errors) = elaborate(&wrong);
    assert!(errors.contains("P0200"), "{errors}");
    let moved = source.replace("prove(h === h)", "prove(t === Ticket::Seat(n)) by h");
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
    let (core, diagnostics) = elaborate(&wrong);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    let error = proverb_core::check_program(&core.program).unwrap_err();
    assert!(error.to_string().contains("it is held by &"), "{error}");
}

#[test]
fn a_proof_in_a_mutating_guard_reads_its_private_copy() {
    let source = r#"
        #[derive(!Discard)]
        enum Ticket { Seat(u32), Row(u32) }
        fn read(t: Ticket) -> u32 {
            match t { Ticket::Seat(n) => n, Ticket::Row(n) => n }
        }
        fn choose(t: Ticket, take: bool) -> u32 {
            match t {
                Ticket::Seat(mut n) if { n = 42; prove(n === 42); take } => n,
                _ => read(t)
            }
        }
    "#;
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let (_, diagnostics) = elaborate(&source.replace("prove(n === 42)", "prove(n === 7)"));
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
}

#[test]
fn a_guard_checks_proofs_against_its_private_aggregate_copy() {
    let source = r#"
        #[derive(Copy)] struct Badge { value: u32 }
        #[derive(!Discard)] enum Ticket { Seat(Badge), Row(Badge) }
        fn read(t: Ticket) -> Badge {
            match t { Ticket::Seat(n) => n, Ticket::Row(n) => n }
        }
        fn choose(t: Ticket, take: bool) -> Badge {
            match t {
                Ticket::Seat(mut n) if {
                    n = Badge { value: 42 };
                    prove(n.value === 42);
                    take
                } => n,
                _ => read(t)
            }
        }
    "#;
    let (core, diagnostics) = elaborate(source);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    proverb_core::check_program(&core.program).unwrap();

    let (_, diagnostics) =
        elaborate(&source.replace("prove(n.value === 42)", "prove(n.value === 7)"));
    assert!(diagnostics.contains("P0312"), "{diagnostics}");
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

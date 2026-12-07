//! Trait values (RFC 0012) run in both profiles and every backend.
//! gen.any.compile: each destructure is specialized for every witness, so a
//! program with trait values is specialized in the development profile too.

use proverb_testkit::{fixtures, run_cranelift, run_llvm, run_program};

#[test]
fn accepted_trait_value_programs_run_to_their_stated_results() {
    let mut ran = 0;
    for (path, fixture) in fixtures() {
        if !fixture.rule.starts_with("gen.any.") || fixture.expect != "accept" {
            continue;
        }
        let Some(expected) = &fixture.run else {
            continue;
        };
        let expected = expected.clone();
        let program = &fixture.program;
        for optimized in [false, true] {
            assert_eq!(
                run_program(program, optimized, true).as_ref(),
                Ok(&expected),
                "{} (C, optimized={optimized})",
                path.display()
            );
            assert_eq!(
                run_cranelift(program, optimized).as_ref(),
                Ok(&expected),
                "{} (Cranelift, optimized={optimized})",
                path.display()
            );
            assert_eq!(
                run_llvm(program, optimized).as_ref(),
                Ok(&expected),
                "{} (LLVM, optimized={optimized})",
                path.display()
            );
        }
        ran += 1;
    }
    assert!(ran >= 5, "expected the exported trait value programs, ran {ran}");
}

#[test]
fn each_witness_gets_one_variant_and_each_destructure_one_arm_per_witness() {
    let (_, fixture) = fixtures()
        .into_iter()
        .find(|(_, f)| f.name == "two hidden types share one trait value type")
        .unwrap();
    let specialized =
        proverb_core::generics::specialize::Specialized::new(&fixture.program).unwrap();
    let program = specialized.program();
    let tagged: Vec<_> = program
        .enums
        .iter()
        .filter(|e| e.variants.iter().all(|(v, _)| v.starts_with("$witness ")))
        .collect();
    assert_eq!(tagged.len(), 1);
    assert_eq!(tagged[0].variants.len(), 2);
}

/// From source: aliases, `Any(..)` and `Alias(..)` constructions, a generic
/// constructor bounded by `Prebuilt`, destructures at a function's top
/// level and in a nested block, a destructured type hidden again, and
/// destructures under `&` and `&mut`, of parameters and of `&d`, and
/// trait value patterns in `match`, alone and in an enum's payload.
#[test]
fn source_trait_values_build_and_run() {
    for (name, text, expected) in [
        ("static", include_str!("trait_values_static.prvb"), "returns 12"),
        ("source", include_str!("trait_values_source.prvb"), "returns 611"),
        ("borrowed", include_str!("trait_values_borrowed.prvb"), "returns 41"),
        ("match", include_str!("trait_values_match.prvb"), "returns 25"),
    ] {
        let resolved = proverb_resolve::resolve(vec![proverb_resolve::PackageSource {
            name: name.into(),
            standard: false,
            shown_under: name.into(),
            files: vec![("main.prvb".into(), text.into())],
        }]);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let output = proverb_elab::elaborate(&resolved, &checked, 1);
        assert!(output.diags.is_empty(), "{}", output.render(&resolved));
        for optimized in [false, true] {
            assert_eq!(
                run_program(&output.program, optimized, true).as_deref(),
                Ok(expected),
                "{name} (C, optimized={optimized})"
            );
            assert_eq!(
                run_cranelift(&output.program, optimized).as_deref(),
                Ok(expected),
                "{name} (Cranelift, optimized={optimized})"
            );
            assert_eq!(
                run_llvm(&output.program, optimized).as_deref(),
                Ok(expected),
                "{name} (LLVM, optimized={optimized})"
            );
        }
    }
}

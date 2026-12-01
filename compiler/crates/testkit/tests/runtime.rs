use proverb_erase::{Checked, erase};
use proverb_testkit::*;

#[test]
fn compiled_programs_match_lean_with_and_without_optimization() {
    let mut accepted = 0;
    for (path, f) in fixtures() {
        if f.expect != "accept" {
            assert!(
                Checked::new(&f.program).is_err(),
                "{} reached erasure",
                path.display()
            );
            continue;
        }
        accepted += 1;
        for optimized in [false, true] {
            let actual = run_program(&f.program, optimized, true)
                .unwrap_or_else(|e| panic!("{} (optimized={optimized}): {e}", path.display()));
            assert_eq!(
                actual,
                f.lean.outcome,
                "{} (optimized={optimized})",
                path.display()
            );
        }
    }
    assert!(accepted >= 25);
}

#[test]
fn erasure_and_generation_are_deterministic_and_remove_logical_fields() {
    for (_, f) in fixtures().into_iter().filter(|(_, f)| f.expect == "accept") {
        let checked = Checked::new(&f.program).unwrap();
        let one = erase(&checked, 1).unwrap();
        assert_eq!(one, erase(&checked, 8).unwrap());
        let mut options = test_options();
        options.threads = 1;
        let c = proverb_backend_c::emit(&one, &options).unwrap();
        options.threads = 8;
        assert_eq!(c, proverb_backend_c::emit(&one, &options).unwrap());
        let text = serde_json::to_string(&one).unwrap();
        for ghost in [
            "PointsTo", "Uninit", "Alive", "needs_p", "gives_p", "Prove", "Unpack", "Pack",
        ] {
            assert!(
                !text.contains(&format!("\"{ghost}\"")),
                "logical data survived erasure: {ghost}"
            );
        }
        if let Some(b) = one.structs.iter().find(|s| s.name == "Box") {
            assert_eq!(
                b.fields.iter().map(|f| f.name.as_str()).collect::<Vec<_>>(),
                ["p", "val"]
            );
        }
    }
}

#[test]
fn trusted_calls_need_explicit_bindings_with_matching_signatures() {
    let all = fixtures();
    let ticket = &all
        .iter()
        .find(|(_, f)| f.name == "linear value consumed")
        .unwrap()
        .1
        .program;
    let ir = erase(&Checked::new(ticket).unwrap(), 1).unwrap();
    assert_eq!(
        proverb_backend_c::emit(&ir, &proverb_backend_c::Options::model_memory()).unwrap_err(),
        "mint: no trusted runtime binding was supplied"
    );
    let memory = &all
        .iter()
        .find(|(_, f)| f.name == "allocate, write, read, free")
        .unwrap()
        .1
        .program;
    let ir = erase(&Checked::new(memory).unwrap(), 1).unwrap();
    let mut options = test_options();
    options
        .bindings
        .insert("alloc".into(), proverb_backend_c::Binding::FreeU32);
    assert_eq!(
        proverb_backend_c::emit(&ir, &options).unwrap_err(),
        "alloc: trusted binding does not match its erased signature"
    );
}

#[test]
fn both_c_entry_points_reject_malformed_ir_before_indexing_it() {
    let (_, fixture) = fixtures()
        .into_iter()
        .find(|(_, f)| f.expect == "accept")
        .unwrap();
    let mut ir = erase(&Checked::new(&fixture.program).unwrap(), 1).unwrap();
    let function = ir.functions.iter_mut().find(|f| f.body.is_some()).unwrap();
    function.body = Some(proverb_erase::StmtId(usize::MAX));
    let expected = format!(
        "invalid runtime IR: {}: unknown body statement",
        function.name
    );
    assert_eq!(
        proverb_backend_c::emit(&ir, &test_options()).unwrap_err(),
        expected
    );
    assert_eq!(proverb_backend_c::header(&ir).unwrap_err(), expected);
}

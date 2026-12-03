use proverb_testkit::*;

#[test]
fn native_programs_match_lean_in_both_profiles() {
    let mut accepted = 0;
    for (path, fixture) in fixtures() {
        if fixture.expect != "accept" {
            assert!(
                run_llvm(&fixture.program, false).is_err(),
                "{} reached native execution",
                path.display()
            );
            continue;
        }
        accepted += 1;
        for optimized in [false, true] {
            let got = run_llvm(&fixture.program, optimized)
                .unwrap_or_else(|e| panic!("{} (optimized={optimized}): {e}", path.display()));
            assert_eq!(
                got,
                fixture.lean.outcome,
                "{} (optimized={optimized})",
                path.display()
            );
        }
    }
    assert!(accepted >= 45);
}

#[test]
fn native_output_is_deterministic_and_malformed_ir_is_rejected() {
    use proverb_erase::{Checked, StmtId, erase};
    let (_, fixture) = fixtures()
        .into_iter()
        .find(|(_, f)| f.name == "allocate, write, read, free")
        .unwrap();
    let mut ir = erase(&Checked::new(&fixture.program).unwrap(), 1).unwrap();
    ir.functions
        .iter_mut()
        .find(|f| f.name == "main")
        .unwrap()
        .linkage = proverb_erase::Linkage::Export("test_main".into());
    let mut options = test_options();
    options.threads = 1;
    let native = proverb_backend_llvm::NativeOptions {
        optimize: true,
        retain_ir: true,
    };
    let one = proverb_backend_llvm::emit(&ir, &options, &native).unwrap();
    options.threads = 8;
    let many = proverb_backend_llvm::emit(&ir, &options, &native).unwrap();
    assert_eq!(one.object, many.object);
    assert_eq!(one.ir, many.ir);
    assert!(one.ir.unwrap().contains("target triple"));
    ir.functions
        .iter_mut()
        .find(|f| f.body.is_some())
        .unwrap()
        .body = Some(StmtId(usize::MAX));
    let error = proverb_backend_llvm::emit(&ir, &options, &native)
        .err()
        .unwrap();
    assert!(error.starts_with("invalid runtime IR:"));
}

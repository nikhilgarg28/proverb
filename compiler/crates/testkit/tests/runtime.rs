use proverb_erase::{Checked, erase};
use proverb_testkit::*;

#[test]
fn runtime_deed_transfer_preserves_the_call_in_both_profiles() {
    use proverb_core::{DeedStep, Fixture, RVal, Stmt, generics::specialize::Specialized};

    let fixture = Fixture::from_json(include_str!(
        "../../../../litmus-core/a-runtime-call-transfers-an-owned-deed-with-a-data-argument.accept.json"
    ))
    .unwrap();
    fn remove_ghosts(statement: &mut Stmt) {
        match statement {
            Stmt::Block(code) => code.iter_mut().for_each(remove_ghosts),
            Stmt::DeedStep(step) => {
                *statement = match step.as_ref() {
                    DeedStep::RuntimeCall(destination, name, arguments, ..) => Stmt::Assign(
                        destination.clone(),
                        RVal::Call(name.clone(), arguments.clone(), vec![], vec![]),
                    ),
                    _ => Stmt::Skip,
                };
            }
            Stmt::Ret(_, deeds) => deeds.clear(),
            _ => {}
        }
    }
    let mut ordinary = fixture.program.clone();
    for function in &mut ordinary.fns {
        function.deed_contract = None;
        if let Some(body) = &mut function.body {
            remove_ghosts(body);
        }
    }

    for release in [false, true] {
        let compiled;
        let control;
        let (checked, baseline) = if release {
            compiled = Specialized::new(&fixture.program).unwrap();
            control = Specialized::new(&ordinary).unwrap();
            (compiled.program(), control.program())
        } else {
            (&fixture.program, &ordinary)
        };
        let emit_ir =
            |p| serde_json::to_value(erase(&Checked::new(p).unwrap(), 1).unwrap()).unwrap();
        assert_eq!(emit_ir(checked), emit_ir(baseline));
        assert_eq!(run_program(checked, release, true).unwrap(), "returns 42");
        assert_eq!(run_cranelift(checked, release).unwrap(), "returns 42");
        assert_eq!(run_llvm(checked, release).unwrap(), "returns 42");
    }
}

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
fn portable_wide_integer_fixtures_match_lean() {
    let mut checked = 0;
    for (path, f) in fixtures() {
        if f.expect != "accept"
            || !matches!(
                f.program.fn_("main").map(|f| &f.ret),
                Some(proverb_core::Ty::Int(128) | proverb_core::Ty::SInt(128))
            )
        {
            continue;
        }
        checked += 1;
        for optimized in [false, true] {
            let actual = run_program_portable_int128(&f.program, optimized, true)
                .unwrap_or_else(|e| panic!("{} (optimized={optimized}): {e}", path.display()));
            assert_eq!(
                actual,
                f.lean.outcome,
                "{} (optimized={optimized})",
                path.display()
            );
        }
    }
    assert!(checked >= 25);
}

#[test]
fn erasure_and_generation_are_deterministic_and_remove_logical_fields() {
    let mut structs_with_permission_fields = 0;
    for (path, f) in fixtures().into_iter().filter(|(_, f)| f.expect == "accept") {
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
        // A struct keeps its runtime fields, in order, and loses each field
        // of permission type. The expectation is read off the declaration,
        // whatever the struct is called.
        for declared in &f.program.structs {
            let runtime = declared
                .fields
                .iter()
                .filter(|(_, ty)| !matches!(ty, proverb_core::Ty::Perm(..)))
                .map(|(name, _)| name.as_str())
                .collect::<Vec<_>>();
            if runtime.len() != declared.fields.len() {
                structs_with_permission_fields += 1;
            }
            let erased = one
                .structs
                .iter()
                .find(|s| s.name == declared.name)
                .unwrap_or_else(|| panic!("{}: no struct {}", path.display(), declared.name));
            assert_eq!(
                erased
                    .fields
                    .iter()
                    .map(|f| f.name.as_str())
                    .collect::<Vec<_>>(),
                runtime,
                "{}: struct {}",
                path.display(),
                declared.name
            );
        }
    }
    assert!(structs_with_permission_fields > 0);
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

#[test]
fn zero_sized_fields_add_no_native_storage() {
    let all = fixtures();
    let f = &all
        .iter()
        .find(|(_, f)| f.name == "zero-sized fields add no payload to a struct")
        .unwrap()
        .1;
    let ir = erase(&Checked::new(&f.program).unwrap(), 1).unwrap();
    let mixed = ir
        .structs
        .iter()
        .position(|s| s.name == "MixedZero")
        .unwrap();
    let c = proverb_backend_c::emit(&ir, &test_options()).unwrap();
    assert!(!c.contains("unsigned char empty"));
    let checks = format!(
        "_Static_assert(sizeof(pv_s{mixed}) == sizeof(uint32_t), \"zero-sized fields took storage\");\n_Static_assert(_Alignof(pv_s{mixed}) == _Alignof(uint32_t), \"zero-sized fields changed alignment\");\nint main(void) {{ return 0; }}\n"
    );
    let c = c + &proverb_backend_c::namespace_types(&ir, &checks);
    assert_eq!(run_c(&c, false, true).unwrap(), "");
}

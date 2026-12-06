use proverb_core::*;
use proverb_erase::{Checked, erase};
use proverb_testkit::{run_c, run_c_with_objects, test_options};

fn function(name: &str, params: Vec<Param>, ret: Ty, body: Option<Stmt>) -> FnDecl {
    FnDecl {
        trusted: None,
        intrinsic: None,
        resource_step: false,
        lresults: vec![],
        ret_mode: Mode::Val,
        typed_postcondition: None,
        name: name.into(),
        linkage: Linkage::Export(name.into()),
        params,
        ret,
        body,
        lparams: vec![],
        needs: vec![],
        needs_p: vec![],
        gives: vec![],
        gives_p: vec![],
    }
}
fn copy(name: &str) -> Operand {
    Operand::Copy(Place::Loc(name.into()))
}
fn param(name: &str, ty: Ty) -> Param {
    Param {
        name: name.into(),
        mode: Mode::Val,
        ty,
    }
}
fn abi_program() -> (Program, String) {
    let mut p = Program {
        logical_definitions: vec![],
        generics: Default::default(),
        target: None,
        scopes: vec![],
        statics: vec![],
        type_exports: vec![],
        structs: vec![],
        enums: vec![],
        perms: vec![],
        fns: vec![],
    };
    let mut caller = String::from("#include <stdio.h>\nint main(void) {\n");
    // One and two INTEGER eightbytes, memory returns, memory arguments, and
    // whole-aggregate spill when earlier arguments exhaust the GPR budget.
    for fields in 1..=6 {
        let name = format!("Record{fields}");
        let ty = Ty::Named(name.clone());
        p.structs.push(StructDecl {
            representation: proverb_core::syntax::StructRepresentation::Ordinary,
            model_origin: None,
            linear: false,
            invariants: vec![],
            name: name.clone(),
            linkage: Linkage::Export(name.clone()),
            copy: true,
            plain: true,
            fields: (0..fields)
                .map(|i| (format!("field{i}"), Ty::Int(32)))
                .collect(),
        });
        for prefix in 0..=8 {
            let f = format!("combine{fields}with{prefix}");
            let mut params = (0..prefix)
                .map(|i| param(&format!("before{i}"), Ty::Int(32)))
                .collect::<Vec<_>>();
            params.push(param("value", ty.clone()));
            params.push(param("after", Ty::Int(32)));
            let mut body = vec![
                Stmt::Var("sum".into(), Ty::Int(32)),
                Stmt::Assign(
                    Place::Loc("sum".into()),
                    RVal::Prim(
                        "add".into(),
                        Operand::Copy(Place::Field("value".into(), "field0".into())),
                        copy("after"),
                    ),
                ),
            ];
            let mut sum = "sum".to_string();
            for i in 0..prefix {
                let next = format!("sum{i}");
                body.push(Stmt::Var(next.clone(), Ty::Int(32)));
                body.push(Stmt::Assign(
                    Place::Loc(next.clone()),
                    RVal::Prim("add".into(), copy(&sum), copy(&format!("before{i}"))),
                ));
                sum = next;
            }
            body.extend([
                Stmt::Var("out".into(), ty.clone()),
                Stmt::Assign(
                    Place::Loc("out".into()),
                    RVal::Struct(
                        name.clone(),
                        (0..fields)
                            .map(|i| {
                                (
                                    format!("field{i}"),
                                    if i == 0 {
                                        copy(&sum)
                                    } else {
                                        Operand::Copy(Place::Field(
                                            "value".into(),
                                            format!("field{i}"),
                                        ))
                                    },
                                )
                            })
                            .collect(),
                    ),
                ),
                Stmt::Ret(Operand::Move(Place::Loc("out".into())), vec![]),
            ]);
            p.fns
                .push(function(&f, params, ty.clone(), Some(Stmt::Block(body))));
            let values = (0..fields)
                .map(|i| (11 + i).to_string())
                .collect::<Vec<_>>()
                .join(", ");
            let mut args = (0..prefix)
                .map(|i| (100 + i).to_string())
                .collect::<Vec<_>>();
            args.push(format!("({name}){{{values}}}"));
            args.push("200".into());
            let expected = 211 + (0..prefix).map(|i| 100 + i).sum::<usize>();
            caller.push_str(&format!(
                "{{ {name} v = {f}({}); if (v.field0 != {expected}) return 1;",
                args.join(", ")
            ));
            for i in 1..fields {
                caller.push_str(&format!("if (v.field{i} != {}) return 2;", 11 + i));
            }
            caller.push_str("}\n");
        }
    }
    p.structs.push(StructDecl {
        representation: proverb_core::syntax::StructRepresentation::Ordinary,
        model_origin: None,
        linear: false,
        invariants: vec![],
        name: "Flags".into(),
        linkage: Linkage::Export("Flags".into()),
        copy: true,
        plain: true,
        fields: ["a", "b", "c"].map(|n| (n.into(), Ty::Bool)).to_vec(),
    });
    p.fns.push(function(
        "flags",
        vec![param("x", Ty::Named("Flags".into()))],
        Ty::Named("Flags".into()),
        Some(Stmt::Ret(copy("x"), vec![])),
    ));
    caller.push_str("{ Flags f = flags((Flags){true, false, true}); if (!f.a || f.b || !f.c) return 3; }\nputs(\"ABI OK\"); return 0; }\n");
    (p, caller)
}
#[test]
fn aggregate_c_abi_matches_c_across_register_and_stack_boundaries() {
    let (p, caller) = abi_program();
    let ir = erase(&Checked::new(&p).unwrap(), 1).unwrap();
    let header = proverb_backend_c::header(&ir).unwrap();
    let options = test_options();
    let source = format!(
        "{}\n{caller}",
        proverb_backend_c::emit(&ir, &options).unwrap()
    );
    assert_eq!(run_c(&source, true, true).unwrap(), "ABI OK");
    for (llvm, optimize) in [(false, false), (false, true), (true, false), (true, true)] {
        let object = emit_object(
            llvm,
            &ir,
            &options,
            &proverb_backend_cranelift::NativeOptions {
                skip_verifier: false,
                optimize,
                runtime: proverb_backend_cranelift::Runtime::Hosted,
                retain_ir: false,
            },
        )
        .unwrap();
        assert_eq!(
            run_c_with_objects(&format!("{header}\n{caller}"), &[&object], true, false).unwrap(),
            "ABI OK"
        );
    }
}

#[test]
fn trusted_c_bindings_return_small_and_large_aggregates() {
    for fields in [1, 3, 6] {
        let ty = Ty::Named("Record".into());
        let mut imported = function(
            "foreign_echo",
            vec![param("x", ty.clone())],
            ty.clone(),
            None,
        );
        imported.linkage = Linkage::Internal;
        imported.trusted = Some("test C aggregate binding".into());
        let mut p = Program {
            logical_definitions: vec![],
            generics: Default::default(),
            target: None,
            scopes: vec![],
            statics: vec![],
            type_exports: vec![],
            perms: vec![],
            enums: vec![],
            structs: vec![StructDecl {
                representation: proverb_core::syntax::StructRepresentation::Ordinary,
                model_origin: None,
                linear: false,
                invariants: vec![],
                name: "Record".into(),
                linkage: Linkage::Export("Record".into()),
                copy: true,
                plain: true,
                fields: (0..fields)
                    .map(|i| (format!("field{i}"), Ty::Int(32)))
                    .collect(),
            }],
            fns: vec![
                imported,
                function(
                    "echo",
                    vec![param("x", ty.clone())],
                    ty.clone(),
                    Some(Stmt::Block(vec![
                        Stmt::Var("out".into(), ty.clone()),
                        Stmt::Assign(
                            Place::Loc("out".into()),
                            RVal::Call(
                                "foreign_echo".into(),
                                vec![Arg::Val(copy("x"))],
                                vec![],
                                vec![],
                            ),
                        ),
                        Stmt::Ret(Operand::Move(Place::Loc("out".into())), vec![]),
                    ])),
                ),
            ],
        };
        // The nested record begins at byte 4, so its address cannot carry
        // the eight-byte alignment required by a native stack-argument copy.
        p.structs.push(StructDecl {
            representation: proverb_core::syntax::StructRepresentation::Ordinary,
            model_origin: None,
            linear: false,
            invariants: vec![],
            name: "Outer".into(),
            linkage: Linkage::Export("Outer".into()),
            copy: true,
            plain: true,
            fields: vec![
                ("prefix".into(), Ty::Int(32)),
                ("record".into(), ty.clone()),
            ],
        });
        p.fns.push(function(
            "nested",
            vec![param("x", Ty::Named("Outer".into()))],
            ty.clone(),
            Some(Stmt::Block(vec![
                Stmt::Var("out".into(), ty.clone()),
                Stmt::Assign(
                    Place::Loc("out".into()),
                    RVal::Call(
                        "foreign_echo".into(),
                        vec![Arg::Val(Operand::Copy(Place::Field(
                            "x".into(),
                            "record".into(),
                        )))],
                        vec![],
                        vec![],
                    ),
                ),
                Stmt::Ret(Operand::Move(Place::Loc("out".into())), vec![]),
            ])),
        ));
        // Multiple declarations may bind the same C implementation.
        let mut alias = p.fns[0].clone();
        alias.name = "foreign_echo_alias".into();
        let mut forward = p.fns[1].clone();
        forward.name = "echo_alias".into();
        forward.linkage = Linkage::Export("echo_alias".into());
        let Some(Stmt::Block(statements)) = &mut forward.body else {
            unreachable!()
        };
        let Stmt::Assign(_, RVal::Call(name, ..)) = &mut statements[1] else {
            unreachable!()
        };
        *name = alias.name.clone();
        p.fns.extend([alias, forward]);
        let ir = erase(&Checked::new(&p).unwrap(), 1).unwrap();
        let mut options = test_options();
        options.bindings.insert(
            "foreign_echo".into(),
            proverb_backend_c::Binding::External("foreign_echo".into()),
        );
        options.bindings.insert(
            "foreign_echo_alias".into(),
            proverb_backend_c::Binding::External("foreign_echo".into()),
        );
        let source = format!(
            "{}\n#include <stdio.h>\nRecord foreign_echo(Record x) {{ x.field0 += 123; return x; }}\nint main(void) {{ Record r = {{0}}; r.field0 = 7; Record out = echo(r); if (out.field0 != 130 || echo_alias(r).field0 != 130 || nested((Outer){{ .prefix = 5, .record = r }}).field0 != 130) return 1; puts(\"ABI OK\"); return 0; }}\n",
            proverb_backend_c::header(&ir).unwrap()
        );
        for (llvm, optimize) in [(false, false), (false, true), (true, false), (true, true)] {
            let object = emit_object(
                llvm,
                &ir,
                &options,
                &proverb_backend_cranelift::NativeOptions {
                    skip_verifier: false,
                    optimize,
                    runtime: proverb_backend_cranelift::Runtime::Hosted,
                    retain_ir: false,
                },
            )
            .unwrap();
            assert_eq!(
                run_c_with_objects(&source, &[&object], true, false).unwrap(),
                "ABI OK"
            );
        }
    }
}

fn emit_object(
    llvm: bool,
    ir: &proverb_erase::Program,
    options: &proverb_backend_c::Options,
    native: &proverb_backend_cranelift::NativeOptions,
) -> Result<Vec<u8>, String> {
    if llvm {
        proverb_backend_llvm::emit(
            ir,
            options,
            &proverb_backend_llvm::NativeOptions {
                optimize: native.optimize,
                retain_ir: native.retain_ir,
            },
        )
        .map(|out| out.object)
    } else {
        proverb_backend_cranelift::emit(ir, options, native).map(|out| out.object)
    }
}

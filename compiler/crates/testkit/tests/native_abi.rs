//! Check the actual source-to-C ABI, including trusted imports.
use proverb_erase::chapter13::{Erasure, Foreign, Specialization};
use proverb_target::Target;
use proverb_testkit::checked;
use proverb_testkit::{run_c, run_c_with_objects, test_options};
use std::fmt::Write;

fn compile(source: &str) -> proverb_erase::Program {
    let target = Target::host();
    checked::with_program(source, target, |checked, _| {
        // Export just this test package, leaving the library private.
        let mut foreign = Foreign::default();
        let p = checked.program();
        for (name, sig) in &p.fns {
            if sig.c_abi
                && let Some(symbol) = name.strip_prefix("example::")
                && p.bodies.iter().any(|(n, _)| n == name)
            {
                foreign
                    .functions
                    .insert(name.clone(), (symbol.into(), Default::default()));
            }
        }
        for item in &p.structs {
            if item.c_abi
                && let Some(symbol) = item.name.strip_prefix("example::")
            {
                foreign
                    .structs
                    .push((item.name.clone(), Some(symbol.into())));
            }
        }
        Erasure::new(&checked, target, Specialization::AlwaysSpecialize)
            .unwrap()
            .collect_foreign(1, &foreign)
            .unwrap()
    })
    .unwrap()
}

fn record(name: &str, fields: usize) -> String {
    let mut source = format!("#[derive(Copy)] pub extern struct {name} {{");
    for i in 0..fields {
        write!(source, "pub field{i}: u32, ").unwrap();
    }
    source.push_str("}\n");
    source
}

fn abi_program() -> (String, String) {
    let mut source = String::new();
    let mut caller = String::from("#include <stdio.h>\nint main(void) {\n");
    // One and two INTEGER eightbytes, memory returns, memory arguments, and
    // whole-aggregate spill when earlier arguments exhaust the GPR budget.
    for fields in 1..=6 {
        let name = format!("Record{fields}");
        source.push_str(&record(&name, fields));
        for prefix in 0..=8 {
            let f = format!("combine{fields}with{prefix}");
            write!(source, "pub extern fn {f}(").unwrap();
            for i in 0..prefix {
                write!(source, "before{i}: u32, ").unwrap();
            }
            write!(source,"value: {name}, after: u32) -> {name} {{ {name} {{ field0: value.field0.wrapping_add(after)").unwrap();
            for i in 0..prefix {
                write!(source, ".wrapping_add(before{i})").unwrap();
            }
            for i in 1..fields {
                write!(source, ", field{i}: value.field{i}").unwrap();
            }
            source.push_str(" } }\n");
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
    source.push_str(
        "#[derive(Copy)] pub extern struct Flags { pub a: bool, pub b: bool, pub c: bool }
        pub extern fn flags(x: Flags) -> Flags { x }",
    );
    caller.push_str("{ Flags f = flags((Flags){true, false, true}); if (!f.a || f.b || !f.c) return 3; }\nputs(\"ABI OK\"); return 0; }\n");
    (source, caller)
}
#[test]
fn aggregate_c_abi_matches_c_across_register_and_stack_boundaries() {
    let (p, caller) = abi_program();
    let ir = compile(&p);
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
                optimize,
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
        // The nested record starts at byte four, below stack-argument alignment.
        let source = record("Record", fields)
            + r#"
#[derive(Copy)] pub extern struct Outer { pub prefix: u32, pub record: Record }
use "echo.h" {
    trusted "test C aggregate binding" fn foreign_echo(x: Record) -> Record;
    trusted "test C aggregate binding" fn foreign_echo_alias(x: Record) -> Record;
}
pub extern fn echo(x: Record) -> Record { foreign_echo(x) }
pub extern fn echo_alias(x: Record) -> Record { foreign_echo_alias(x) }
pub extern fn nested(x: Outer) -> Record { foreign_echo(x.record) }
 "#;
        let ir = compile(&source);
        let mut options = test_options();
        options.bindings.insert(
            "example::foreign_echo".into(),
            proverb_backend_c::Binding::External("foreign_echo".into()),
        );
        options.bindings.insert(
            "example::foreign_echo_alias".into(),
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
                    optimize,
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
                ..Default::default()
            },
        )
        .map(|out| out.object)
    } else {
        proverb_backend_cranelift::emit(ir, options, native).map(|out| out.object)
    }
}

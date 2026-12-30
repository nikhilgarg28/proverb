use super::*;

use proverb_erase::Linkage;

/// Run an erased program's `main` natively, through Cranelift or LLVM, and
/// print its result as the C harness does: `returns <value>`.
///
/// The IR gains an exported `test_entry` that calls `main` and passes its
/// result to a bodyless observer, bound to a C function that prints it.
pub fn run_ir_native(ir: &Program, optimized: bool, llvm: bool) -> Result<String> {
    use proverb_erase::{
        Arg, Function, Local, LocalId, Operand, Param, Place, Stmt, StmtId, TypeId, Value,
    };
    let mut ir = ir.clone();
    let main = ir
        .functions
        .iter()
        .position(|f| f.name == "main")
        .ok_or("no main")?;
    if !ir.functions[main].params.is_empty() {
        return Err("main takes parameters".into());
    }
    let result = ir.functions[main].result;
    let unit = ir
        .types
        .iter()
        .position(|t| *t == Type::Unit)
        .map(TypeId)
        .ok_or("no unit type")?;
    // A result with no runtime payload, such as a struct whose fields are
    // all erased, is observed as `()`, and a struct whose runtime payload is
    // one value as that value, as Lean's run reports them.
    let empty = ir.zero_sized(result);
    let (path, leaf) = match ir.sole_payload(result) {
        Some(sole) if !empty => sole,
        _ => (vec![], result),
    };
    let observed_ty = if empty { unit } else { leaf };
    let wide = matches!(ir.types[observed_ty.0], Type::Integer { bits: 128, .. });
    let observed_place = Place {
        root: proverb_erase::Root::Local(LocalId(0)),
        path,
    };
    let observe = match &ir.types[observed_ty.0] {
        Type::U32 => {
            "void test_observe(uint32_t x) { printf(\"returns %\" PRIu32 \"\\n\", x); }".to_string()
        }
        Type::Integer {
            bits,
            signed: false,
        } if *bits <= 64 => format!(
            "void test_observe(uint{bits}_t x) {{ printf(\"returns %\" PRIu64 \"\\n\", (uint64_t)x); }}"
        ),
        Type::Integer { bits, signed: true } if *bits <= 64 => format!(
            "void test_observe(int{bits}_t x) {{ printf(\"returns %\" PRId64 \"\\n\", (int64_t)x); }}"
        ),
        Type::Bool => {
            "void test_observe(bool x) { printf(\"returns %s\\n\", x ? \"true\" : \"false\"); }"
                .into()
        }
        Type::Unit => "void test_observe(void) { puts(\"returns ()\"); }".into(),
        // A 128-bit result is passed by reference, as in `run_native`.
        Type::Integer { bits: 128, signed } => format!(
            "{WIDE_OBSERVER}{}",
            if *signed {
                "void test_observe(const test_i128 *p) { test_i128 n = *p; test_print_wide(n < 0 ? (test_u128)0 - (test_u128)n : (test_u128)n, n < 0); }"
            } else {
                "void test_observe(const test_u128 *p) { test_print_wide(*p, false); }"
            }
        ),
        other => {
            return Err(format!(
                "the harness cannot observe a result of type {other:?}"
            ));
        }
    };
    let observer = ir.functions.len();
    ir.functions.push(Function {
        name: "@test.observe".into(),
        linkage: Linkage::Internal,
        params: vec![Param {
            local: LocalId(0),
            mode: if wide {
                proverb_erase::Mode::Shared
            } else {
                proverb_erase::Mode::Value
            },
            limits: None,
            apart: true,
        }],
        result: unit,
        locals: vec![Local {
            name: "value".into(),
            ty: observed_ty,
        }],
        body: None,
        statements: vec![],
    });
    let (value, observed) = (LocalId(0), LocalId(1));
    ir.functions.push(Function {
        name: "@test.entry".into(),
        linkage: Linkage::Export("test_entry".into()),
        params: vec![],
        result: unit,
        locals: vec![
            Local {
                name: "result".into(),
                ty: result,
            },
            Local {
                name: "observed".into(),
                ty: unit,
            },
        ],
        body: Some(StmtId(3)),
        statements: vec![
            Stmt::Assign(Place::local(value), Value::Call(main, vec![])),
            Stmt::Assign(
                Place::local(observed),
                Value::Call(
                    observer,
                    vec![if wide {
                        Arg::Shared(observed_place)
                    } else if empty {
                        Arg::Value(Operand::Unit)
                    } else {
                        Arg::Value(Operand::Read(observed_place))
                    }],
                ),
            ),
            Stmt::Return(Operand::Unit),
            Stmt::Block(vec![StmtId(0), StmtId(1), StmtId(2)]),
        ],
    });
    let mut options = test_options();
    options.bindings.insert(
        "@test.observe".into(),
        proverb_backend_c::Binding::External("test_observe".into()),
    );
    let object = if llvm {
        proverb_backend_llvm::emit(
            &ir,
            &options,
            &proverb_backend_llvm::NativeOptions {
                optimize: optimized,
                ..Default::default()
            },
        )?
        .object
    } else {
        proverb_backend_cranelift::emit(
            &ir,
            &options,
            &proverb_backend_cranelift::NativeOptions {
                optimize: optimized,
                retain_ir: false,
            },
        )?
        .object
    };
    let mut harness = proverb_backend_c::header(&ir)?;
    harness.push_str("\n#include <stdio.h>\n#include <inttypes.h>\n");
    harness.push_str(&observe);
    harness.push_str("\nint main(void) { test_entry(); return 0; }\n");
    run_c_with_objects(&harness, &[&object], optimized, false)
}

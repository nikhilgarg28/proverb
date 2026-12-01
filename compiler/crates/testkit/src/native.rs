use super::*;
use proverb_backend_cranelift::{NativeOptions, emit};
use proverb_erase::Linkage;

/// Native objects are not sanitizer-instrumented. The C differential path
/// remains separately sanitized; both must agree with the Lean outcome.
pub fn run_cranelift(p: &proverb_core::Program, optimized: bool) -> Result<String> {
    proverb_core::foreign::check_test_entry(p)?;
    // Recheck the original contract with the standard extern-entry rules.
    // Only this test copy gains an explicit export for its separate C observer.
    let mut p = p.clone();
    p.fns.iter_mut().find(|f| f.name == "main").unwrap().linkage =
        Linkage::Export("test_entry".into());
    let checked = Checked::new(&p).map_err(|e| e.to_string())?;
    let ir = erase(&checked, 1).map_err(|e| e.to_string())?;
    let output = emit(
        &ir,
        &test_options(),
        &NativeOptions {
            optimize: optimized,
            retain_ir: false,
        },
    )?;
    let mut harness = proverb_backend_c::header(&ir)?;
    harness.push_str("\n#include <stdio.h>\n#include <inttypes.h>\n");
    for f in &ir.functions {
        if f.body.is_some() {
            continue;
        }
        match f.name.as_str() {
            "mint" => {
                let Type::Struct(s) = ir.types[f.result.0] else {
                    return Err("test mint does not return a struct".into());
                };
                if !ir.structs[s].fields.is_empty() || !f.params.is_empty() {
                    return Err("test mint signature changed".into());
                }
                harness.push_str("typedef struct { unsigned char empty; } test_ticket;\ntest_ticket test_mint(void) { return (test_ticket){0}; }\n");
            }
            "redeem" => {
                if f.params.len() != 1 || ir.types[f.result.0] != Type::Unit {
                    return Err("test redeem signature changed".into());
                }
                let Type::Struct(s) = ir.types[f.locals[f.params[0].local.0].ty.0] else {
                    return Err("test redeem does not accept a struct".into());
                };
                if !ir.structs[s].fields.is_empty() {
                    return Err("test redeem signature changed".into());
                }
                harness.push_str("typedef struct { unsigned char empty; } test_token;\ntypedef struct { unsigned char empty; } test_unit;\ntest_unit test_redeem(test_token v) { (void)v; return (test_unit){0}; }\n");
            }
            _ => (),
        }
    }
    let f = ir.functions.iter().find(|f| f.name == "main").unwrap();
    harness.push_str("int main(void) {\n");
    match ir.types[f.result.0] {
        Type::U32 => harness.push_str("printf(\"returns %\" PRIu32 \"\\n\", test_entry());\n"),
        Type::Bool => {
            harness.push_str("printf(\"returns %s\\n\", test_entry() ? \"true\" : \"false\");\n")
        }
        Type::Unit => harness.push_str("test_entry(); puts(\"returns ()\");\n"),
        _ => unreachable!(),
    }
    harness.push_str("return 0; }\n");
    run_c_with_objects(&harness, &[&output.object], optimized, false)
}

use super::*;

use proverb_erase::Linkage;

/// Native objects are not sanitizer-instrumented. The C differential path
/// remains separately sanitized; both must agree with the Lean outcome.
pub fn run_cranelift(p: &proverb_core::Program, optimized: bool) -> Result<String> {
    run_native(p, optimized, false)
}
pub fn run_llvm(p: &proverb_core::Program, optimized: bool) -> Result<String> {
    run_native(p, optimized, true)
}
fn run_native(p: &proverb_core::Program, optimized: bool, llvm: bool) -> Result<String> {
    proverb_core::foreign::check_test_entry(p)?;
    // Keep the public ABI conservative: a test-only ordinary wrapper calls
    // main and forwards its scalar result to an explicitly bound C observer.
    // The original entry is checked before constructing either declaration.
    use proverb_core as c;
    let mut p = p.clone();
    let main = p.fns.iter().find(|f| f.name == "main").unwrap().clone();
    if p.fns
        .iter()
        .any(|f| matches!(f.name.as_str(), "@test.entry" | "@test.observe"))
    {
        return Err("test adapter name collision".into());
    }
    let wide = matches!(main.ret, c::Ty::Int(128) | c::Ty::SInt(128));
    let result_place = c::Place::Loc("result".into());
    let argument = if wide {
        c::Arg::Shr(result_place)
    } else {
        c::Arg::Val(c::Operand::Move(result_place))
    };
    let mut entry = main.clone();
    entry.name = "@test.entry".into();
    entry.linkage = Linkage::Export("test_entry".into());
    entry.ret = c::Ty::Unit;
    entry.gives_p.clear();
    // The adapter has a new unit result; main retains and checks its own certificate.
    entry.typed_postcondition = None;
    entry.body = Some(c::Stmt::Block(vec![
        c::Stmt::Var("result".into(), main.ret.clone()),
        c::Stmt::Assign(
            c::Place::Loc("result".into()),
            c::RVal::Call("main".into(), vec![], vec![], vec![]),
        ),
        c::Stmt::Var("observed".into(), c::Ty::Unit),
        c::Stmt::Assign(
            c::Place::Loc("observed".into()),
            c::RVal::Call("@test.observe".into(), vec![argument], vec![], vec![]),
        ),
        c::Stmt::Ret(c::Operand::Unit, vec![]),
    ]));
    let mut observer = entry.clone();
    observer.name = "@test.observe".into();
    observer.trusted = Some("test harness records the returned value".into());
    observer.linkage = Linkage::Internal;
    observer.params = vec![c::Param {
        name: "value".into(),
        mode: if wide { c::Mode::Shr } else { c::Mode::Val },
        ty: main.ret.clone(),
    }];
    observer.body = None;
    p.fns.extend([observer, entry]);
    let checked = Checked::new(&p).map_err(|e| e.to_string())?;
    let ir = erase(&checked, 1).map_err(|e| e.to_string())?;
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
                retain_ir: false,
            },
        )?
        .object
    } else {
        proverb_backend_cranelift::emit(
            &ir,
            &options,
            &proverb_backend_cranelift::NativeOptions {
                skip_verifier: false,
                optimize: optimized,
                runtime: proverb_backend_cranelift::Runtime::Hosted,
                retain_ir: false,
            },
        )?
        .object
    };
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
                harness.push_str("void test_mint(void) {}\n");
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
                harness.push_str("void test_redeem(void) {}\n");
            }
            _ => (),
        }
    }
    if wide {
        harness.push_str(WIDE_OBSERVER);
    }
    match main.ret {
        c::Ty::Int(128) => harness.push_str("void test_observe(const test_u128 *p) { test_print_wide(*p, false); }\n"),
        c::Ty::SInt(128) => harness.push_str("void test_observe(const test_i128 *p) { test_i128 n = *p; test_print_wide(n < 0 ? (test_u128)0 - (test_u128)n : (test_u128)n, n < 0); }\n"),
        c::Ty::Int(bits) | c::Ty::TargetInt(bits, false) => harness.push_str(&format!("void test_observe(uint{bits}_t x) {{ printf(\"returns %\" PRIu64 \"\\n\", (uint64_t)x); }}\n")),
        c::Ty::SInt(bits) | c::Ty::TargetInt(bits, true) => harness.push_str(&format!("void test_observe(int{bits}_t x) {{ printf(\"returns %\" PRId64 \"\\n\", (int64_t)x); }}\n")),
        c::Ty::Bool => harness.push_str("void test_observe(bool x) { printf(\"returns %s\\n\", x ? \"true\" : \"false\"); }\n"),
        c::Ty::Unit => harness.push_str("void test_observe(void) { puts(\"returns ()\"); }\n"),
        _ => unreachable!(),
    }
    harness.push_str("int main(void) { test_entry(); return 0; }\n");
    run_c_with_objects(&harness, &[&object], optimized, false)
}

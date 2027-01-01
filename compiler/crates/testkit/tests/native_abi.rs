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
                && p.bodies.names().any(|n| n == name)
            {
                foreign.functions.insert(name.clone(), symbol.into());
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
import c "echo.h" {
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

/// A caller or callee fills the rest of a register around a number of 8 or 16
/// bits or leaves it open, and packs those on the stack or does not, as the
/// platform's C does. The C here is optimized, so that it relies on what the
/// platform promises and does nothing that it does not ask for.
#[test]
fn small_numbers_cross_in_registers_and_on_the_stack() {
    let source = r#"
import c "small.h" {
    trusted "test C small numbers" fn c_byte(x: u8, y: i8) -> u8;
    trusted "test C small numbers" fn c_signed(x: u32) -> i16;
    trusted "test C small numbers" fn c_truth(x: u32) -> bool;
    trusted "test C small numbers" fn c_many(a: u32, b: u32, c: u32, d: u32, e: u32, f: u32,
        g: u32, h: u32, i: u8, j: i16, k: bool, l: u64, m: i8, n: u32) -> i64;
}
pub extern fn wide(x: u8) -> u32 { x as u32 }
pub extern fn wide_signed(x: i16) -> i64 { x as i64 }
pub extern fn add(x: u8, y: u8) -> u8 { x.wrapping_add(y) }
pub extern fn add_signed(x: i8, y: i8) -> i8 { x.wrapping_add(y) }
pub extern fn low(x: u32) -> u16 { u16::truncate(x.wrapping_mul(3u32)) }
pub extern fn many(a: u32, b: u32, c: u32, d: u32, e: u32, f: u32, g: u32, h: u32, i: u8,
    j: i16, k: bool, l: u64, m: i8, n: u32) -> i64 {
    c_many(a, b, c, d, e, f, g, h, i, j, k, l, m, n)
}
pub extern fn through(x: u32) -> u32 {
    let byte = c_byte(200u8, -100i8) as u32;
    let truth = if c_truth(x) { 1000u32 } else { 0u32 };
    let signed = if c_signed(x) < 0i16 { 10000u32 } else { 0u32 };
    byte.wrapping_add(truth).wrapping_add(signed)
}
"#;
    let ir = compile(source);
    let mut options = test_options();
    for name in ["c_byte", "c_signed", "c_truth", "c_many"] {
        options.bindings.insert(
            format!("example::{name}"),
            proverb_backend_c::Binding::External(name.into()),
        );
    }
    let source = format!(
        "{}\n{}",
        proverb_backend_c::header(&ir).unwrap(),
        r#"
#include <stdio.h>
#define APART __attribute__((noinline))
APART uint8_t c_byte(uint8_t x, int8_t y) { return x + y; }
APART int16_t c_signed(uint32_t x) { return (int16_t)x; }
APART bool c_truth(uint32_t x) { return x & 1; }
APART int64_t c_many(uint32_t a, uint32_t b, uint32_t c, uint32_t d, uint32_t e, uint32_t f,
    uint32_t g, uint32_t h, uint8_t i, int16_t j, bool k, uint64_t l, int8_t m, uint32_t n) {
    return (int64_t)(a + b + c + d + e + f + g + h) + i * 1000 + j * 1000000ll
        + (k ? 7 : 0) + (int64_t)l + m * 100000000ll + n;
}
/* What it returns has bits that a narrower number loses. */
APART uint32_t hide(uint32_t x) { __asm__("" : "+r"(x)); return x; }
int main(void) {
    if (wide((uint8_t)hide(0x1234ff)) != 0xff) return 1;
    if (wide_signed((int16_t)hide(0x12348001)) != -32767) return 2;
    if ((uint32_t)add((uint8_t)hide(0x1c8), (uint8_t)hide(0x164)) != 44) return 3;
    if ((int32_t)add_signed((int8_t)hide(100), (int8_t)hide(100)) != -56) return 4;
    if ((uint32_t)low(hide(0x5fff)) != 0x1ffd) return 5;
    int64_t all = many(1, 2, 3, 4, 5, 6, 7, 8, (uint8_t)hide(0x1fe), (int16_t)hide(0x1fffd),
        hide(1), 1ull << 40, (int8_t)hide(0x1fb), 9);
    if (all != c_many(1, 2, 3, 4, 5, 6, 7, 8, 254, -3, true, 1ull << 40, -5, 9)) return 6;
    if (through(hide(0x18001)) != 100 + 1000 + 10000) return 7;
    if (through(hide(0x10002)) != 100) return 8;
    puts("ABI OK");
    return 0;
}
"#
    );
    for (llvm, optimize) in [(false, false), (false, true), (true, false), (true, true)] {
        let native = proverb_backend_cranelift::NativeOptions {
            optimize,
            retain_ir: false,
        };
        let object = emit_object(llvm, &ir, &options, &native).unwrap();
        let ran = run_c_with_objects(&source, &[&object], true, false);
        assert_eq!(ran.as_deref(), Ok("ABI OK"), "LLVM {llvm}, {optimize}");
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

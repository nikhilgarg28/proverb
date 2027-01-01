//! Disjoint large locals share one LLVM stack slot in a release build:
//! the `Start`/`End` markers erasure writes at a local's declaration and
//! end tell LLVM where its lifetime is, so locals never live together
//! take one place. Each program checks the contents of its large locals
//! after the exit kind it exercises, and the frame-size assertion here
//! makes sure the sharing actually happens: a wrong marker shows as a
//! wrong value only when slots are shared.
#[path = "common/source.rs"]
mod source;

use proverb_erase::chapter13::{Specialization, erase_with};
use proverb_target::Target;
use proverb_testkit::checked;

fn assert_source_returns_42(text: &str) {
    source::compare(text, "returns 42", false);
}

/// The largest stack adjustment in the disassembly of the exported entry
/// of the release LLVM object for `source`: the frame the optimizer and
/// code generator actually built. `name` is called once from `main`, so
/// its large locals are in this frame, shared or not. Stack-slot reuse
/// happens in code generation, so the retained IR alone cannot show it.
fn frame_bytes(source: &str, name: &str) -> u64 {
    let target = Target::host();
    checked::with_program(source, target, |checked, _main| {
        let mut ir = erase_with(&checked, target, Specialization::AlwaysSpecialize, 1).unwrap();
        assert!(
            ir.functions.iter().any(|f| f.name.contains(name)),
            "no function named {name}"
        );
        // A release build lowers only what an export reaches, so export
        // `main` under a test symbol: `name` then reaches the entry
        // whose frame is measured.
        let main = ir
            .functions
            .iter()
            .position(|f| f.name == "main" || f.name.ends_with("::main"))
            .expect("main");
        ir.functions[main].linkage = proverb_erase::Linkage::Export("test_entry".into());
        let out = proverb_backend_llvm::emit(
            &ir,
            &proverb_testkit::test_options(),
            &proverb_backend_llvm::NativeOptions {
                optimize: true,
                ..Default::default()
            },
        )
        .unwrap();
        // One directory for each call: the tests run at the same time in
        // one process.
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("frame.o");
        std::fs::write(&path, &out.object).unwrap();
        // In a Mach-O object a temporary label can hide the entry's
        // symbol, so ask for the entry by name there.
        let only_entry: &[&str] = if cfg!(target_os = "macos") {
            &["--disassemble-symbols=_test_entry"]
        } else {
            &[]
        };
        let disassembly = std::process::Command::new("objdump")
            .args(["-d", &path.to_string_lossy()])
            .args(only_entry)
            .output()
            .unwrap_or_else(|e| panic!("objdump is required to measure the frame: {e}"));
        let text = String::from_utf8_lossy(&disassembly.stdout);
        // Mach-O puts `_` before a symbol's name, and ELF does not.
        let at = text
            .find("<test_entry>:")
            .or_else(|| text.find("<_test_entry>:"))
            .expect("test_entry in the object");
        let mut largest = 0u64;
        for line in text[at..].lines() {
            // A new function ends the entry's disassembly.
            if line.contains(" <") && line.ends_with(">:") && !line.contains("test_entry>:") {
                break;
            }
            // The space between the mnemonic and its operands is a tab in
            // LLVM's objdump and several spaces in GNU's on x86_64.
            let line = line.split_whitespace().collect::<Vec<_>>().join(" ");
            // `sub sp, sp, #N` on AArch64, `sub $N, %rsp` on x86_64;
            // objdump prints immediates in hex on AArch64.
            let number = line
                .split_once("sub sp, sp, #")
                .map(|(_, n)| n)
                .or_else(|| line.split_once("sub $").map(|(_, n)| n))
                .and_then(|n| {
                    let mut parts = n.split(',');
                    let text = parts.next()?.trim().split([' ', '\n', '\t']).next()?;
                    let value = match text.strip_prefix("0x") {
                        Some(hex) => u64::from_str_radix(hex, 16).ok()?,
                        None => text.parse::<u64>().ok()?,
                    };
                    // `, lsl #k` scales the immediate by 2^k.
                    if let Some(shift) = parts.next() {
                        let shift = shift.trim();
                        if let Some(k) = shift.strip_prefix("lsl #") {
                            // Apple's objdump adds a comment after the shift.
                            let k = k.split(' ').next()?;
                            return k.parse::<u64>().ok().map(|k| value << k);
                        }
                    }
                    Some(value)
                });
            if let Some(n) = number {
                largest = largest.max(n);
            }
        }
        assert!(largest >= 2048, "the large local is gone from {name}");
        largest
    })
    .unwrap()
}

fn assert_shares_slots(source: &str, name: &str) {
    let bytes = frame_bytes(source, name);
    assert!(
        bytes < 4096,
        "{name} takes a frame of {bytes} bytes; disjoint 2048-byte locals should share one slot"
    );
}

#[test]
fn three_disjoint_locals_share_one_slot() {
    let source = include_str!("source-runs/stack-slots-three.prvb");
    assert_source_returns_42(source);
    assert_shares_slots(source, "three");
}

#[test]
fn a_break_keeps_the_local_alive_until_after_the_loop() {
    let source = include_str!("source-runs/stack-slots-break.prvb");
    assert_source_returns_42(source);
    assert_shares_slots(source, "stack_f");
}

#[test]
fn a_continue_keeps_the_local_alive_until_after_the_loop() {
    let source = include_str!("source-runs/stack-slots-continue.prvb");
    assert_source_returns_42(source);
    assert_shares_slots(source, "stack_f");
}

#[test]
fn an_early_return_reads_the_local_before_the_next_local() {
    // No frame assertion here: the early-return path leaves without an
    // `End`, so that alloca legitimately stays live to the function exit
    // and cannot be proved disjoint from the next local's. The contents
    // check on both paths is what this program is for.
    let source = include_str!("source-runs/stack-slots-return.prvb");
    assert_source_returns_42(source);
}

#[test]
fn a_try_exit_keeps_the_local_alive_until_after_the_question_mark() {
    let source = include_str!("source-runs/stack-slots-try.prvb");
    assert_source_returns_42(source);
    assert_shares_slots(source, "stack_f");
}

#[test]
fn drops_at_exits_read_their_locals_before_the_next_one() {
    let source = include_str!("source-runs/stack-slots-drop.prvb");
    assert_source_returns_42(source);
    assert_shares_slots(source, "stack_f");
}

/// A shared generic body gets `End` markers but no `Start` markers, so
/// a local written again in the next round of a loop must not be told
/// that its lifetime has ended. In the retained release IR, every
/// `lifetime.end` must therefore have a `lifetime.start` for the same
/// pointer in the same function.
#[test]
fn an_end_without_a_start_emits_no_lifetime_end() {
    let source = r#"//~ exit 42
fn work(a: &mut [u8; 2048], n: u32) -> u32 {
    let mut i = 0usize;
    let mut sum = 0u32;
    while i < 2048 {
        a[i] = a[i].wrapping_add(1);
        sum = sum.wrapping_add(a[i] as u32);
        i = i + 1;
    }
    if n == 0 {
        sum
    } else {
        sum.wrapping_add(work(&mut a, n - 1))
    }
}

fn f<T>(x: T, v: u8) -> u32 {
    let mut i = 0usize;
    let mut s = 0u32;
    while i < 2 {
        let mut a = [v; 2048];
        s = s.wrapping_add(work(&mut a, 1));
        i = i + 1;
    }
    let _ = x;
    s
}

fn plain(v: u8) -> u32 {
    let mut a = [v; 2048];
    let ra = work(&mut a, 1);
    let mut b = [v.wrapping_add(1); 2048];
    ra.wrapping_add(work(&mut b, 1))
}

fn main() -> u32 {
    if f(1u32, 7) == 69632 && f(true, 7) == 69632 && plain(7) == 73728 {
        42
    } else {
        0
    }
}
"#;
    let target = Target::host();
    checked::with_program(source, target, |checked, _main| {
        let ir = erase_with(&checked, target, Specialization::AlwaysShare, 1).unwrap();
        // The erased program really has an `End` whose local has no
        // `Start` anywhere in its function, so the check below is not
        // vacuous.
        let orphan = ir.functions.iter().any(|f| {
            let started: std::collections::HashSet<_> = f
                .statements
                .iter()
                .filter_map(|s| match s {
                    proverb_erase::Stmt::Start(l) => Some(*l),
                    _ => None,
                })
                .collect();
            f.statements.iter().any(|s| match s {
                proverb_erase::Stmt::End(l) => !started.contains(l),
                _ => false,
            })
        });
        assert!(orphan, "no End without a Start in the erased program");
        let mut ir = ir;
        let main = ir
            .functions
            .iter()
            .position(|f| f.name == "main" || f.name.ends_with("::main"))
            .expect("main");
        ir.functions[main].linkage = proverb_erase::Linkage::Export("test_entry".into());
        let out = proverb_backend_llvm::emit(
            &ir,
            &proverb_testkit::test_options(),
            &proverb_backend_llvm::NativeOptions {
                optimize: true,
                retain_ir: true,
                ..Default::default()
            },
        )
        .unwrap();
        let text = out.ir.expect("retained LLVM IR");
        let mut starts_seen = false;
        for chunk in text.split("\ndefine ") {
            let mut started = std::collections::HashSet::new();
            for line in chunk.lines() {
                if !line.starts_with("declare") && line.contains("llvm.lifetime.start.p0") {
                    started.insert(
                        line.split_whitespace()
                            .find(|t| t.starts_with('%'))
                            .unwrap()
                            .trim_end_matches(','),
                    );
                    starts_seen = true;
                }
            }
            for line in chunk.lines() {
                if !line.starts_with("declare") && line.contains("llvm.lifetime.end.p0") {
                    let ptr = line
                        .split_whitespace()
                        .find(|t| t.starts_with('%'))
                        .unwrap()
                        .trim_end_matches(',');
                    assert!(
                        started.contains(ptr),
                        "lifetime.end for {ptr} without a lifetime.start in the same function"
                    );
                }
            }
        }
        assert!(starts_seen, "no lifetime.start in the retained IR");
    })
    .unwrap();
}

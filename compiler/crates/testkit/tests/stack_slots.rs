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
        let path =
            std::env::temp_dir().join(format!("proverb-stack-slots-{}.o", std::process::id()));
        std::fs::write(&path, &out.object).unwrap();
        let disassembly = std::process::Command::new("objdump")
            .args(["-d", &path.to_string_lossy()])
            .output()
            .unwrap_or_else(|e| panic!("objdump is required to measure the frame: {e}"));
        std::fs::remove_file(&path).ok();
        let text = String::from_utf8_lossy(&disassembly.stdout);
        let at = text
            .find("<test_entry>:")
            .expect("test_entry in the object");
        let mut largest = 0u64;
        for line in text[at..].lines() {
            // A new function ends the entry's disassembly.
            if line.contains(": <") && !line.contains("<test_entry>:") {
                break;
            }
            // objdump separates the mnemonic from its operands with a tab.
            let line = line.replace('\t', " ");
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

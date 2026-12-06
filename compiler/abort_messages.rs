//! Build the shared position-independent diagnostic table for Linux launchers.
use std::{fmt::Write, fs, path::Path};

pub fn assemble(output: &Path) {
    let text = include_str!("crates/backend_cranelift/src/abort_messages.txt");
    let messages: Vec<_> = text.split_inclusive('\n').collect();
    let symbol = format!("__proverb$dev_abort_v1_{}", blake3::hash(text.as_bytes()));
    let mut assembly = format!(
        ".globl {symbol}\n.hidden {symbol}\n.type {symbol},@function\n.set {symbol},.Lproverb_dev_abort\n.size {symbol},.Lproverb_dev_abort_end-.Lproverb_dev_abort\n.equ PROVERB_ABORT_MESSAGE_COUNT, {}\n.pushsection .rodata.proverb.abort,\"a\",@progbits\n.p2align 3\n.Lproverb_abort_messages:\n",
        messages.len()
    );
    for (id, message) in messages.iter().enumerate() {
        assert!(message.ends_with('\n') && !message.contains('\0'));
        writeln!(
            assembly,
            "    .long .Lproverb_abort_{id} - .Lproverb_abort_messages, {}",
            message.len()
        )
        .unwrap();
    }
    for (id, message) in messages.iter().enumerate() {
        write!(assembly, ".Lproverb_abort_{id}:\n    .byte ").unwrap();
        for byte in message.bytes() {
            write!(assembly, "{byte},").unwrap();
        }
        assembly.push_str("0\n");
    }
    assembly.push_str(".popsection\n");
    fs::write(output.join("proverb-abort.inc"), assembly).unwrap();
}

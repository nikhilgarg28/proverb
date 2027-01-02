//! How [`super`] runs a line of aarch64.

use super::Arch;
use std::fmt::Write;

pub const ARCH: Arch = Arch {
    name: "aarch64",
    registers: &REGISTERS,
    flags: &[
        ("Negative", 31),
        ("Zero", 30),
        ("Carry", 29),
        ("Overflow", 28),
    ],
    other_flags: 0,
    number: |r| REGISTERS[r][1..].parse().expect("a number"),
    // what a contract asks for here is what the emulator has
    has: |_| true,
    part: |name, bits| match bits {
        64 => name.to_string(),
        _ => name.replace('x', "w"),
    },
    constant: |c, _| c.to_string(),
    memory: |m, _| format!("[x18, {}]", 16 * m),
    address: |base, index| format!("[{base}, {index}, lsl 3]"),
    program,
    clang: &["--target=aarch64-linux-gnu", "-static", "-fuse-ld=lld"],
    emulator: match cfg!(target_arch = "aarch64") {
        true => None,
        false => Some("qemu-aarch64"),
    },
};

/// All general registers but `x18`, which the program uses for itself.
const REGISTERS: [&str; 30] = [
    "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14",
    "x15", "x16", "x17", "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "x28",
    "x29", "x30",
];

fn program(lines: &[&str]) -> (String, usize) {
    let mut out = String::from(".text\n.globl pv_run\npv_run:\n");
    let mut put = |line: &str| {
        let _ = writeln!(out, "{line}");
    };
    let pairs = |op: &str, registers: &[&str], base: &str| {
        let pairs = registers.chunks(2).enumerate();
        let line = |(n, pair): (usize, &[&str])| {
            format!("{op} {}, {}, [{base}, {}]", pair[0], pair[1], 16 * n)
        };
        pairs.map(line).collect::<Vec<_>>().join("\n")
    };
    let address = |register: &str, symbol: &str| {
        format!("adrp {register}, {symbol}\nadd {register}, {register}, :lo12:{symbol}")
    };
    let kept = [
        "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "x28", "x29", "x30",
    ];
    let flags = 8 * REGISTERS.len();
    put("sub sp, sp, 96");
    put(&pairs("stp", &kept, "sp"));
    // x0: which line. No instruction from here on changes a flag but `msr`.
    put(&address("x1", "pv_lines"));
    put("ldr x1, [x1, x0, lsl 3]");
    put(&address("x18", "pv_state"));
    put(&format!("str x1, [x18, {}]", flags + 16));
    put(&format!("ldr x1, [x18, {flags}]\nmsr nzcv, x1"));
    put(&pairs("ldp", &REGISTERS, "x18"));
    put(&format!("ldr x18, [x18, {}]\nbr x18", flags + 16));
    put("pv_taken:");
    put(&address("x18", "pv_state"));
    // a register that `stp` below has stored by then
    put(&pairs("stp", &REGISTERS, "x18"));
    put(&format!("mov x0, 1\nstr x0, [x18, {}]\nb 2f", flags + 8));
    put("pv_next:");
    put(&address("x18", "pv_state"));
    put(&pairs("stp", &REGISTERS, "x18"));
    put(&format!("2: mrs x0, nzcv\nstr x0, [x18, {flags}]"));
    put(&pairs("ldp", &kept, "sp"));
    put("add sp, sp, 96\nret");
    let first = out.lines().count() + 1;
    for (n, line) in lines.iter().enumerate() {
        let memory = "adrp x18, pv_memory; add x18, x18, :lo12:pv_memory";
        let _ = writeln!(
            out,
            "pv_line_{n}: {memory}; {line}; b pv_next; 1: b pv_taken"
        );
    }
    out += ".data\n.balign 8\npv_lines:\n";
    for n in 0..lines.len() {
        let _ = writeln!(out, ".quad pv_line_{n}");
    }
    let _ = writeln!(
        out,
        ".bss\n.balign 64\n.globl pv_state\npv_state: .skip {}",
        flags + 24
    );
    out += ".balign 64\n.globl pv_memory\npv_memory: .skip 32\n";
    out += ".section .note.GNU-stack, \"\", %progbits\n";
    (out, first)
}

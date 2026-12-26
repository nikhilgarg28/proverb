//! How [`super`] runs a line of riscv64.

use super::Arch;
use std::fmt::Write;

pub const ARCH: Arch = Arch {
    name: "riscv64",
    registers: &REGISTERS,
    flags: &[],
    other_flags: 0,
    number: |r| match r {
        // `ra`, `t0` to `t2`, `s0` and `s1`, `a0` to `a7`, `s2` to `s11`, `t3` to `t6`
        0 => 1,
        1..4 => r as u64 + 4,
        4..8 => r as u64 + 24,
        8..16 => r as u64 + 2,
        16 | 17 => r as u64 - 8,
        _ => r as u64,
    },
    // what a contract asks for here is what the emulator has
    has: |_| true,
    // a register has one name, whatever an instruction reads of it
    part: |name, _| name.to_string(),
    // the sign of a constant fills the bits above the 12 that an instruction has
    constant: |c, bits| ((c << (64 - bits)) as i64 >> (64 - bits)).to_string(),
    memory: |m, _| format!("{}(gp)", 16 * m),
    // no instruction takes one
    address: |base, _| format!("24({base})"),
    program,
    clang: &[
        "--target=riscv64-linux-gnu",
        "-march=rv64gc_zba_zbb_zbs",
        "-static",
        "-fuse-ld=lld",
        // it would use `gp`
        "-Wl,--no-relax",
    ],
    emulator: match cfg!(target_arch = "riscv64") {
        true => None,
        false => Some("qemu-riscv64"),
    },
};

/// All that asm code names. The program uses `gp` for itself.
const REGISTERS: [&str; 28] = [
    "ra", "t0", "t1", "t2", "t3", "t4", "t5", "t6", "a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7",
    "s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11",
];

fn program(lines: &[&str]) -> (String, usize) {
    let mut out = String::from(".text\n.globl pv_run\npv_run:\n");
    let mut put = |line: &str| {
        let _ = writeln!(out, "{line}");
    };
    let each = |op: &str, registers: &[&str], base: &str| {
        let line = |(n, r): (usize, &&str)| format!("{op} {r}, {}({base})", 8 * n);
        let lines: Vec<_> = registers.iter().enumerate().map(line).collect();
        lines.join("\n")
    };
    let kept = [
        "ra", "gp", "s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11",
    ];
    // after the registers: a word for flags, whether it jumped, and a line
    let (taken, line) = (8 * REGISTERS.len() + 8, 8 * REGISTERS.len() + 16);
    put("addi sp, sp, -112");
    put(&each("sd", &kept, "sp"));
    // a0: which line
    put("lla a1, pv_lines\nsh3add a1, a0, a1\nld a1, 0(a1)");
    put(&format!("lla gp, pv_state\nsd a1, {line}(gp)"));
    put(&each("ld", &REGISTERS, "gp"));
    put(&format!("ld gp, {line}(gp)\njr gp"));
    put("pv_taken:\nlla gp, pv_state");
    put(&each("sd", &REGISTERS, "gp"));
    put(&format!("li a0, 1\nsd a0, {taken}(gp)\nj 2f"));
    put("pv_next:\nlla gp, pv_state");
    put(&each("sd", &REGISTERS, "gp"));
    put("2:");
    put(&each("ld", &kept, "sp"));
    put("addi sp, sp, 112\nret");
    let first = out.lines().count() + 1;
    for (n, line) in lines.iter().enumerate() {
        // `.org` refuses a text that is more than one instruction
        let one = format!(".option push; .option norvc; 3: {line}; .org 3b + 4; .option pop");
        let _ = writeln!(
            out,
            "pv_line_{n}: lla gp, pv_memory; {one}; jump pv_next, gp; 1: jump pv_taken, gp"
        );
    }
    out += ".data\n.balign 8\npv_lines:\n";
    for n in 0..lines.len() {
        let _ = writeln!(out, ".quad pv_line_{n}");
    }
    let _ = writeln!(
        out,
        ".bss\n.balign 64\n.globl pv_state\npv_state: .skip {}",
        line + 8
    );
    out += ".balign 64\n.globl pv_memory\npv_memory: .skip 32\n";
    out += ".section .note.GNU-stack, \"\", %progbits\n";
    (out, first)
}

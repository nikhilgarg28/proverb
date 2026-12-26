//! How [`super`] runs a line of x86-64.

use super::Arch;
use std::fmt::Write;

pub const ARCH: Arch = Arch {
    name: "x86_64",
    registers: &REGISTERS,
    flags: &[
        ("Carry", 0),
        ("Parity", 2),
        ("Zero", 6),
        ("Sign", 7),
        ("Overflow", 11),
    ],
    // bit 1 is always 1, and bit 9 lets the system interrupt
    other_flags: 0x202,
    number,
    has,
    part,
    constant: |c, _| c.to_string(),
    memory,
    address: |base, index| format!("[{base} + {index}*4 + 24]"),
    program,
    clang: &[],
    emulator: None,
};

/// All general registers but the stack pointer.
const REGISTERS: [&str; 15] = [
    "rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "r8", "r9", "r10", "r11", "r12", "r13", "r14",
    "r15",
];

/// The number that a register has in an encoding.
fn number(register: usize) -> u64 {
    [0, 3, 1, 2, 6, 7, 5, 8, 9, 10, 11, 12, 13, 14, 15][register]
}

/// Whether this CPU has a feature that `foundation::arch` names.
fn has(feature: &str) -> bool {
    let info = std::fs::read_to_string("/proc/cpuinfo").unwrap_or_default();
    let flags = info.lines().find(|l| l.starts_with("flags"));
    let name = match feature {
        // as Linux calls it
        "Lzcnt" => "abm".to_string(),
        f => f.to_lowercase(),
    };
    flags.is_some_and(|l| l.split_whitespace().any(|f| f == name))
}

fn part(name: &str, bits: u32) -> String {
    let numbered = name[1..].parse::<u32>().is_ok();
    match (bits, numbered) {
        (64, _) => name.to_string(),
        (32, true) => format!("{name}d"),
        (16, true) => format!("{name}w"),
        (8, true) => format!("{name}b"),
        (32, false) => format!("e{}", &name[1..]),
        (16, false) => name[1..].to_string(),
        // `al`, and `sil`
        _ if name.ends_with('x') => format!("{}l", &name[1..2]),
        _ => format!("{}l", &name[1..]),
    }
}

fn memory(m: usize, bits: u32) -> String {
    let size = match bits {
        8 => "byte",
        16 => "word",
        32 => "dword",
        _ => "qword",
    };
    format!("{size} ptr [rip + pv_memory + {}]", 16 * m)
}

/// The assembly of the program, and the number of the line at which the first
/// of `lines` is. Each has a line of its own.
fn program(lines: &[&str]) -> (String, usize) {
    let mut out = String::from(".intel_syntax noprefix\n.text\n.globl pv_run\npv_run:\n");
    let kept = ["rbx", "rbp", "r12", "r13", "r14", "r15"];
    kept.iter().for_each(|r| {
        let _ = writeln!(out, "push {r}");
    });
    // rdi: which line
    out += "lea rax, [rip + pv_lines]\nmov rax, [rax + 8*rdi]\nmov [rip + pv_target], rax\n";
    let flags = 8 * REGISTERS.len();
    let _ = writeln!(out, "push qword ptr [rip + pv_state + {flags}]\npopfq");
    for (n, r) in REGISTERS.iter().enumerate() {
        let _ = writeln!(out, "mov {r}, [rip + pv_state + {}]", 8 * n);
    }
    // none of these changes a flag
    out += "jmp [rip + pv_target]\n";
    let _ = writeln!(
        out,
        "pv_taken: mov qword ptr [rip + pv_state + {}], 1",
        flags + 8
    );
    out += "pv_next:\n";
    for (n, r) in REGISTERS.iter().enumerate() {
        let _ = writeln!(out, "mov [rip + pv_state + {}], {r}", 8 * n);
    }
    let _ = writeln!(out, "pushfq\npop qword ptr [rip + pv_state + {flags}]");
    kept.iter().rev().for_each(|r| {
        let _ = writeln!(out, "pop {r}");
    });
    out += "cld\nret\n";
    let first = out.lines().count() + 1;
    for (n, line) in lines.iter().enumerate() {
        let _ = writeln!(out, "pv_line_{n}: {line}; jmp pv_next; 1: jmp pv_taken");
    }
    out += ".section .data.rel.ro, \"aw\"\n.balign 8\npv_lines:\n";
    for n in 0..lines.len() {
        let _ = writeln!(out, ".quad pv_line_{n}");
    }
    out += ".bss\n.balign 64\npv_target: .skip 8\n.globl pv_state\npv_state: .skip ";
    let _ = writeln!(out, "{}", flags + 16);
    out += ".balign 64\n.globl pv_memory\npv_memory: .skip 32\n";
    out += ".section .note.GNU-stack, \"\", @progbits\n";
    (out, first)
}

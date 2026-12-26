//! How [`super`] runs a line of x86-64: the registers and flags it loads and
//! stores, and the text of operands.

use super::{Instruction, Place, State};
use std::collections::BTreeMap;
use std::fmt::Write;

/// All general registers but the stack pointer, in the order that the program
/// loads and stores them.
pub const REGISTERS: [&str; 15] = [
    "rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "r8", "r9", "r10", "r11", "r12", "r13", "r14",
    "r15",
];

/// The flags that `foundation::arch` has, with their bits in the flags
/// register.
pub const FLAGS: [(&str, u32); 5] = [
    ("Carry", 0),
    ("Parity", 2),
    ("Zero", 6),
    ("Sign", 7),
    ("Overflow", 11),
];

/// The words of a state: the registers, the flags register, whether a jump was
/// taken, and memory.
pub const WORDS: usize = REGISTERS.len() + 2 + 4;

/// The register or flag that a type of `foundation::arch` is.
pub fn place(ty: &str) -> Option<Place> {
    let register = REGISTERS.iter().position(|r| r.eq_ignore_ascii_case(ty));
    let flag = FLAGS.iter().position(|(f, _)| *f == ty);
    register.map(Place::Register).or(flag.map(Place::Flag))
}

/// The number that a register has in an encoding.
pub fn number(register: usize) -> u64 {
    [0, 3, 1, 2, 6, 7, 5, 8, 9, 10, 11, 12, 13, 14, 15][register]
}

/// Whether this CPU has a feature that `foundation::arch` names.
pub fn has(feature: &str) -> bool {
    let info = std::fs::read_to_string("/proc/cpuinfo").unwrap_or_default();
    let flags = info.lines().find(|l| l.starts_with("flags"));
    let name = feature.to_lowercase();
    flags.is_some_and(|l| l.split_whitespace().any(|f| f == name))
}

fn sized(register: usize, bits: u32) -> String {
    let name = REGISTERS[register];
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

/// The line that the assembler reads for `i` with these operands. A label is
/// the `1` after it.
pub fn line(i: &Instruction, places: &BTreeMap<&str, Place>) -> Result<String, String> {
    let mut parts = i.text.split('{');
    let mut out = parts.next().unwrap_or_default().to_string();
    for part in parts {
        let (hole, rest) = part.split_once('}').ok_or("a hole is closed")?;
        let (name, width) = match hole.split_once(':') {
            Some((name, w)) => (name, Some(w.parse::<u32>().map_err(|e| e.to_string())?)),
            None => (hole, None),
        };
        let operand = i.operands.iter().find(|x| x.name == name);
        let operand = operand.ok_or_else(|| format!("`{}` has no `{name}`", i.name))?;
        let bits = width.unwrap_or(operand.bits);
        match places[name] {
            Place::Register(r) => out.push_str(&sized(r, bits)),
            Place::Memory(m) => {
                let size = match bits {
                    8 => "byte",
                    16 => "word",
                    32 => "dword",
                    _ => "qword",
                };
                let _ = write!(out, "{size} ptr [rip + pv_memory + {}]", 16 * m);
            }
            Place::Constant(c) => {
                let _ = write!(out, "{}", c as i64);
            }
            Place::Address(base, index) => {
                let (base, index) = (REGISTERS[base], REGISTERS[index]);
                let _ = write!(out, "[{base} + {index}*4 + 24]");
            }
            Place::Label => out.push_str("1f"),
            Place::Flag(_) => return Err(format!("`{name}` is a flag")),
        }
        out.push_str(rest);
    }
    Ok(out)
}

/// The assembly of the program, and the number of the line at which the first
/// of `lines` is. Each has a line of its own.
pub fn program(lines: &[&str]) -> (String, usize) {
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
    let _ = writeln!(out, "{}", 8 * (WORDS - 4));
    out += ".balign 64\n.globl pv_memory\npv_memory: .skip 32\n";
    out += ".section .note.GNU-stack, \"\", @progbits\n";
    (out, first)
}

/// Reads the number of a line and a state, runs it, and writes the state.
pub const MAIN: &str = "\
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>
extern uint64_t pv_state[17], pv_memory[4];
void pv_run(uint64_t line);
static uint64_t out[4096][21];
static volatile size_t n;
/* what was done before a fault says which line faulted */
static void fault(int s) {
    fflush(stdout);
    fwrite(out, 8 * 21, n, stdout);
    fflush(stdout);
    _exit(128 + s);
}
int main(void) {
    static char stack[65536];
    stack_t other = { .ss_sp = stack, .ss_size = sizeof stack };
    struct sigaction on = { .sa_handler = fault, .sa_flags = SA_ONSTACK };
    int faults[] = { SIGFPE, SIGILL, SIGSEGV, SIGBUS, SIGTRAP };
    uint64_t in[22];
    sigaltstack(&other, 0);
    for (int i = 0; i < 5; i++) sigaction(faults[i], &on, 0);
    while (fread(in, 8, 22, stdin) == 22) {
        memcpy(pv_state, in + 1, 17 * 8);
        memcpy(pv_memory, in + 18, 4 * 8);
        pv_run(in[0]);
        memcpy(out[n], pv_state, 17 * 8);
        memcpy(out[n] + 17, pv_memory, 4 * 8);
        n = n + 1;
        if (n == 4096) { fwrite(out, 8 * 21, n, stdout); n = 0; }
    }
    fwrite(out, 8 * 21, n, stdout);
    return 0;
}
";

pub fn words(s: &State) -> Vec<u64> {
    let flags = FLAGS.iter().zip(&s.flags);
    // bit 1 is always 1, and bit 9 lets the system interrupt
    let flags = flags.fold(0x202, |all, ((_, bit), on)| all | (*on as u64) << bit);
    let mut words = s.registers.clone();
    words.extend([flags, s.taken as u64]);
    words.extend(s.memory.as_flattened());
    words
}

pub fn state(words: &[u64]) -> State {
    let (registers, rest) = words.split_at(REGISTERS.len());
    let flag = |(_, bit): &(&str, u32)| rest[0] >> bit & 1 == 1;
    State {
        registers: registers.to_vec(),
        flags: FLAGS.iter().map(flag).collect(),
        taken: rest[1] != 0,
        memory: [[rest[2], rest[3]], [rest[4], rest[5]]],
    }
}

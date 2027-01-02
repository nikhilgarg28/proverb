//! The names of asm code that no source declares: architectures and
//! registers (RFC 0121 `asm.arch`, `asm.reg`).
//!
//! `foundation::arch` declares the types of the registers. That a register
//! is a place with its own name in an `asm` block is a rule of the
//! language, so the names are here.

/// An architecture that asm code can be written for.
pub struct Arch {
    pub name: &'static str,
    /// a register's name, and the type in the architecture's module
    named: &'static [(&'static str, &'static str)],
    /// registers with a number: the letters before it, how many there are,
    /// and the letters before the number in the name of the type
    numbered: &'static [(&'static str, u32, &'static str)],
    stack_pointer: &'static [&'static str],
}

/// The place whose fields are the flags.
pub const FLAGS: (&str, &str) = ("flags", "Flags");

pub const ARCHES: &[Arch] = &[
    Arch {
        name: "x86_64",
        named: &[
            FLAGS,
            ("rax", "Rax"),
            ("rbx", "Rbx"),
            ("rcx", "Rcx"),
            ("rdx", "Rdx"),
            ("rsi", "Rsi"),
            ("rdi", "Rdi"),
            ("rbp", "Rbp"),
            ("r8", "R8"),
            ("r9", "R9"),
            ("r10", "R10"),
            ("r11", "R11"),
            ("r12", "R12"),
            ("r13", "R13"),
            ("r14", "R14"),
            ("r15", "R15"),
        ],
        numbered: &[("xmm", 32, "Xmm"), ("k", 8, "K")],
        stack_pointer: &["rsp", "esp"],
    },
    Arch {
        name: "aarch64",
        // `x18` is reserved by platforms, and `x31` is no register
        named: &[
            FLAGS,
            ("x19", "X19"),
            ("x20", "X20"),
            ("x21", "X21"),
            ("x22", "X22"),
            ("x23", "X23"),
            ("x24", "X24"),
            ("x25", "X25"),
            ("x26", "X26"),
            ("x27", "X27"),
            ("x28", "X28"),
            ("x29", "X29"),
            ("x30", "X30"),
        ],
        numbered: &[("x", 18, "X"), ("v", 32, "V")],
        stack_pointer: &["sp", "wsp"],
    },
    Arch {
        name: "riscv64",
        // The names of the calling convention. `gp` and `tp` belong to the
        // system. There are no flags.
        named: &[("ra", "Ra")],
        numbered: &[("t", 7, "T"), ("a", 8, "A"), ("s", 12, "S")],
        stack_pointer: &["sp"],
    },
];

pub fn arch(name: &str) -> Option<&'static Arch> {
    ARCHES.iter().find(|a| a.name == name)
}

/// The names of the architectures, for messages.
pub fn names() -> String {
    let names: Vec<&str> = ARCHES.iter().map(|a| a.name).collect();
    let (last, others) = names.split_last().expect("there is one");
    format!("{} and {last}", others.join(", "))
}

impl Arch {
    /// The name of the type of a register, in the architecture's module.
    pub fn register_type(&self, name: &str) -> Option<String> {
        if let Some((_, ty)) = self.named.iter().find(|(n, _)| *n == name) {
            return Some((*ty).to_owned());
        }
        self.numbered.iter().find_map(|(letters, count, ty)| {
            let digits = name.strip_prefix(letters)?;
            let number: u32 = digits.parse().ok()?;
            // one spelling for each: no `xmm01`, no `xmm+1`
            (number < *count && number.to_string() == digits).then(|| format!("{ty}{number}"))
        })
    }

    pub fn is_register(&self, name: &str) -> bool {
        self.register_type(name).is_some()
    }

    pub fn is_stack_pointer(&self, name: &str) -> bool {
        self.stack_pointer.contains(&name)
    }
}

#[cfg(test)]
mod tests {
    use super::arch;

    #[test]
    fn a_register_has_one_name() {
        let x86 = arch("x86_64").unwrap();
        assert_eq!(x86.register_type("r10").as_deref(), Some("R10"));
        assert_eq!(x86.register_type("xmm31").as_deref(), Some("Xmm31"));
        for none in [
            "eax", "rsp", "xmm32", "xmm01", "xmm+1", "xmm", "k8", "x0", "r7",
        ] {
            assert!(!x86.is_register(none), "{none}");
        }
        let arm = arch("aarch64").unwrap();
        for none in ["x18", "x31", "sp", "w0", "rax"] {
            assert!(!arm.is_register(none), "{none}");
        }
        assert!(arm.is_register("x17") && arm.is_register("x30"));
        let risc = arch("riscv64").unwrap();
        for none in [
            "zero", "sp", "gp", "tp", "fp", "x10", "t7", "a8", "s12", "flags",
        ] {
            assert!(!risc.is_register(none), "{none}");
        }
        assert_eq!(risc.register_type("s11").as_deref(), Some("S11"));
    }
}

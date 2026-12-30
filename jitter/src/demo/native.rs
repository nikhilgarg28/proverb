//! Machine code for the demo language, one instruction after the other.
use super::Op;
use crate::{Codegen, Function, hash};
use anyhow::Result;
use object::{
    BinaryFormat, Endianness, RelocationFlags, SymbolFlags, SymbolKind, SymbolScope, elf,
    write::{Object, Relocation, StandardSection, Symbol, SymbolSection},
};

pub struct Native;

/// Where the code has the address of a function, or the way to it.
struct Field<'a> {
    at: usize,
    name: &'a str,
    r_type: elf::RelocationType,
    addend: i64,
}

impl Codegen for Native {
    fn identity(&self) -> &str {
        static ID: std::sync::OnceLock<String> = std::sync::OnceLock::new();
        ID.get_or_init(|| {
            let source = blake3::Hash::from_bytes(hash(&[
                include_bytes!("native.rs"),
                include_bytes!("../demo.rs"),
            ]));
            format!("demo-native/{}/{source}", std::env::consts::ARCH)
        })
    }

    fn emit(&self, f: &Function) -> Result<Vec<u8>> {
        let ops = super::parse(f)?;
        let (code, fields) = assemble(&ops);

        let mut object = Object::new(BinaryFormat::Elf, crate::arch::ELF, Endianness::Little);
        let text = object.section_id(StandardSection::Text);
        object.append_section_data(text, &code, 16);
        let mut symbol = |name: String, section, size| {
            object.add_symbol(Symbol {
                name: name.into_bytes(),
                value: 0,
                size,
                kind: SymbolKind::Text,
                scope: SymbolScope::Dynamic,
                weak: false,
                section,
                flags: SymbolFlags::None,
            })
        };
        symbol(f.body(), SymbolSection::Section(text), code.len() as u64);
        let mut symbols = std::collections::BTreeMap::new();
        for field in &fields {
            let name = field.name;
            symbols.entry(name).or_insert_with(|| {
                symbol(format!("jitter_call_{name}"), SymbolSection::Undefined, 0)
            });
        }
        for field in fields {
            object.add_relocation(
                text,
                Relocation {
                    offset: field.at as u64,
                    symbol: symbols[field.name],
                    addend: field.addend,
                    flags: RelocationFlags::Elf {
                        r_type: field.r_type,
                    },
                },
            )?;
        }
        Ok(object.write()?)
    }
}

/// The value is in rax between operations.
#[cfg(target_arch = "x86_64")]
fn assemble<'a>(ops: &[Op<'a>]) -> (Vec<u8>, Vec<Field<'a>>) {
    // push rbp; mov rax, rdi
    let mut code = vec![0x55, 0x48, 0x89, 0xf8];
    let mut fields = vec![];
    let mut field = |code: &mut Vec<u8>, name, r_type| {
        let (at, addend) = (code.len(), -4);
        fields.push(Field {
            at,
            name,
            r_type,
            addend,
        });
        code.extend([0; 4]);
    };
    for op in ops {
        match *op {
            Op::Add(n) | Op::Mul(n) => {
                code.extend([0x48, 0xb9]); // mov rcx, n
                code.extend(n.to_le_bytes());
                match op {
                    Op::Add(_) => code.extend([0x48, 0x01, 0xc8]), // add rax, rcx
                    _ => code.extend([0x48, 0x0f, 0xaf, 0xc1]),    // imul rax, rcx
                }
            }
            Op::Call(name) => {
                code.extend([0x48, 0x89, 0xc7, 0xe8]); // mov rdi, rax; call name
                field(&mut code, name, elf::R_X86_64_PLT32);
            }
            Op::IfZero(zero, other) => {
                code.extend([0x48, 0x89, 0xc7]); // mov rdi, rax
                for (load, name) in [([0x48, 0x8b, 0x0d], zero), ([0x48, 0x8b, 0x15], other)] {
                    code.extend(load); // mov rcx or rdx, [rip + address of name]
                    field(&mut code, name, elf::R_X86_64_REX_GOTPCRELX);
                }
                code.extend([0x48, 0x85, 0xc0]); // test rax, rax
                code.extend([0x48, 0x0f, 0x45, 0xca]); // cmovnz rcx, rdx
                code.extend([0xff, 0xd1]); // call rcx
            }
        }
    }
    code.extend([0x5d, 0xc3]); // pop rbp; ret
    (code, fields)
}

/// The value is in x0 between operations.
#[cfg(target_arch = "aarch64")]
fn assemble<'a>(ops: &[Op<'a>]) -> (Vec<u8>, Vec<Field<'a>>) {
    // stp x29, x30, [sp, #-16]!; mov x29, sp
    let mut code = vec![0xa9bf_7bfdu32, 0x9100_03fd];
    let mut fields = vec![];
    let mut field = |code: &mut Vec<u32>, instruction, name, r_type| {
        let (at, addend) = (code.len() * 4, 0);
        fields.push(Field {
            at,
            name,
            r_type,
            addend,
        });
        code.push(instruction);
    };
    for op in ops {
        match *op {
            Op::Add(n) | Op::Mul(n) => {
                // movz x9, n; movk x9, n, lsl #16 and so on
                for (i, start) in [0xd280_0009, 0xf2a0_0009, 0xf2c0_0009, 0xf2e0_0009]
                    .into_iter()
                    .enumerate()
                {
                    let part = (n >> (16 * i)) as u16;
                    code.push(start | u32::from(part) << 5);
                }
                code.push(match op {
                    Op::Add(_) => 0x8b09_0000, // add x0, x0, x9
                    _ => 0x9b09_7c00,          // mul x0, x0, x9
                });
            }
            Op::Call(name) => field(&mut code, 0x9400_0000, name, elf::R_AARCH64_CALL26), // bl name
            Op::IfZero(zero, other) => {
                for (register, name) in [(9, zero), (10, other)] {
                    // adrp x9 or x10, page of the address of name; ldr it from there
                    let load = 0xf940_0000 | register << 5 | register;
                    let page = 0x9000_0000 | register;
                    field(&mut code, page, name, elf::R_AARCH64_ADR_GOT_PAGE);
                    field(&mut code, load, name, elf::R_AARCH64_LD64_GOT_LO12_NC);
                }
                code.push(0xf100_001f); // cmp x0, #0
                code.push(0x9a8a_0129); // csel x9, x9, x10, eq
                code.push(0xd63f_0120); // blr x9
            }
        }
    }
    code.extend([0xa8c1_7bfd, 0xd65f_03c0]); // ldp x29, x30, [sp], #16; ret
    (
        code.into_iter().flat_map(u32::to_le_bytes).collect(),
        fields,
    )
}

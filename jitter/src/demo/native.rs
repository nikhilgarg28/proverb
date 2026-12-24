//! Machine code for the demo language, one instruction after the other. The
//! value is in rax between them.
use super::Op;
use crate::{Codegen, Function, hash};
use anyhow::Result;
use object::{
    BinaryFormat, Endianness, RelocationFlags, SymbolFlags, SymbolKind, SymbolScope, elf,
    write::{Object, Relocation, StandardSection, Symbol, SymbolSection},
};

pub struct Native;

impl Codegen for Native {
    fn identity(&self) -> &str {
        static ID: std::sync::OnceLock<String> = std::sync::OnceLock::new();
        ID.get_or_init(|| {
            let source = blake3::Hash::from_bytes(hash(&[
                include_bytes!("native.rs"),
                include_bytes!("../demo.rs"),
            ]));
            format!("demo-native/{source}")
        })
    }

    fn emit(&self, f: &Function) -> Result<Vec<u8>> {
        let ops = super::parse(f)?;
        // push rbp; mov rax, rdi
        let mut code = vec![0x55, 0x48, 0x89, 0xf8];
        // where the distance to which function goes, and how it is used
        let mut fields = vec![];
        for op in &ops {
            match op {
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
                    fields.push((code.len(), name, elf::R_X86_64_PLT32));
                    code.extend([0; 4]);
                }
                Op::IfZero(zero, other) => {
                    code.extend([0x48, 0x89, 0xc7]); // mov rdi, rax
                    for (load, name) in [([0x48, 0x8b, 0x0d], zero), ([0x48, 0x8b, 0x15], other)] {
                        code.extend(load); // mov rcx or rdx, [rip + address of name]
                        fields.push((code.len(), name, elf::R_X86_64_REX_GOTPCRELX));
                        code.extend([0; 4]);
                    }
                    code.extend([0x48, 0x85, 0xc0]); // test rax, rax
                    code.extend([0x48, 0x0f, 0x45, 0xca]); // cmovnz rcx, rdx
                    code.extend([0xff, 0xd1]); // call rcx
                }
            }
        }
        code.extend([0x5d, 0xc3]); // pop rbp; ret

        let mut object = Object::new(
            BinaryFormat::Elf,
            object::Architecture::X86_64,
            Endianness::Little,
        );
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
        for (_, name, _) in &fields {
            symbols.entry(*name).or_insert_with(|| {
                symbol(format!("jitter_call_{name}"), SymbolSection::Undefined, 0)
            });
        }
        for (at, name, r_type) in fields {
            object.add_relocation(
                text,
                Relocation {
                    offset: at as u64,
                    symbol: symbols[name],
                    addend: -4,
                    flags: RelocationFlags::Elf { r_type },
                },
            )?;
        }
        Ok(object.write()?)
    }
}

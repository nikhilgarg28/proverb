//! Asm blocks as functions of their own, for a backend without an assembler.
//!
//! Such a backend stores what goes in into a frame of 8-byte slots, one per
//! register in the order of [`Asm::registers`], and after them each place in
//! memory that the lines name, as a copy or by its address, calls the block's
//! function with the frame's address, and reads what comes out from the same
//! slots. A backend with an assembler compiles the functions, with the statement it
//! has for a block (`asm.exact`). So the lines run the same everywhere.
use crate::{Result, native_layout::Layout};
use proverb_erase::{Asm, AsmMemory, Function, Place, Program, Stmt, Value};
use std::collections::BTreeMap;

/// Bytes of a register's slot in the frame.
pub const ASM_SLOT_BYTES: u32 = 8;

/// What Intel syntax writes before an operand in memory, to say how many bytes
/// the instruction works on. Many lines give no other hint of it.
pub fn operand_size(bytes: u32) -> &'static str {
    match bytes {
        1 => "byte ptr",
        2 => "word ptr",
        4 => "dword ptr",
        8 => "qword ptr",
        16 => "xmmword ptr",
        32 => "ymmword ptr",
        64 => "zmmword ptr",
        _ => "",
    }
}

/// A block with the frame that its function works on.
pub struct AsmFrame<'a> {
    pub asm: &'a Asm,
    /// The operands in memory, in the order of [`Asm::memory`].
    pub memory: Vec<AsmOperand>,
    pub bytes: u32,
}

/// An operand in memory of a block that is a function.
pub enum AsmOperand {
    /// A place of the program, of which the frame has a copy.
    Copied { slot: AsmSlot, written: bool },
    /// A place that the lines need itself, of `size` bytes. The frame has its
    /// address at `at`. The function needs a register for it that the block
    /// leaves alone.
    Home { at: u32, size: u32, written: bool },
    /// The memory at an address, as the lines have it ([`address_operand`]).
    Address(String),
}

/// The operand `text`, an address as the assembler writes it, for a value of
/// `bytes` bytes.
pub fn address_operand(arch: &str, text: &str, bytes: u32) -> String {
    match arch {
        "x86_64" => format!("{} {text}", operand_size(bytes)),
        _ => text.to_owned(),
    }
}

/// The copy of a place in memory: where it is in the frame, its size, and
/// how the function has to align the memory that the instructions use. The
/// frame itself is aligned to 8 bytes.
pub struct AsmSlot {
    pub at: u32,
    pub size: u32,
    pub align: u32,
}

impl<'a> AsmFrame<'a> {
    /// The frame of a block in the function `f`.
    pub fn new(p: &Program, layouts: &[Layout], f: &Function, asm: &'a Asm) -> Self {
        let mut bytes = asm.registers.len() as u32 * ASM_SLOT_BYTES;
        let operands = asm.memory.iter().map(|m| match m {
            AsmMemory::Place {
                place,
                written,
                home,
            } if *home || reached_by_address(f, asm, place) => {
                let at = bytes;
                bytes += ASM_SLOT_BYTES;
                AsmOperand::Home {
                    at,
                    size: layouts[p.place_ty(f, place).0].size,
                    written: *written,
                }
            }
            AsmMemory::Place { place, written, .. } => {
                let layout = &layouts[p.place_ty(f, place).0];
                let at = bytes;
                bytes += layout.size.next_multiple_of(ASM_SLOT_BYTES);
                let slot = AsmSlot {
                    at,
                    size: layout.size,
                    align: layout.align,
                };
                AsmOperand::Copied {
                    slot,
                    written: *written,
                }
            }
            AsmMemory::Address { text, ty } => {
                AsmOperand::Address(address_operand(&asm.arch, text, layouts[ty.0].size))
            }
        });
        let memory = operands.collect();
        AsmFrame { asm, memory, bytes }
    }

    /// The name of the block's function. Blocks that differ only in the
    /// places they load and store have one function.
    pub fn symbol(&self) -> String {
        let asm = self.asm;
        let registers = asm.registers.iter();
        let registers: Vec<_> = registers
            .map(|r| (&r.name, r.input.is_some(), r.output.is_some(), r.changed))
            .collect();
        let memory = self.memory.iter().map(|m| match m {
            AsmOperand::Copied { slot, written } => Ok((slot.size, Some(slot.align), *written)),
            AsmOperand::Home { size, written, .. } => Ok((*size, None, *written)),
            AsmOperand::Address(text) => Err(text),
        });
        let memory: Vec<_> = memory.collect();
        let shape = (&asm.arch, &asm.lines, registers, memory);
        let shape = postcard::to_allocvec(&shape).expect("plain data");
        format!("pv_asm_{}", &blake3::hash(&shape).to_hex()[..32])
    }
}

/// Whether the block can also reach the variable of `place` by an address,
/// which the program has taken (`core.asm.mem.together`). A copy would then
/// be another place than the one at that address.
fn reached_by_address(f: &Function, asm: &Asm, place: &Place) -> bool {
    let by_address = |m: &AsmMemory| matches!(m, AsmMemory::Address { .. });
    let taken = |s: &Stmt| matches!(s, Stmt::Assign(_, Value::Address(p)) if p.root == place.root);
    asm.memory.iter().any(by_address) && f.statements.iter().any(taken)
}

/// The blocks in these functions, by the name of their function.
pub fn asm_blocks(
    p: &Program,
    functions: impl IntoIterator<Item = usize>,
) -> Result<BTreeMap<String, AsmFrame<'_>>> {
    let functions = functions.into_iter().map(|id| &p.functions[id]);
    let blocks: Vec<_> = functions
        .flat_map(|f| f.statements.iter().map(move |s| (f, s)))
        .filter_map(|(f, s)| match s {
            Stmt::Asm(asm) => Some((f, asm)),
            _ => None,
        })
        .collect();
    if blocks.is_empty() {
        return Ok(BTreeMap::new());
    }
    let layouts = crate::native_layout::layouts(p)?;
    let frames = blocks
        .into_iter()
        .map(|(f, asm)| AsmFrame::new(p, &layouts, f, asm));
    Ok(frames.map(|frame| (frame.symbol(), frame)).collect())
}

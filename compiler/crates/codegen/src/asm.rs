//! Asm blocks as functions of their own, for a backend without an assembler.
//!
//! Such a backend stores what goes in into a frame of 8-byte slots, one per
//! register in the order of [`Asm::registers`], calls the block's function
//! with the frame's address, and reads what comes out from the same slots. A
//! backend with an assembler compiles the functions, with the statement it
//! has for a block (`asm.exact`). So the lines run the same everywhere.
use proverb_erase::{Asm, Program, Stmt};
use std::collections::BTreeMap;

/// Bytes of a register's slot in the frame.
pub const ASM_SLOT_BYTES: u32 = 8;

/// The name of a block's function. Blocks that differ only in the places they
/// load and store have one function.
pub fn asm_symbol(asm: &Asm) -> String {
    let registers: Vec<_> = asm
        .registers
        .iter()
        .map(|r| (&r.name, r.input.is_some(), r.output.is_some(), r.changed))
        .collect();
    let shape = postcard::to_allocvec(&(&asm.arch, &asm.lines, registers)).expect("plain data");
    format!("pv_asm_{}", &blake3::hash(&shape).to_hex()[..32])
}

/// The blocks in these functions, by the name of their function.
pub fn asm_blocks(
    p: &Program,
    functions: impl IntoIterator<Item = usize>,
) -> BTreeMap<String, &Asm> {
    let statements = functions
        .into_iter()
        .flat_map(|id| &p.functions[id].statements);
    statements
        .filter_map(|s| match s {
            Stmt::Asm(asm) => Some((asm_symbol(asm), asm)),
            _ => None,
        })
        .collect()
}

//! What compiled code looks like on x86-64. Every core sees new code there as
//! soon as it sees the address of it, so there is nothing to do for that.
use crate::link::{Field, distance};
use crate::space::slot;
use anyhow::Result;
use object::elf;

pub const ABI: &str = "x86_64-unknown-linux-gnu/sysv/u64-u64/v1";
pub(crate) const ELF: object::Architecture = object::Architecture::X86_64;

/// Linux gives out no address near this one unless asked to.
pub(crate) const BASE: u64 = 0x1000_0000_0000;
/// No page of the system is larger.
pub(crate) const PAGE: u64 = 4096;
/// The compiler can have its view of the code at any page.
pub(crate) const ALIAS: usize = PAGE as usize;
/// All runs of an image read the same slots.
pub(crate) const OWN_SLOTS: bool = false;

/// Four bytes that have a part of an address in them.
#[derive(Clone, Copy)]
pub(crate) enum Part {
    /// The distance from there.
    Distance,
}

impl Part {
    /// Whether it may need a stub, for an address that is too far.
    pub fn branches(self) -> bool {
        false
    }

    pub fn reaches(self, _at: u64, _to: u64) -> bool {
        true
    }

    pub fn write(self, field: &mut [u8; 4], at: u64, to: u64) -> Result<()> {
        *field = distance(at, to)?;
        Ok(())
    }
}

pub(crate) const STUB: usize = 0;

pub(crate) fn stub(_at: u64, _to: u64) -> Result<[u8; STUB]> {
    Ok([])
}

/// What a relocation asks for, and whether it is about the place of the
/// address in a table.
pub(crate) fn relocation(kind: elf::RelocationType, _addend: i64) -> Option<(Field, bool)> {
    Some(match kind {
        elf::R_X86_64_64 => (Field::Absolute, false),
        elf::R_X86_64_PC32 | elf::R_X86_64_PLT32 => (Field::Part(Part::Distance), false),
        elf::R_X86_64_GOTPCREL | elf::R_X86_64_GOTPCRELX | elf::R_X86_64_REX_GOTPCRELX => {
            (Field::Part(Part::Distance), true)
        }
        _ => return None,
    })
}

/// `mov r11d, function; jmp [slot]`. The entry for a function that is not
/// there yet finds in r11 which one it is.
pub(crate) fn gate(at: u64, function: u32) -> [u8; 16] {
    let mut code = [0xcc; 16];
    code[..2].copy_from_slice(&[0x41, 0xbb]);
    code[2..6].copy_from_slice(&function.to_le_bytes());
    code[6..8].copy_from_slice(&[0xff, 0x25]);
    let distance = slot(function).wrapping_sub(at + 12) as i32;
    code[8..12].copy_from_slice(&distance.to_le_bytes());
    code
}

/// `jmp [rip]`, before the address.
pub(crate) fn far_gate(to: u64) -> [u8; 16] {
    let mut code = [0; 16];
    code[..2].copy_from_slice(&[0xff, 0x25]);
    code[6..14].copy_from_slice(&to.to_le_bytes());
    code
}

/// Code was written there.
pub(crate) unsafe fn written(_start: *const u8, _size: usize) {}

/// This thread is about to run code that was written since it started.
pub(crate) fn synchronize() {}

/// What the gate of a function without an address jumps to, with its number
/// in r11. It asks for the address, and calls it with the same arguments.
#[unsafe(naked)]
pub(crate) unsafe extern "C" fn missing() {
    std::arch::naked_asm!(
        "push rbp",
        "mov rbp, rsp",
        "push rdi",
        "push rsi",
        "push rdx",
        "push rcx",
        "push r8",
        "push r9",
        "push rax",
        "push r10",
        "sub rsp, 128",
        "movups [rsp], xmm0",
        "movups [rsp + 16], xmm1",
        "movups [rsp + 32], xmm2",
        "movups [rsp + 48], xmm3",
        "movups [rsp + 64], xmm4",
        "movups [rsp + 80], xmm5",
        "movups [rsp + 96], xmm6",
        "movups [rsp + 112], xmm7",
        "mov edi, r11d",
        "call {find}",
        "mov r11, rax",
        "movups xmm0, [rsp]",
        "movups xmm1, [rsp + 16]",
        "movups xmm2, [rsp + 32]",
        "movups xmm3, [rsp + 48]",
        "movups xmm4, [rsp + 64]",
        "movups xmm5, [rsp + 80]",
        "movups xmm6, [rsp + 96]",
        "movups xmm7, [rsp + 112]",
        "add rsp, 128",
        "pop r10",
        "pop rax",
        "pop r9",
        "pop r8",
        "pop rcx",
        "pop rdx",
        "pop rsi",
        "pop rdi",
        "pop rbp",
        "jmp r11",
        find = sym crate::isolate::find,
    )
}

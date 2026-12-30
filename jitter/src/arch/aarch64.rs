//! What compiled code looks like on 64-bit ARM. A core there can still have
//! what was in memory before some code was written. So the writer tells all
//! cores ([`written`]), and a thread that runs from then on has to wait for
//! what it fetched already ([`synchronize`]).
use crate::link::{Field, distance};
use crate::space::slot;
use anyhow::{Result, ensure};
use object::elf;
use std::arch::{asm, naked_asm};

#[cfg(target_os = "linux")]
pub const ABI: &str = "aarch64-unknown-linux-gnu/aapcs64/u64-u64/v1";
/// Objects are ELF there too, with the calls of the system.
#[cfg(target_os = "macos")]
pub const ABI: &str = "aarch64-apple-macosx/darwinpcs/u64-u64/v1";
pub(crate) const ELF: object::Architecture = object::Architecture::Aarch64;

/// Some kernels have 39 bits for the addresses of a process. Linux puts what
/// has no fixed address near the top of them, or near two thirds.
#[cfg(target_os = "linux")]
pub(crate) const BASE: u64 = 0x10_0000_0000;
/// macOS keeps the 384 GiB after the first 64 for itself, and gives out what
/// comes next.
#[cfg(target_os = "macos")]
pub(crate) const BASE: u64 = 0x1000_0000_0000;
/// Kernels have pages of 4, 16 or 64 KiB.
pub(crate) const PAGE: u64 = 1 << 16;
/// A core may look for an instruction by some bits of its virtual address,
/// above those of a page. The view that code is written through has the same
/// ones, or [`written`] would not reach what a core has of it.
pub(crate) const ALIAS: usize = 1 << 21;
/// A run that read the slots of its image could jump to code that another
/// run asked for, without waiting.
pub(crate) const OWN_SLOTS: bool = true;

/// Four bytes that have a part of an address in them.
#[derive(Clone, Copy)]
pub(crate) enum Part {
    /// The distance from there.
    Distance,
    /// `adrp`, with the distance in pages of 4 KiB.
    Page,
    /// The place in such a page, in an `add`, or in a load or store of
    /// `1 << n` bytes, which counts by that many.
    InPage(u32),
    /// `b` or `bl`, with the distance.
    Branch,
}

impl Part {
    /// Whether it may need a stub, for an address that is too far.
    pub fn branches(self) -> bool {
        matches!(self, Self::Branch)
    }

    pub fn reaches(self, at: u64, to: u64) -> bool {
        const FAR: i64 = 1 << 27;
        !self.branches() || (-FAR..FAR).contains(&(to.wrapping_sub(at) as i64))
    }

    pub fn write(self, field: &mut [u8; 4], at: u64, to: u64) -> Result<()> {
        let old = u32::from_le_bytes(*field);
        let new = match self {
            Self::Distance => u32::from_le_bytes(distance(at, to)?),
            Self::Page => {
                let pages = (to >> 12) as i64 - (at >> 12) as i64;
                ensure!((-1 << 20..1 << 20).contains(&pages), "an address too far");
                let pages = pages as u32;
                old & !(3 << 29 | 0x7ffff << 5) | (pages & 3) << 29 | (pages >> 2 & 0x7ffff) << 5
            }
            Self::InPage(n) => {
                let place = to as u32 & 0xfff;
                ensure!(
                    place.is_multiple_of(1 << n),
                    "an address that is not aligned"
                );
                old & !(0xfff << 10) | place >> n << 10
            }
            Self::Branch => {
                let distance = to.wrapping_sub(at);
                ensure!(
                    self.reaches(at, to) && distance.is_multiple_of(4),
                    "a call too far"
                );
                old & !0x3ff_ffff | (distance >> 2) as u32 & 0x3ff_ffff
            }
        };
        *field = new.to_le_bytes();
        Ok(())
    }
}

/// What a relocation asks for, and whether it is about the place of the
/// address in a table.
pub(crate) fn relocation(kind: elf::RelocationType, addend: i64) -> Option<(Field, bool)> {
    use Part::*;
    let (part, in_table) = match kind {
        elf::R_AARCH64_ABS64 => return Some((Field::Absolute, false)),
        elf::R_AARCH64_PREL32 => (Distance, false),
        elf::R_AARCH64_ADR_PREL_PG_HI21 => (Page, false),
        elf::R_AARCH64_ADD_ABS_LO12_NC | elf::R_AARCH64_LDST8_ABS_LO12_NC => (InPage(0), false),
        elf::R_AARCH64_LDST16_ABS_LO12_NC => (InPage(1), false),
        elf::R_AARCH64_LDST32_ABS_LO12_NC => (InPage(2), false),
        elf::R_AARCH64_LDST64_ABS_LO12_NC => (InPage(3), false),
        elf::R_AARCH64_LDST128_ABS_LO12_NC => (InPage(4), false),
        elf::R_AARCH64_ADR_GOT_PAGE => (Page, true),
        elf::R_AARCH64_LD64_GOT_LO12_NC => (InPage(3), true),
        elf::R_AARCH64_CALL26 | elf::R_AARCH64_JUMP26 => (Branch, false),
        _ => return None,
    };
    // Nothing in the table is at a distance from an address.
    (!in_table || addend == 0).then_some((Field::Part(part), in_table))
}

const BR_X16: u32 = 0xd61f_0200;

/// Instructions one after the other. The first two of them are an `adrp` and an
/// `add`, for this address.
fn with_address<const N: usize, const BYTES: usize>(
    code: [u32; N],
    at: u64,
    to: u64,
) -> Result<[u8; BYTES]> {
    let mut code = code.map(u32::to_le_bytes);
    Part::Page.write(&mut code[0], at, to)?;
    Part::InPage(0).write(&mut code[1], at + 4, to)?;
    Ok(code.as_flattened().try_into()?)
}

pub(crate) const STUB: usize = 12;

/// Where a call goes that does not reach that far itself. A call may change
/// x16 and x17 on its way, by the convention of the platform.
pub(crate) fn stub(at: u64, to: u64) -> Result<[u8; STUB]> {
    // adrp x16, to; add x16, x16, to; br x16
    with_address([0x9000_0010, 0x9100_0210, BR_X16], at, to)
}

/// The entry for a function that is not there yet finds in x17 where its slot
/// is.
pub(crate) fn gate(at: u64, function: u32) -> [u8; 16] {
    // adrp x17, slot; add x17, x17, slot; ldr x16, [x17]; br x16
    let code = [0x9000_0011, 0x9100_0231, 0xf940_0230, BR_X16];
    with_address(code, at, slot(function)).expect("slots are near gates")
}

/// `ldr x16, #8; br x16`, before the address.
pub(crate) fn far_gate(to: u64) -> [u8; 16] {
    let mut code = [0; 16];
    code[..4].copy_from_slice(&0x5800_0050u32.to_le_bytes());
    code[4..8].copy_from_slice(&BR_X16.to_le_bytes());
    code[8..].copy_from_slice(&to.to_le_bytes());
    code
}

/// Every core fetches this code from memory from now on.
///
/// # Safety
/// The bytes are mapped, and can be read.
#[cfg(target_os = "macos")]
pub(crate) unsafe fn written(start: *const u8, size: usize) {
    unsafe extern "C" {
        fn sys_icache_invalidate(start: *const u8, size: usize);
    }
    // SAFETY: Changes no memory, only what caches have of it.
    unsafe { sys_icache_invalidate(start, size) };
    synchronize();
}

/// The same.
///
/// # Safety
/// The bytes are mapped, and can be read.
#[cfg(target_os = "linux")]
pub(crate) unsafe fn written(start: *const u8, size: usize) {
    let sizes: u64;
    // SAFETY: Reads the sizes of cache lines, which every process may.
    unsafe { asm!("mrs {}, ctr_el0", out(reg) sizes, options(nomem, nostack)) };
    let lines = |size_of_line: usize| {
        let first = start.addr() & !(size_of_line - 1);
        (first..start.addr() + size).step_by(size_of_line)
    };
    // SAFETY: These change no memory, only what caches have of it.
    unsafe {
        for line in lines(4 << (sizes >> 16 & 15)) {
            asm!("dc cvau, {}", in(reg) line, options(nostack));
        }
        asm!("dsb ish", options(nostack));
        for line in lines(4 << (sizes & 15)) {
            asm!("ic ivau, {}", in(reg) line, options(nostack));
        }
        asm!("dsb ish", "isb", options(nostack));
    }
}

/// This thread is about to run code whose address it just read. All that was
/// written before the address counts from here on.
pub(crate) fn synchronize() {
    // SAFETY: Only waits.
    unsafe { asm!("dsb ish", "isb", options(nostack)) };
}

/// What the gate of a function without an address jumps to, with the slot in
/// x17. It asks for the address, and calls it with the same arguments.
#[unsafe(naked)]
pub(crate) unsafe extern "C" fn missing() {
    naked_asm!(
        "stp x29, x30, [sp, #-224]!",
        "mov x29, sp",
        "stp x0, x1, [sp, #16]",
        "stp x2, x3, [sp, #32]",
        "stp x4, x5, [sp, #48]",
        "stp x6, x7, [sp, #64]",
        // where a large result goes
        "str x8, [sp, #80]",
        "stp q0, q1, [sp, #96]",
        "stp q2, q3, [sp, #128]",
        "stp q4, q5, [sp, #160]",
        "stp q6, q7, [sp, #192]",
        "mov x0, x17",
        "bl {find}",
        "mov x16, x0",
        "ldp x0, x1, [sp, #16]",
        "ldp x2, x3, [sp, #32]",
        "ldp x4, x5, [sp, #48]",
        "ldp x6, x7, [sp, #64]",
        "ldr x8, [sp, #80]",
        "ldp q0, q1, [sp, #96]",
        "ldp q2, q3, [sp, #128]",
        "ldp q4, q5, [sp, #160]",
        "ldp q6, q7, [sp, #192]",
        "ldp x29, x30, [sp], #224",
        "br x16",
        find = sym crate::isolate::find_slot,
    )
}

/// What a slot leads to whose function got its address while the run had
/// several threads. This one may not have waited for the code yet. The address
/// is as far below the slot as `below` says.
#[unsafe(naked)]
pub(crate) unsafe extern "C" fn settle() {
    naked_asm!(
        "isb",
        "mov x16, #-{below}",
        "ldr x16, [x17, x16]",
        "br x16",
        below = const crate::space::SLOTS_SIZE,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn written(part: Part, code: u32, at: u64, to: u64) -> Result<u32> {
        let mut code = code.to_le_bytes();
        part.write(&mut code, at, to)?;
        Ok(u32::from_le_bytes(code))
    }

    /// The expected words are what the system's assembler and linker make.
    #[test]
    fn instructions_take_the_part_of_the_address_that_they_have() -> Result<()> {
        use Part::*;
        let at = 0x10_0123_4564;
        // adrp x9, 1 page on, 1 page back and the farthest page
        assert_eq!(written(Page, 0x9000_0009, at, 0x10_0123_5000)?, 0xb000_0009);
        assert_eq!(written(Page, 0x9000_0009, at, 0x10_0123_3fff)?, 0xf0ff_ffe9);
        assert_eq!(written(Page, 0x9000_0009, at, 0x11_0123_3000)?, 0xf07f_ffe9);
        assert!(written(Page, 0x9000_0009, at, 0x11_0123_4000).is_err());
        // add x9, x9, #0xff8; ldr x9, [x9, #0xff8]; ldr q0, [x9, #0xff0]
        assert_eq!(written(InPage(0), 0x9100_0129, at, 0x1ff8)?, 0x913f_e129);
        assert_eq!(written(InPage(3), 0xf940_0129, at, 0x1ff8)?, 0xf947_fd29);
        assert_eq!(written(InPage(4), 0x3dc0_0120, at, 0x1ff0)?, 0x3dc3_fd20);
        assert!(written(InPage(3), 0xf940_0129, at, 0x1ffc).is_err());
        // bl, 4 bytes back, and as far as it goes
        assert_eq!(written(Branch, 0x9400_0000, at, at - 4)?, 0x97ff_ffff);
        let far = at + (1 << 27);
        assert_eq!(written(Branch, 0x9400_0000, at, far - 4)?, 0x95ff_ffff);
        assert_eq!(
            written(Branch, 0x9400_0000, at, at - (1 << 27))?,
            0x9600_0000
        );
        assert!(written(Branch, 0x9400_0000, at, far).is_err());
        assert!(written(Branch, 0x9400_0000, at, at - (1 << 27) - 4).is_err());
        // What was in the place of the address is gone.
        assert_eq!(written(Branch, 0x97ff_ffff, at, at + 8)?, 0x9400_0002);
        Ok(())
    }
}

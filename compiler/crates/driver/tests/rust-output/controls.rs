// Test instrumentation inserted into the printed body behind the real
// entry. Read registers here so that a C helper cannot hide a wrong mode.
extern crate std;

unsafe extern "C" {
    fn nested(seen: u64, depth: u64) -> u64;
}

fn inspect(depth: u64) -> u64 {
    let seen: u64;
    #[cfg(target_arch = "x86_64")]
    {
        let mut sse: u32 = 0;
        let mut x87: u16 = 0;
        // SAFETY: the stores fit the named locals and change no controls.
        unsafe {
            core::arch::asm!(
                "stmxcsr [{s}]",
                "fnstcw [{x}]",
                s = in(reg) &mut sse,
                x = in(reg) &mut x87,
            );
        }
        seen = u64::from(sse & !63) | (u64::from(x87) << 32);
    }
    #[cfg(target_arch = "aarch64")]
    // SAFETY: FPCR is a readable thread-local control register.
    unsafe {
        core::arch::asm!("mrs {}, fpcr", out(reg) seen);
    }
    // SAFETY: the linked test host defines this signature and restores
    // the normal controls after its nested callback.
    unsafe { nested(seen, depth) }
}

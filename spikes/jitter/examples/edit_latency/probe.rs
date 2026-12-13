// Linux x86_64. Sample CLOCK_MONOTONIC directly in the function, then send
// a fixed-size record to stderr. There are no new runtime symbol imports.
#[inline(always)]
fn stamp(tag: u64) {
    let mut record = [0x314b434c54494445u64, tag, 0, 0];
    unsafe {
        core::arch::asm!(
            "syscall", inlateout("rax") 228usize => _,
            in("rdi") 1usize, in("rsi") record.as_mut_ptr().add(2),
            lateout("rcx") _, lateout("r11") _, options(nostack));
        core::arch::asm!(
            "syscall", inlateout("rax") 1usize => _,
            in("rdi") 2usize, in("rsi") record.as_ptr(), in("rdx") 32usize,
            lateout("rcx") _, lateout("r11") _, options(nostack));
    }
}

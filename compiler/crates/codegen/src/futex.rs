//! Linux's system call for waiting at an address, as the native backends call
//! it on x86-64: its number, and its operations for threads of one process.
pub const SYS_FUTEX: u32 = 202;
pub const WAIT: u32 = 128;
pub const WAKE: u32 = 129;

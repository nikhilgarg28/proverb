//! Memory that processes share on Linux, by descriptors from `memfd_create`.
use crate::arch;
use anyhow::{Context, Result, ensure};
use rustix::{
    fs::{MemfdFlags, ftruncate, memfd_create},
    mm::{MapFlags, ProtFlags, mmap, mmap_anonymous, munmap},
};
use std::{
    ffi::c_void,
    fs::File,
    io::{self, Write},
    os::fd::{AsFd, BorrowedFd, OwnedFd},
    process::{Child, Command},
    ptr::{NonNull, null_mut},
};

/// Whether [`Code::lend`] copies what a program needs.
pub(crate) const COPIES: bool = false;

/// Memory that this process writes code to, and others run it from.
pub(crate) struct Code(OwnedFd);

/// How many descriptors tell another process of it.
pub(crate) const CODE_FDS: usize = 1;

impl Code {
    /// Also returns where this process has it. Only the parts that are written
    /// to take memory.
    pub fn new(size: u64) -> Result<(Self, NonNull<u8>)> {
        let fd = memfd("jitter-text", size)?;
        // SAFETY: A new mapping, which overlaps nothing.
        let start = unsafe { map_alias(&fd, size.try_into()?)? };
        Ok((Self(fd), start))
    }

    /// Start a process that is to run what is in it.
    pub fn start(&self, command: &mut Command) -> io::Result<Child> {
        command.spawn()
    }

    /// What that process then has to receive.
    pub fn fds(&self) -> [BorrowedFd<'_>; CODE_FDS] {
        [self.0.as_fd()]
    }

    pub fn received(fds: [OwnedFd; CODE_FDS]) -> Result<Self> {
        let [fd] = fds;
        Ok(Self(fd))
    }

    /// Map it to run from there. Changes by the compiler show up.
    ///
    /// # Safety
    /// The caller must not have used these addresses for something else.
    pub unsafe fn map(&self, at: u64, size: u64) -> Result<()> {
        // SAFETY: As the caller says.
        unsafe { map_fixed(&self.0, at, size, ProtFlags::READ | ProtFlags::EXEC) }
    }

    /// For a process that this one did not start. It gets all of the code.
    pub fn lend(&self, _: &[(u64, &[u8])]) -> Result<OwnedFd> {
        Ok(self.0.try_clone()?)
    }
}

/// Map code from [`Code::lend`] in that process.
///
/// # Safety
/// The caller must not have used these addresses for something else.
pub(crate) unsafe fn map_lent(code: &OwnedFd, at: u64, size: u64) -> Result<()> {
    // SAFETY: As the caller says.
    unsafe { map_fixed(code, at, size, ProtFlags::READ | ProtFlags::EXEC) }
}

/// A list of what a process has mapped shows the name.
fn memfd(name: &str, size: u64) -> Result<OwnedFd> {
    let fd = memfd_create(name, MemfdFlags::CLOEXEC)?;
    ftruncate(&fd, size)?;
    Ok(fd)
}

/// Memory that this process writes to and others read.
pub(crate) fn data(size: usize) -> Result<(OwnedFd, NonNull<u8>)> {
    let fd = memfd("jitter-slots", size as u64)?;
    let access = ProtFlags::READ | ProtFlags::WRITE;
    // SAFETY: A new mapping at an address of the kernel's choice.
    let start = unsafe { mmap(null_mut(), size, access, MapFlags::SHARED, &fd, 0)? };
    Ok((fd, NonNull::new(start.cast()).context("a mapping at null")?))
}

/// The same with these bytes, which nothing changes any more.
pub(crate) fn data_of(bytes: &[u8]) -> Result<OwnedFd> {
    let mut file = File::from(memfd_create("jitter-slots", MemfdFlags::CLOEXEC)?);
    file.write_all(bytes)?;
    Ok(file.into())
}

/// Map such memory to read it, for as long as this process runs.
#[cfg_attr(not(target_arch = "aarch64"), expect(dead_code))]
pub(crate) fn view(data: impl AsFd, size: usize) -> Result<NonNull<u8>> {
    // SAFETY: A new mapping at an address of the kernel's choice.
    let at = unsafe { mmap(null_mut(), size, ProtFlags::READ, MapFlags::SHARED, data, 0)? };
    NonNull::new(at.cast()).context("a mapping at null")
}

/// Map such memory to read it there. It can be smaller, if nothing reads what
/// is missing.
///
/// # Safety
/// The caller must not have used these addresses for something else.
pub(crate) unsafe fn map_data(data: impl AsFd, at: u64, size: u64) -> Result<()> {
    // SAFETY: As the caller says.
    unsafe { map_fixed(data, at, size, ProtFlags::READ) }
}

/// Map memory that starts out zero. Each process that this one forks then has
/// it for itself.
///
/// # Safety
/// The caller must not have used these addresses for something else.
pub(crate) unsafe fn map_own(at: u64, size: u64) -> Result<NonNull<u8>> {
    let access = ProtFlags::READ | ProtFlags::WRITE;
    let flags = MapFlags::PRIVATE | MapFlags::NORESERVE | MapFlags::FIXED_NOREPLACE;
    let to = at as *mut _;
    // SAFETY: The kernel refuses addresses that are taken.
    let got = unsafe { mmap_anonymous(to, size.try_into()?, access, flags)? };
    ensure!(got == to, "the address {at:#x} is taken");
    NonNull::new(got.cast()).context("a mapping at null")
}

/// # Safety
/// The caller must not have used these addresses for something else.
unsafe fn map_fixed(fd: impl AsFd, at: u64, size: u64, access: ProtFlags) -> Result<()> {
    let flags = MapFlags::SHARED | MapFlags::FIXED_NOREPLACE;
    let to = at as *mut _;
    // SAFETY: The kernel refuses addresses that are taken.
    let got = unsafe { mmap(to, size.try_into()?, access, flags, fd, 0)? };
    ensure!(got == to, "the address {at:#x} is taken");
    Ok(())
}

/// Map memory to write to it, at some address that is a multiple of
/// [`arch::ALIAS`].
unsafe fn map_alias(fd: &OwnedFd, size: usize) -> Result<NonNull<u8>> {
    let access = ProtFlags::READ | ProtFlags::WRITE;
    let whole = size.next_multiple_of(arch::PAGE as usize) + arch::ALIAS;
    let free = MapFlags::PRIVATE | MapFlags::NORESERVE;
    // SAFETY: Replaces a part of a new mapping, and gives up what is before and
    // after that.
    let start: *mut c_void = unsafe {
        let room = mmap_anonymous(null_mut(), whole, ProtFlags::empty(), free)?;
        let before = room.addr().next_multiple_of(arch::ALIAS) - room.addr();
        let start = room.byte_add(before);
        let flags = MapFlags::SHARED | MapFlags::FIXED;
        mmap(start, size, access, flags, fd, 0)?;
        if before > 0 {
            munmap(room, before)?;
        }
        let after = arch::ALIAS - before;
        if after > 0 {
            munmap(room.byte_add(whole - after), after)?;
        }
        start
    };
    NonNull::new(start.cast()).context("a mapping at null")
}

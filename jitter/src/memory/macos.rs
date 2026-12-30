//! Memory that processes share on macOS.
//!
//! It refuses to run code from a file in memory. It does run code from a memory
//! object of the kernel, which has no descriptor. A process can only leave it to
//! those that it starts, so a program that runs without its compiler gets a
//! copy of its code.
use crate::arch;
use anyhow::{Context, Result, ensure};
use libc::{kern_return_t, mach_port_t, vm_prot_t};
use rustix::{
    fs::{Mode, fstat, ftruncate},
    mm::{MapFlags, MprotectFlags, ProtFlags, mmap, mprotect, munmap},
    shm,
};
use std::{
    ffi::c_int,
    io,
    os::fd::{AsFd, BorrowedFd, OwnedFd},
    process::{Child, Command},
    ptr::{NonNull, null_mut},
    slice,
    sync::{
        Mutex,
        atomic::{AtomicU64, Ordering},
    },
};

const READ: vm_prot_t = 1;
const WRITE: vm_prot_t = 2;
const EXECUTE: vm_prot_t = 4;
/// The entry is of new memory, and not of some that is mapped.
const NAMED_CREATE: vm_prot_t = 0x20000;
const ANYWHERE: c_int = 1;
/// At this address, or not at all.
const FIXED: c_int = 0;
const NO_PORT: mach_port_t = 0;

unsafe extern "C" {
    static mach_task_self_: mach_port_t;
    fn mach_make_memory_entry_64(
        task: mach_port_t,
        size: *mut u64,
        offset: u64,
        permission: vm_prot_t,
        entry: *mut mach_port_t,
        parent: mach_port_t,
    ) -> kern_return_t;
    fn mach_vm_map(
        task: mach_port_t,
        address: *mut u64,
        size: u64,
        mask: u64,
        flags: c_int,
        entry: mach_port_t,
        offset: u64,
        copy: c_int,
        access: vm_prot_t,
        most_access: vm_prot_t,
        inheritance: c_int,
    ) -> kern_return_t;
    fn mach_ports_register(task: mach_port_t, ports: *const mach_port_t, n: u32) -> kern_return_t;
    fn mach_ports_lookup(
        task: mach_port_t,
        ports: *mut *mut mach_port_t,
        n: *mut u32,
    ) -> kern_return_t;
    fn mach_port_deallocate(task: mach_port_t, port: mach_port_t) -> kern_return_t;
    fn mach_error_string(error: kern_return_t) -> *const libc::c_char;
}

fn this_task() -> mach_port_t {
    // SAFETY: Only written before `main` and in a new process of `fork`.
    unsafe { mach_task_self_ }
}

fn check(result: kern_return_t) -> io::Result<()> {
    if result == 0 {
        return Ok(());
    }
    // SAFETY: A constant string for every number.
    let text = unsafe { std::ffi::CStr::from_ptr(mach_error_string(result)) };
    Err(io::Error::other(text.to_string_lossy()))
}

/// A process gets every descriptor that is open when it starts, unless that is
/// marked. macOS has no way to open one with the mark. So whoever opens some
/// and marks them holds this, and whoever starts a process that stays.
pub(crate) static STARTING: Mutex<()> = Mutex::new(());

/// How many ports a process can have for those that it starts.
const REGISTERED: usize = 3;

/// Each has to be [released](release).
fn registered() -> io::Result<[mach_port_t; REGISTERED]> {
    let (mut ports, mut n) = (null_mut(), 0);
    let mut found = [NO_PORT; REGISTERED];
    // SAFETY: The kernel makes an array of that many names, in pages that this
    // process then gives back.
    unsafe {
        check(mach_ports_lookup(this_task(), &mut ports, &mut n))?;
        if !ports.is_null() {
            let names = slice::from_raw_parts(ports, n as usize);
            found
                .iter_mut()
                .zip(names)
                .for_each(|(to, name)| *to = *name);
            let size = size_of_val(names);
            check(libc::vm_deallocate(this_task(), ports as usize, size))?;
        }
    }
    Ok(found)
}

fn release(ports: &[mach_port_t]) {
    for port in ports.iter().filter(|port| **port != NO_PORT) {
        // SAFETY: The caller got it from the kernel, and uses it no more.
        let _ = unsafe { mach_port_deallocate(this_task(), *port) };
    }
}

fn register(ports: [mach_port_t; REGISTERED]) -> io::Result<()> {
    // SAFETY: Reads that many names.
    check(unsafe { mach_ports_register(this_task(), ports.as_ptr(), REGISTERED as u32) })
}

/// Whether [`Code::lend`] copies what a program needs.
pub(crate) const COPIES: bool = true;

/// Memory that this process writes code to, and others run it from.
pub(crate) struct Code(mach_port_t);

/// How many descriptors tell another process of it.
pub(crate) const CODE_FDS: usize = 0;

impl Code {
    /// Also returns where this process has it. Only the parts that are written
    /// to take memory.
    pub fn new(size: u64) -> Result<(Self, NonNull<u8>)> {
        let mut entry = NO_PORT;
        let mut got = size;
        let access = NAMED_CREATE | READ | WRITE | EXECUTE;
        // SAFETY: Writes to the two variables.
        let made = unsafe {
            mach_make_memory_entry_64(this_task(), &mut got, 0, access, &mut entry, NO_PORT)
        };
        check(made).context("making memory for code")?;
        let this = Self(entry);
        ensure!(got == size, "memory of another size");
        // SAFETY: A new mapping, which overlaps nothing.
        let start = unsafe { this.map_as(None, size, READ | WRITE, READ | WRITE)? };
        Ok((this, start))
    }

    /// Start a process that is to run what is in it.
    pub fn start(&self, command: &mut Command) -> io::Result<Child> {
        const TRIES: usize = 10;
        let _starting = STARTING.lock().unwrap_or_else(|e| e.into_inner());
        for _ in 0..TRIES {
            // A new process gets the ports that are registered. Libraries of the
            // system register some of their own when a process first uses them,
            // so they stay, and may take the place of this one at any time.
            let others = registered()?;
            register([self.0, others[0], others[1]])?;
            let child = command.spawn();
            let after = registered()?;
            release(&after);
            let handed_over = after[0] == self.0;
            if handed_over {
                register(others)?;
            }
            release(&others);
            if handed_over {
                return child;
            }
            let mut child = child?;
            child.kill()?;
            child.wait()?;
        }
        Err(io::Error::other("no way to hand over the memory for code"))
    }

    /// What that process then has to receive.
    pub fn fds(&self) -> [BorrowedFd<'_>; CODE_FDS] {
        []
    }

    pub fn received(_: [OwnedFd; CODE_FDS]) -> Result<Self> {
        let [code, others @ ..] = registered()?;
        ensure!(code != NO_PORT, "started without memory for code");
        // No process that this one forks needs it.
        register([others[0], others[1], NO_PORT])?;
        release(&others);
        Ok(Self(code))
    }

    /// Map it to run from there. Changes by the compiler show up.
    ///
    /// # Safety
    /// The caller must not have used these addresses for something else.
    pub unsafe fn map(&self, at: u64, size: u64) -> Result<()> {
        let access = READ | EXECUTE;
        // SAFETY: As the caller says.
        unsafe { self.map_as(Some(at), size, access, access)? };
        Ok(())
    }

    /// # Safety
    /// The caller must not have used the address for something else.
    unsafe fn map_as(
        &self,
        at: Option<u64>,
        size: u64,
        access: vm_prot_t,
        most: vm_prot_t,
    ) -> Result<NonNull<u8>> {
        // SAFETY: As the caller says.
        unsafe { map(self.0, at, size, access, most, libc::VM_INHERIT_SHARE) }
    }

    /// For a process that this one did not start: a copy of these parts, each
    /// with where it starts.
    pub fn lend(&self, parts: &[(u64, &[u8])]) -> Result<OwnedFd> {
        let head = 1 + 2 * parts.len();
        let size = head * 8 + parts.iter().map(|(_, bytes)| bytes.len()).sum::<usize>();
        let (fd, start) = data(size)?;
        // SAFETY: Nothing else has this memory yet.
        let copy = unsafe { slice::from_raw_parts_mut(start.as_ptr(), size) };
        let (words, mut rest) = copy.split_at_mut(head * 8);
        let lengths = (parts.iter()).flat_map(|(at, bytes)| [*at, bytes.len() as u64]);
        let head = [parts.len() as u64].into_iter().chain(lengths);
        for (to, word) in words.as_chunks_mut().0.iter_mut().zip(head) {
            *to = word.to_le_bytes();
        }
        for (_, bytes) in parts {
            let to = rest.split_off_mut(..bytes.len()).expect("room for all");
            to.copy_from_slice(bytes);
        }
        // SAFETY: Made above, and nothing refers to it any more.
        unsafe { munmap(start.as_ptr().cast(), size)? };
        Ok(fd)
    }
}

impl Drop for Code {
    fn drop(&mut self) {
        release(&[self.0]);
    }
}

/// Map code from [`Code::lend`] in that process.
///
/// # Safety
/// The caller must not have used these addresses for something else.
pub(crate) unsafe fn map_lent(code: &OwnedFd, at: u64, size: u64) -> Result<()> {
    let length = usize::try_from(fstat(code)?.st_size)?;
    let copy = view(code, length)?;
    // SAFETY: Nothing changes the copy while this process has it.
    let bytes = unsafe { slice::from_raw_parts(copy.as_ptr(), length) };
    // SAFETY: As the caller says.
    let start = unsafe { map_own(at, size)?.as_ptr() };
    let (words, _) = bytes.as_chunks();
    let word = |i: usize| words.get(i).map(|word| u64::from_le_bytes(*word));
    let parts = word(0).context("no parts")? as usize;
    let mut rest = (parts.checked_mul(16))
        .and_then(|head| bytes.get(8 + head..))
        .context("a copy that ends early")?;
    for i in 0..parts {
        let (to, n) = (word(1 + 2 * i), word(2 + 2 * i));
        let (to, n) = (to.context("no start")?, n.context("no length")?);
        let part = rest.split_off(..n as usize);
        let part = part.context("a copy that ends early")?;
        let end = to.checked_add(n);
        ensure!(end.is_some_and(|end| end <= size), "code in no space");
        // SAFETY: Inside the memory mapped above, which nothing else has.
        unsafe {
            let to = start.add(to as usize);
            to.copy_from_nonoverlapping(part.as_ptr(), part.len());
            arch::written(to, part.len());
        }
    }
    // SAFETY: Nothing refers to the copy any more, and nothing runs yet.
    unsafe {
        munmap(copy.as_ptr().cast(), length)?;
        let run = MprotectFlags::READ | MprotectFlags::EXEC;
        mprotect(start.cast(), size.try_into()?, run)?;
    }
    Ok(())
}

/// Memory that this process writes to and others read.
pub(crate) fn data(size: usize) -> Result<(OwnedFd, NonNull<u8>)> {
    static MADE: AtomicU64 = AtomicU64::new(0);
    let made = MADE.fetch_add(1, Ordering::Relaxed);
    // It has this name only until it is open.
    let name = format!("/jitter-{}-{made}", std::process::id());
    let flags = shm::OFlags::CREATE | shm::OFlags::EXCL | shm::OFlags::RDWR;
    let fd = shm::open(&*name, flags, Mode::RUSR | Mode::WUSR)?;
    shm::unlink(&*name)?;
    ftruncate(&fd, size as u64)?;
    let access = ProtFlags::READ | ProtFlags::WRITE;
    // SAFETY: A new mapping at an address of the kernel's choice.
    let start = unsafe { mmap(null_mut(), size, access, MapFlags::SHARED, &fd, 0)? };
    Ok((fd, NonNull::new(start.cast()).context("a mapping at null")?))
}

/// The same with these bytes, which nothing changes any more.
pub(crate) fn data_of(bytes: &[u8]) -> Result<OwnedFd> {
    let (fd, start) = data(bytes.len())?;
    // SAFETY: Nothing else has this memory yet, and it is as large.
    unsafe {
        start.copy_from_nonoverlapping(NonNull::from(bytes).cast(), bytes.len());
        munmap(start.as_ptr().cast(), bytes.len())?;
    }
    Ok(fd)
}

/// Map such memory to read it, for as long as this process runs.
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
    let size = size.min(fstat(&data)?.st_size.try_into()?);
    let to = at as *mut _;
    // SAFETY: Without `MAP_FIXED` the kernel replaces nothing, and maps it
    // elsewhere if the address is taken.
    let got = unsafe {
        mmap(
            to,
            size.try_into()?,
            ProtFlags::READ,
            MapFlags::SHARED,
            data,
            0,
        )?
    };
    ensure!(got == to, "the address {at:#x} is taken");
    Ok(())
}

/// Map memory that starts out zero. Each process that this one forks then has
/// it for itself.
///
/// # Safety
/// The caller must not have used these addresses for something else.
pub(crate) unsafe fn map_own(at: u64, size: u64) -> Result<NonNull<u8>> {
    let (access, most) = (READ | WRITE, READ | WRITE | EXECUTE);
    // SAFETY: As the caller says.
    unsafe { map(NO_PORT, Some(at), size, access, most, libc::VM_INHERIT_COPY) }
}

/// Map a memory object, or new memory, at an address that is free.
///
/// # Safety
/// The caller must not have used the address for something else.
unsafe fn map(
    entry: mach_port_t,
    at: Option<u64>,
    size: u64,
    access: vm_prot_t,
    most: vm_prot_t,
    inheritance: c_int,
) -> Result<NonNull<u8>> {
    let mut address = at.unwrap_or(0);
    let flags = if at.is_some() { FIXED } else { ANYWHERE };
    let mask = arch::ALIAS as u64 - 1;
    // SAFETY: The kernel refuses an address that is taken.
    check(unsafe {
        mach_vm_map(
            this_task(),
            &mut address,
            size,
            if at.is_some() { 0 } else { mask },
            flags,
            entry,
            0,
            0,
            access,
            most,
            inheritance,
        )
    })
    .with_context(|| format!("mapping {size:#x} bytes at {address:#x}"))?;
    NonNull::new(address as *mut u8).context("a mapping at null")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn starting_a_process_leaves_what_others_registered_and_no_memory() {
        unsafe extern "C" {
            fn mach_port_type(task: mach_port_t, port: mach_port_t, kind: *mut u32) -> c_int;
        }
        let exists = |port| {
            let mut kind = 0;
            // SAFETY: Writes to the variable.
            unsafe { mach_port_type(this_task(), port, &mut kind) == 0 }
        };
        let (other, _) = Code::new(1 << 20).unwrap();
        register([other.0, NO_PORT, NO_PORT]).unwrap();
        let (code, _) = Code::new(1 << 20).unwrap();
        let mut child = code.start(&mut Command::new("/usr/bin/true")).unwrap();
        assert!(child.wait().unwrap().success());
        let found = registered().unwrap();
        release(&found);
        assert_eq!(found, [other.0, NO_PORT, NO_PORT]);
        register([NO_PORT; REGISTERED]).unwrap();
        let ports = [code.0, other.0];
        assert!(ports.iter().all(|port| exists(*port)));
        drop((code, other));
        assert!(!ports.iter().any(|port| exists(*port)));
    }
}

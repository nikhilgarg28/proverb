//! The process that every test is forked from. It has the space's memory
//! mapped, runs on one thread and never calls compiled code itself, so each
//! test starts from the same state.
use super::threads;
use super::wire::{Event, Socket};
use crate::link::RUNTIME;
use crate::space::{map_slots, map_space};
use anyhow::{Context, Result, ensure};
use rustix::process::{self, Resource, Rlimit, Signal};
use std::{
    io,
    os::fd::{AsFd, OwnedFd},
    sync::{Mutex, OnceLock, PoisonError},
};

// The Linux x86-64 compiler runtime supplies the same 128-bit division
// helpers used by native objects linked ahead of time.
unsafe extern "C" {
    fn __udivti3(a: u128, b: u128) -> u128;
    fn __divti3(a: i128, b: i128) -> i128;
    fn __umodti3(a: u128, b: u128) -> u128;
    fn __modti3(a: i128, b: i128) -> i128;
}

/// Where the runtime of compiled code is in this process, with this way to
/// end it.
pub(super) fn runtime(abort: extern "C" fn(u64) -> !) -> [u64; RUNTIME.len()] {
    RUNTIME.map(|name| match name {
        "jitter_abort" => abort as *const () as u64,
        "jitter_scratch" => threads::scratch as *const () as u64,
        "jitter_thread_start" => threads::start as *const () as u64,
        "jitter_thread_join" => threads::join as *const () as u64,
        "memcpy" => libc::memcpy as *const () as u64,
        "memmove" => libc::memmove as *const () as u64,
        "memset" => libc::memset as *const () as u64,
        "malloc" => libc::malloc as *const () as u64,
        "aligned_alloc" => libc::aligned_alloc as *const () as u64,
        "free" => libc::free as *const () as u64,
        "syscall" => libc::syscall as *const () as u64,
        "__udivti3" => __udivti3 as *const () as u64,
        "__divti3" => __divti3 as *const () as u64,
        "__umodti3" => __umodti3 as *const () as u64,
        "__modti3" => __modti3 as *const () as u64,
        _ => unreachable!("{name} has no address"),
    })
}

/// The connection of this run. A thread keeps it for as long as it waits for
/// an answer, so that no other thread takes that one.
static HOST: OnceLock<Mutex<Socket>> = OnceLock::new();

/// Tell the compiler something. A run without a compiler has nothing left to
/// do.
fn with_host<T>(tell: impl FnOnce(&Socket) -> io::Result<T>) -> T {
    let host = HOST.get().expect("the connection of a run").lock();
    let host = host.unwrap_or_else(PoisonError::into_inner);
    // SAFETY: Ends this process at once.
    tell(&host).unwrap_or_else(|_| unsafe { libc::_exit(1) })
}

/// Where a function is that had no address when it was called. The compiler
/// ends this process when there is none.
extern "C" fn find(function: u32) -> u64 {
    with_host(|host| {
        host.send(&Event::Need(function).words(), &[])?;
        let ([address], []) = host.recv()?;
        Ok(address)
    })
}

/// What the gate of a function without an address jumps to, with its number
/// in r11. It asks for the address, and calls it with the same arguments.
#[unsafe(naked)]
unsafe extern "C" fn missing() {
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
        find = sym find,
    )
}

/// An abort that the program asked for, with what its compiler wants to
/// know about it.
extern "C" fn abort_guest(payload: u64) -> ! {
    with_host(|host| host.send(&Event::Abort(payload).words(), &[]));
    std::process::abort()
}

/// Run one function in a process of its own.
fn guest(
    parent: process::Pid,
    host: Socket,
    [slots, errors]: &[OwnedFd; 2],
    call: [u64; 2],
) -> Result<()> {
    process::set_parent_process_death_signal(Some(Signal::KILL))?;
    ensure!(process::getppid() == Some(parent), "the worker stopped");
    let pid = process::pidfd_open(process::getpid(), process::PidfdFlags::empty())?;
    // Whoever may have to end this process can do so from now on.
    host.send(&[0], &[pid.as_fd()])?;
    rustix::stdio::dup2_stderr(errors)?;
    // SAFETY: The worker leaves these addresses free.
    unsafe { map_slots(slots)? };
    ensure!(HOST.set(Mutex::new(host)).is_ok(), "one run in a process");
    let [entry, argument] = call;
    // SAFETY: The compiler linked a function of this type at that address.
    let entry = unsafe { std::mem::transmute::<u64, extern "C" fn(u64) -> u64>(entry) };
    let result = Event::Return(entry(argument));
    with_host(|host| host.send(&result.words(), &[]));
    Ok(())
}

fn limit(resource: Resource, requested: u64) -> Result<()> {
    let n = process::getrlimit(resource)
        .current
        .unwrap_or(u64::MAX)
        .min(requested);
    process::setrlimit(
        resource,
        Rlimit {
            current: Some(n),
            maximum: Some(n),
        },
    )?;
    Ok(())
}

/// The memory mapped so far. The allocator can reserve a large part before
/// `main`, and the space is large too, so the limit is on what comes on top.
fn mapped() -> Result<u64> {
    let statm = std::fs::read_to_string("/proc/self/statm")?;
    let pages = statm.split(' ').next().context("reading mapped size")?;
    Ok(pages.parse::<u64>()? * rustix::param::page_size() as u64)
}

/// What an executable does that was started with `--image-worker`.
///
/// # Safety
/// Must run immediately after exec, on the only thread, with the trusted
/// host connected to stdin. Never invoke from an async runtime.
pub unsafe fn worker_main() -> Result<()> {
    let host = Socket::from(io::stdin().as_fd().try_clone_to_owned()?);
    let null = std::fs::File::options()
        .read(true)
        .write(true)
        .open("/dev/null")?;
    rustix::stdio::dup2_stdin(&null)?;
    let ([memory_bytes], [text]) = host.recv()?;
    // SAFETY: Nothing in this process has asked for these addresses.
    unsafe { map_space(&text)? };
    drop(text);
    limit(Resource::Core, 0)?;
    limit(Resource::As, memory_bytes.saturating_add(mapped()?))?;
    // No zombies. The host follows each process through its pidfd.
    if unsafe { libc::signal(libc::SIGCHLD, libc::SIG_IGN) } == libc::SIG_ERR {
        return Err(io::Error::last_os_error().into());
    }
    ensure!(
        std::fs::read_dir("/proc/self/task")?.count() == 1,
        "a worker has one thread"
    );
    let missing = missing as *const () as u64;
    host.send(&[&[missing][..], &runtime(abort_guest)].concat(), &[])?;
    // This process can outlive what the stream belongs to.
    rustix::stdio::dup2_stderr(&null)?;

    let parent = process::getpid();
    loop {
        let (call, [peer, slots, errors]) = match host.recv() {
            Ok(request) => request,
            Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => return Ok(()),
            Err(e) => return Err(e).context("receiving a request"),
        };
        // No runtime, locks or other threads exist in this process, and the
        // new one ends without unwinding into this loop.
        match unsafe { libc::fork() } {
            // Dropping the socket tells the host.
            -1 => continue,
            0 => {
                let result = guest(parent, peer.into(), &[slots, errors], call);
                unsafe { libc::_exit(i32::from(result.is_err())) }
            }
            _ => {}
        }
    }
}

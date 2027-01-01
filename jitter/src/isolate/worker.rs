//! The process that every test is forked from. It has the space's memory
//! mapped, runs on one thread and never calls compiled code itself, so each
//! test starts from the same state.
#[cfg(target_arch = "aarch64")]
use super::own;
use super::wire::{Event, Socket};
use super::{process, threads};
use crate::arch;
use crate::link::RUNTIME;
use crate::memory::Code;
#[cfg(target_arch = "x86_64")]
use crate::space::map_slots;
use crate::space::map_space;
use anyhow::{Context, Result, ensure};
use rustix::process::Pid;
use std::{
    io,
    os::fd::{AsFd, OwnedFd},
    sync::{Mutex, OnceLock, PoisonError},
};

// The compiler runtime supplies the same 128-bit division
// helpers used by native objects linked ahead of time.
unsafe extern "C" {
    fn __udivti3(a: u128, b: u128) -> u128;
    fn __divti3(a: i128, b: i128) -> i128;
    fn __umodti3(a: u128, b: u128) -> u128;
    fn __modti3(a: i128, b: i128) -> i128;
}
#[cfg(target_os = "macos")]
unsafe extern "C" {
    fn __ulock_wait(operation: u32, at: *mut libc::c_void, old: u64, timeout: u32) -> i32;
    fn __ulock_wake(operation: u32, at: *mut libc::c_void, value: u64) -> i32;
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
        #[cfg(target_os = "linux")]
        "syscall" => libc::syscall as *const () as u64,
        #[cfg(target_os = "macos")]
        "__ulock_wait" => __ulock_wait as *const () as u64,
        #[cfg(target_os = "macos")]
        "__ulock_wake" => __ulock_wake as *const () as u64,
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
pub(crate) extern "C" fn find(function: u32) -> u64 {
    with_host(|host| {
        host.send(&Event::Need(function).words(), &[])?;
        let ([address], []) = host.recv()?;
        #[cfg(target_arch = "aarch64")]
        own::take_over();
        Ok(address)
    })
}

/// An abort that the program asked for, with what its compiler wants to
/// know about it.
extern "C" fn abort_guest(payload: u64) -> ! {
    with_host(|host| host.send(&Event::Abort(payload).words(), &[]));
    // The host does not ask how this process ended, and the system may write a
    // report about one that aborts.
    // SAFETY: Ends this process at once.
    unsafe { libc::_exit(1) }
}

/// Run one function in a process of its own.
fn guest(keeper: Pid, host: Socket, [slots, errors]: &[OwnedFd; 2], call: [u64; 2]) -> Result<()> {
    let running = process::begin(keeper)?;
    // Whoever may have to end this process can do so from now on.
    host.send(&[0], &[running.as_fd()])?;
    rustix::stdio::dup2_stderr(errors)?;
    #[cfg(target_arch = "x86_64")]
    // SAFETY: The worker leaves these addresses free.
    unsafe {
        map_slots(slots)?
    };
    #[cfg(target_arch = "aarch64")]
    own::start(slots)?;
    ensure!(HOST.set(Mutex::new(host)).is_ok(), "one run in a process");
    let [entry, argument] = call;
    // SAFETY: The compiler linked a function of this type at that address.
    let entry = unsafe { std::mem::transmute::<u64, extern "C" fn(u64) -> u64>(entry) };
    let result = Event::Return(entry(argument));
    with_host(|host| host.send(&result.words(), &[]));
    Ok(())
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
    let keeper = process::keeper()?;
    let ([memory_bytes], code) = host.recv()?;
    // SAFETY: Nothing in this process has asked for these addresses.
    unsafe { map_space(&Code::received(code)?)? };
    #[cfg(target_arch = "aarch64")]
    // SAFETY: As above.
    unsafe {
        own::map()?
    };
    process::limit(memory_bytes)?;
    // No zombies. The host follows each process through its pidfd.
    if unsafe { libc::signal(libc::SIGCHLD, libc::SIG_IGN) } == libc::SIG_ERR {
        return Err(io::Error::last_os_error().into());
    }
    ensure!(process::threads()? == 1, "a worker has one thread");
    let missing = arch::missing as *const () as u64;
    host.send(&[&[missing][..], &runtime(abort_guest)].concat(), &[])?;
    // This process can outlive what the stream belongs to.
    rustix::stdio::dup2_stderr(&null)?;

    loop {
        let (call, [peer, slots, errors]) = match host.recv() {
            Ok(request) => request,
            Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => return Ok(()),
            Err(e) => return Err(e).context("receiving a request"),
        };
        let peer = Socket::from(peer);
        #[cfg(target_os = "macos")]
        // The host waits for this before it closes its copy.
        let _ = peer.send(&[], &[]);
        // No runtime, locks or other threads exist in this process, and the
        // new one ends without unwinding into this loop.
        match unsafe { libc::fork() } {
            // Dropping the socket tells the host.
            -1 => continue,
            0 => {
                let result = guest(keeper, peer, &[slots, errors], call);
                unsafe { libc::_exit(i32::from(result.is_err())) }
            }
            _ => {}
        }
    }
}

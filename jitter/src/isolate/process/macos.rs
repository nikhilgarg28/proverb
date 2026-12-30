//! What a run and its worker ask of macOS.
//!
//! It has no descriptor for a process, and does not end one with its parent. So
//! each run has a thread that waits until the compiler lets go of the run, or
//! the worker ends, and then ends the run.
use super::wire::Socket;
use crate::memory::STARTING;
use anyhow::{Result, ensure};
use rustix::{
    event::kqueue::{Event, EventFilter, EventFlags, ProcessEvents, kevent, kqueue},
    io::{FdFlags, fcntl_setfd},
    net::{AddressFamily, RecvFlags, SendFlags, SocketFlags, SocketType, socketpair, sockopt},
    process::{self, Pid, Resource, Rlimit},
};
use std::{
    io,
    os::fd::{AsFd, AsRawFd, OwnedFd},
    ptr::null_mut,
};

/// A connection that notices when the other end closes. Those of macOS that keep
/// messages apart do not wake up whoever waits already.
pub(super) fn connection() -> io::Result<(OwnedFd, OwnedFd)> {
    let _starting = STARTING.lock().unwrap_or_else(|e| e.into_inner());
    let kind = SocketType::STREAM;
    let (a, b) = socketpair(AddressFamily::UNIX, kind, SocketFlags::empty(), None)?;
    for end in [&a, &b] {
        private(end)?;
        sockopt::set_socket_nosigpipe(end, true)?;
    }
    Ok((a, b))
}

/// Keep a descriptor from the programs that this process starts.
pub(super) fn private(fd: impl AsFd) -> io::Result<()> {
    Ok(fcntl_setfd(fd, FdFlags::CLOEXEC)?)
}

pub(super) const SEND: SendFlags = SendFlags::empty();
/// All of a message, however it comes.
pub(super) const RECEIVE: RecvFlags = RecvFlags::WAITALL;

/// The process of a run, by the connection to the thread that ends it.
pub(super) struct Running(Socket);

impl From<OwnedFd> for Running {
    fn from(connection: OwnedFd) -> Self {
        Self(connection.into())
    }
}

impl Drop for Running {
    fn drop(&mut self) {
        // It has nothing left to do, or is to stop. That it ended already is an
        // error here.
        let _ = self.0.send(&[0], &[]);
    }
}

/// The process that no run of this worker may outlive: the worker, which ends
/// with the compiler.
pub(super) fn keeper() -> Result<Pid> {
    Ok(process::getpid())
}

/// The process of a run begins. Returns what its [`Running`] is made of. That
/// stays open here too, as macOS can lose a connection that is closed before it
/// arrived.
pub(super) fn begin(keeper: Pid) -> Result<OwnedFd> {
    const STACK: usize = 64 << 10;
    let (theirs, ours) = Socket::pair()?;
    let ours = OwnedFd::from(ours);
    let queue = kqueue()?;
    let message = EventFilter::Read(ours.as_raw_fd());
    let end = EventFilter::Proc {
        pid: keeper,
        flags: ProcessEvents::EXIT,
    };
    let events = [message, end].map(|filter| Event::new(filter, EventFlags::ADD, null_mut()));
    let mut none: [Event; 0] = [];
    // SAFETY: Both descriptors stay open until this process ends.
    unsafe { kevent(&queue, &events, &mut none[..], None)? };
    ensure!(process::getppid() == Some(keeper), "the worker stopped");
    let watch = move || {
        let mut happened = Vec::with_capacity(1);
        let _ours = ours;
        loop {
            // SAFETY: As above.
            let waited = unsafe {
                kevent(
                    &queue,
                    &[],
                    rustix::buffer::spare_capacity(&mut happened),
                    None,
                )
            };
            if !matches!(waited, Err(rustix::io::Errno::INTR)) {
                // SAFETY: Ends this process at once, whatever its other threads
                // do.
                unsafe { libc::_exit(1) }
            }
        }
    };
    std::thread::Builder::new().stack_size(STACK).spawn(watch)?;
    let theirs = OwnedFd::from(theirs);
    std::mem::forget(theirs.try_clone()?);
    Ok(theirs)
}

/// No core dumps of this process and those that it forks. macOS does not limit
/// their memory, whatever one asks for.
pub(super) fn limit(_: u64) -> Result<()> {
    let maximum = process::getrlimit(Resource::Core).maximum;
    process::setrlimit(
        Resource::Core,
        Rlimit {
            current: Some(0),
            maximum,
        },
    )?;
    Ok(())
}

/// How many threads this process has.
pub(super) fn threads() -> Result<usize> {
    const SIZE: i32 = size_of::<libc::proc_taskinfo>() as i32;
    let mut info = std::mem::MaybeUninit::<libc::proc_taskinfo>::uninit();
    // SAFETY: Writes at most that many bytes, and tells how many it wrote.
    let info = unsafe {
        let (pid, to) = (std::process::id() as i32, info.as_mut_ptr().cast());
        let got = libc::proc_pidinfo(pid, libc::PROC_PIDTASKINFO, 0, to, SIZE);
        ensure!(got == SIZE, "reading the number of threads");
        info.assume_init()
    };
    Ok(info.pti_threadnum as usize)
}

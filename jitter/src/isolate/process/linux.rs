//! What a run and its worker ask of Linux.
use anyhow::{Context, Result, ensure};
use rustix::{
    net::{AddressFamily, RecvFlags, SendFlags, SocketFlags, SocketType, socketpair},
    process::{self, Pid, PidfdFlags, Resource, Rlimit, Signal},
};
use std::{io, os::fd::OwnedFd};

/// A connection that keeps messages apart.
pub(super) fn connection() -> io::Result<(OwnedFd, OwnedFd)> {
    let flags = SocketFlags::CLOEXEC;
    Ok(socketpair(
        AddressFamily::UNIX,
        SocketType::SEQPACKET,
        flags,
        None,
    )?)
}

pub(super) const SEND: SendFlags = SendFlags::NOSIGNAL;
pub(super) const RECEIVE: RecvFlags = RecvFlags::CMSG_CLOEXEC;

/// The process of a run, by a descriptor that never means another one.
pub(super) struct Running(OwnedFd);

impl From<OwnedFd> for Running {
    fn from(process: OwnedFd) -> Self {
        Self(process)
    }
}

impl Drop for Running {
    fn drop(&mut self) {
        // It has nothing left to do, or is to stop.
        let _ = process::pidfd_send_signal(&self.0, Signal::KILL);
    }
}

/// The process that no run of this worker may outlive: the worker.
pub(super) fn keeper() -> Result<Pid> {
    Ok(process::getpid())
}

/// The process of a run begins. Returns what its [`Running`] is made of.
pub(super) fn begin(keeper: Pid) -> Result<OwnedFd> {
    process::set_parent_process_death_signal(Some(Signal::KILL))?;
    ensure!(process::getppid() == Some(keeper), "the worker stopped");
    Ok(process::pidfd_open(process::getpid(), PidfdFlags::empty())?)
}

/// For this process and those that it forks: that much memory on top of what
/// it has mapped, and no core dumps.
pub(super) fn limit(memory_bytes: u64) -> Result<()> {
    lower(Resource::Core, 0)?;
    lower(Resource::As, memory_bytes.saturating_add(mapped()?))
}

fn lower(resource: Resource, requested: u64) -> Result<()> {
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

/// How many threads this process has.
pub(super) fn threads() -> Result<usize> {
    Ok(std::fs::read_dir("/proc/self/task")?.count())
}

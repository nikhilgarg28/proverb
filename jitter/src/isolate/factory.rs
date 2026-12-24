//! One blank, single-threaded ORC process per resident cache.
use super::{Init, Limits, Pool, Running, wire};
use anyhow::{Context, Result, ensure};
use std::{
    os::{
        fd::{AsRawFd, OwnedFd},
        unix::net::UnixStream as Socket,
    },
    process::{Child, Command, Stdio},
    sync::{Arc, Mutex},
};
use tokio::{
    io::{Interest, unix::AsyncFd},
    net::UnixStream,
};

pub(super) struct Process(Mutex<Child>);
impl Process {
    pub(super) async fn start(pool: &Pool, init: Init) -> Result<(Self, UnixStream)> {
        let (socket, peer) = Socket::pair()?;
        socket.set_nonblocking(true)?;
        let mut control = UnixStream::from_std(socket)?;
        let child = Command::new(&pool.executable)
            .arg("--image-worker")
            .stdin(Stdio::from(OwnedFd::from(peer)))
            .stdout(Stdio::null())
            .spawn()
            .context("starting Jitter worker")?;
        let process = Self(Mutex::new(child));
        wire::write(&mut control, &init).await?;
        Ok((process, control))
    }
    fn live(&self) -> bool {
        matches!(self.0.lock().unwrap().try_wait(), Ok(None))
    }
}
impl Drop for Process {
    fn drop(&mut self) {
        let child = self.0.get_mut().unwrap_or_else(|e| e.into_inner());
        let _ = child.kill();
        let _ = child.wait();
    }
}

pub(super) enum Template {
    Direct(Process),
    Forked {
        pid: u32,
        child: Running,
        owner: Arc<Factory>,
    },
}
impl Template {
    pub(super) fn pid(&self) -> u32 {
        match self {
            Self::Direct(p) => p.0.lock().unwrap().id(),
            Self::Forked { pid, .. } => *pid,
        }
    }
    pub(super) fn live(&self) -> bool {
        match self {
            Self::Direct(p) => p.live(),
            Self::Forked { child, owner, .. } => {
                let mut fd = libc::pollfd {
                    fd: child.0.as_raw_fd(),
                    events: libc::POLLIN,
                    revents: 0,
                };
                // An exited process makes its pidfd readable even after auto-reap.
                owner.live() && unsafe { libc::poll(&mut fd, 1, 0) == 0 }
            }
        }
    }
}

pub(super) struct Factory {
    executable: std::path::PathBuf,
    memory_bytes: u64,
    timed: bool,
    process: Process,
    control: UnixStream,
}
impl Factory {
    pub(super) async fn start(pool: &Pool, limits: &Limits) -> Result<Self> {
        let (process, mut control) = Process::start(
            pool,
            Init {
                factory: true,
                roots: vec![],
                timed: pool.client.timings.is_some(),
                memory_bytes: limits.memory_bytes,
            },
        )
        .await?;
        ensure!(
            wire::read::<bool>(&mut control).await?,
            "worker initialization failed"
        );
        Ok(Self {
            executable: pool.executable.clone(),
            memory_bytes: limits.memory_bytes,
            timed: pool.client.timings.is_some(),
            process,
            control,
        })
    }
    pub(super) fn matches(&self, pool: &Pool, limits: &Limits) -> bool {
        self.executable == pool.executable
            && self.memory_bytes == limits.memory_bytes
            && self.timed == pool.client.timings.is_some()
    }
    pub(super) fn live(&self) -> bool {
        self.process.live()
    }
    pub(super) async fn fork(self: Arc<Self>, roots: &[String]) -> Result<(Template, UnixStream)> {
        let (socket, peer) = Socket::pair()?;
        socket.set_nonblocking(true)?;
        let mut io = UnixStream::from_std(socket)?;
        self.control
            .async_io(Interest::WRITABLE, || {
                wire::pass(&self.control, &peer, wire::IMAGE)
            })
            .await?;
        drop(peer);
        // Each request uses its own channel. Until its host has the pidfd the
        // template can only wait for roots, so cancellation closes that channel.
        let (tag, fd) = io
            .async_io(Interest::READABLE, || wire::receive(&io))
            .await?;
        ensure!(tag == wire::PID, "expected template pidfd");
        let child = Running(unsafe { AsyncFd::register(fd)? });
        let pid = wire::read(&mut io).await?;
        wire::write(&mut io, &roots).await?;
        Ok((
            Template::Forked {
                pid,
                child,
                owner: self,
            },
            io,
        ))
    }
}

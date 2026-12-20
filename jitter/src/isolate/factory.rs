//! One blank, single-threaded ORC process per resident cache.
use super::{Init, Pool, Running, wire};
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
    fn spawn(executable: &std::path::Path) -> Result<(Self, Socket)> {
        let (socket, peer) = Socket::pair()?;
        socket.set_nonblocking(true)?;
        let child = Command::new(executable)
            .arg("--image-worker")
            .stdin(Stdio::from(OwnedFd::from(peer)))
            .stdout(Stdio::null())
            .spawn()
            .context("starting Jitter worker")?;
        Ok((Self(Mutex::new(child)), socket))
    }
    pub(super) async fn start(pool: &Pool, init: Init) -> Result<(Self, UnixStream)> {
        let (process, socket) = Self::spawn(&pool.executable)?;
        let mut control = UnixStream::from_std(socket)?;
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

/// The complete set of inputs to a blank worker. No client, store, roots
/// or revision are available until the caller forks an image.
#[derive(PartialEq)]
pub(super) struct Launch {
    pub executable: std::path::PathBuf,
    pub memory_bytes: u64,
    pub timed: bool,
}

pub(super) struct Starting {
    launch: Launch,
    process: Process,
    socket: Socket,
}
impl Starting {
    pub(super) fn spawn(launch: Launch) -> Result<Self> {
        let (process, mut socket) = Process::spawn(&launch.executable)?;
        // One fixed-size message on an empty nonblocking socket. On any
        // partial write, drop and reap the worker instead of retrying it.
        wire::send(
            &mut socket,
            &Init {
                factory: true,
                roots: vec![],
                timed: launch.timed,
                memory_bytes: launch.memory_bytes,
            },
        )?;
        Ok(Self {
            launch,
            process,
            socket,
        })
    }
    pub(super) fn matches(&self, launch: &Launch) -> bool {
        &self.launch == launch && self.process.live()
    }
    pub(super) async fn finish(self, prestarted: bool) -> Result<Factory> {
        let mut control = UnixStream::from_std(self.socket)?;
        let ready: wire::Ready = wire::read(&mut control)
            .await
            .context("worker initialization failed")?;
        Ok(Factory {
            launch: self.launch,
            process: self.process,
            control,
            prestarted,
            orc: ready.orc,
        })
    }
}

pub(super) struct Factory {
    pub launch: Launch,
    pub prestarted: bool,
    pub orc: std::time::Duration,
    process: Process,
    control: UnixStream,
}
impl Factory {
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

//! Starts workers and keeps one for as long as its space has room.
use super::{Image, Limits, Pool, wire};
use crate::Snapshot;
use crate::link::RUNTIME;
use crate::space::{Addresses, Space};
use anyhow::{Context, Result};
use std::{
    os::{
        fd::{AsFd, OwnedFd},
        unix::net::UnixStream as Socket,
    },
    path::PathBuf,
    process::{Child, Command, Stdio},
    sync::{Arc, Mutex},
    time::{Duration, Instant},
};
use tokio::net::UnixStream;

struct Process(Mutex<Child>);

impl Drop for Process {
    fn drop(&mut self) {
        let child = self.0.get_mut().unwrap_or_else(|e| e.into_inner());
        let _ = child.kill();
        let _ = child.wait();
    }
}

/// What a worker is started with. It learns of no program.
#[derive(PartialEq)]
struct Launch {
    executable: PathBuf,
    memory_bytes: u64,
}

/// A worker that may not be ready yet.
struct Starting {
    launch: Launch,
    process: Process,
    socket: Socket,
    space: Space,
    at: Instant,
}

impl Starting {
    fn spawn(launch: Launch) -> Result<Self> {
        let at = Instant::now();
        let space = Space::new()?;
        let (mut socket, peer) = Socket::pair()?;
        let child = Command::new(&launch.executable)
            .arg("--image-worker")
            .stdin(Stdio::from(OwnedFd::from(peer)))
            .stdout(Stdio::null())
            .spawn()
            .context("starting Jitter worker")?;
        let process = Process(Mutex::new(child));
        // These few bytes fit an empty socket.
        wire::pass(&socket, &[space.fd().as_fd()], wire::START)?;
        wire::send(&mut socket, &[launch.memory_bytes])?;
        socket.set_nonblocking(true)?;
        Ok(Self {
            launch,
            process,
            socket,
            space,
            at,
        })
    }

    async fn finish(self) -> Result<Worker> {
        let mut control = UnixStream::from_std(self.socket)?;
        let words: [u64; 1 + RUNTIME.len()] =
            (wire::read(&mut control).await).context("worker initialization failed")?;
        let [missing, runtime @ ..] = words;
        self.space.started(Addresses { missing, runtime })?;
        Ok(Worker {
            launch: self.launch,
            process: self.process,
            control,
            space: self.space,
            start: self.at.elapsed(),
        })
    }
}

/// A process that forks one for each run, and the memory that they share.
pub(super) struct Worker {
    launch: Launch,
    process: Process,
    pub control: UnixStream,
    pub space: Space,
    start: Duration,
}

impl Worker {
    pub(super) fn live(&self) -> bool {
        let mut child = self.process.0.lock().unwrap_or_else(|e| e.into_inner());
        matches!(child.try_wait(), Ok(None))
    }

    pub(super) fn pid(&self) -> u32 {
        self.process
            .0
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .id()
    }

    pub(super) async fn start(pool: &Pool, limits: &Limits) -> Result<Self> {
        Starting::spawn(Launch::of(pool, limits))?.finish().await
    }
}

impl Launch {
    fn of(pool: &Pool, limits: &Limits) -> Self {
        Self {
            executable: pool.executable.clone(),
            memory_bytes: limits.memory_bytes,
        }
    }
}

/// How an image came to its worker.
#[derive(Debug, Default)]
pub struct WorkerUse {
    /// An earlier image had it already, with all that was linked for it.
    pub reused: bool,
    /// It was started before it was needed.
    pub prestarted: bool,
    /// How long the image waited for it.
    pub acquire: Duration,
    /// How long it took to start, for the first image that uses it. Part of
    /// that can be before anything waited for it.
    pub start: Option<Duration>,
}

/// Runs images on one worker, so that each finds the bodies and tables that
/// were linked for the ones before it. The executable and its environment
/// must stay as they are.
#[derive(Default)]
pub struct ImageFactory {
    slot: tokio::sync::Mutex<Slot>,
}

#[derive(Default)]
enum Slot {
    #[default]
    Empty,
    Starting(Box<Starting>),
    Ready(Arc<Worker>),
}

impl ImageFactory {
    /// Start the worker while there is no program yet. Nothing runs in it.
    /// Returns whether it did.
    pub fn prestart(&self, executable: impl Into<PathBuf>, limits: &Limits) -> Result<bool> {
        limits.validate()?;
        let Ok(mut slot) = self.slot.try_lock() else {
            return Ok(false);
        };
        if !matches!(*slot, Slot::Empty) {
            return Ok(false);
        }
        let launch = Launch {
            executable: executable.into(),
            memory_bytes: limits.memory_bytes,
        };
        *slot = Slot::Starting(Box::new(Starting::spawn(launch)?));
        Ok(true)
    }

    /// Whether an image ran on its worker, so that the next one finds
    /// bodies there.
    pub fn is_warm(&self) -> bool {
        (self.slot.try_lock()).is_ok_and(|slot| matches!(*slot, Slot::Ready(_)))
    }

    async fn acquire(&self, pool: &Pool, limits: &Limits) -> Result<(Arc<Worker>, WorkerUse)> {
        let waited = Instant::now();
        let mut slot = self.slot.lock().await;
        let launch = Launch::of(pool, limits);
        let mut work = WorkerUse::default();
        let starting = match std::mem::take(&mut *slot) {
            Slot::Ready(worker)
                if worker.launch == launch && !worker.space.worn() && worker.live() =>
            {
                *slot = Slot::Ready(worker.clone());
                work.reused = true;
                work.acquire = waited.elapsed();
                return Ok((worker, work));
            }
            Slot::Starting(worker) if worker.launch == launch => {
                work.prestarted = true;
                *worker
            }
            _ => Starting::spawn(launch)?,
        };
        let worker = Arc::new(starting.finish().await?);
        *slot = Slot::Ready(worker.clone());
        work.start = Some(worker.start);
        work.acquire = waited.elapsed();
        Ok((worker, work))
    }

    /// Prepare a program to run, on the worker of the images before it.
    pub async fn prepare(
        &self,
        pool: &Pool,
        program: impl Into<Snapshot>,
        roots: &[String],
        limits: &Limits,
    ) -> Result<(Arc<Image>, WorkerUse)> {
        limits.validate()?;
        let prepare = async {
            let (worker, work) = self.acquire(pool, limits).await?;
            let image = Image::new(pool.clone(), worker, program.into(), roots, limits).await?;
            Ok((Arc::new(image), work))
        };
        (tokio::time::timeout(limits.prepare, prepare).await)
            .context("image preparation timed out")?
    }
}

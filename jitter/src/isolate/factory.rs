//! Starts workers and keeps one for as long as its space has room.
use super::{Image, wire::Socket};
use crate::link::RUNTIME;
use crate::space::{Addresses, Space};
use crate::{Client, Snapshot};
use anyhow::{Context, Result, ensure};
use std::{
    os::fd::OwnedFd,
    path::PathBuf,
    process::{Child, Command, Stdio},
    sync::{Arc, Mutex, MutexGuard},
    time::{Duration, Instant},
};

/// A worker that may not be ready yet.
struct Starting {
    process: Process,
    socket: Socket,
    space: Space,
    at: Instant,
}

struct Process(Mutex<Child>);

impl Process {
    fn child(&self) -> MutexGuard<'_, Child> {
        self.0.lock().unwrap_or_else(|e| e.into_inner())
    }
}

impl Drop for Process {
    fn drop(&mut self) {
        let mut child = self.child();
        let _ = child.kill();
        let _ = child.wait();
    }
}

/// A process that forks one for each run, and the memory that they share.
pub(super) struct Worker {
    process: Process,
    pub socket: Socket,
    pub space: Space,
}

impl Worker {
    pub fn live(&self) -> bool {
        matches!(self.process.child().try_wait(), Ok(None))
    }

    pub fn pid(&self) -> u32 {
        self.process.child().id()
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
/// were linked for the ones before it.
pub struct ImageFactory {
    executable: PathBuf,
    memory_bytes: u64,
    slot: Mutex<Slot>,
}

#[derive(Default)]
enum Slot {
    #[default]
    Empty,
    Starting(Box<Starting>),
    Ready(Arc<Worker>),
}

impl ImageFactory {
    /// The executable has to call [`worker_main`](super::worker_main) first
    /// of all when started with `--image-worker`, and to stay as it is. A run
    /// can map that much memory beyond what the process starts with. On macOS,
    /// which has no such limit, it can map more.
    pub fn new(executable: impl Into<PathBuf>, memory_bytes: u64) -> Self {
        Self {
            executable: executable.into(),
            memory_bytes,
            slot: Mutex::default(),
        }
    }

    fn slot(&self) -> MutexGuard<'_, Slot> {
        self.slot.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn start(&self) -> Result<Starting> {
        let at = Instant::now();
        let space = Space::new()?;
        let (socket, peer) = Socket::pair()?;
        let mut command = Command::new(&self.executable);
        command
            .arg("--image-worker")
            .stdin(Stdio::from(OwnedFd::from(peer)))
            .stdout(Stdio::null());
        let child = space.code().start(&mut command);
        let process = Process(Mutex::new(child.context("starting Jitter worker")?));
        socket.send(&[self.memory_bytes], &space.code().fds())?;
        Ok(Starting {
            process,
            socket,
            space,
            at,
        })
    }

    /// End the worker once no image uses it, and wait until it is gone.
    pub fn close(&self) {
        drop(std::mem::take(&mut *self.slot()));
    }

    /// Start the worker while there is no program yet. Nothing runs in it.
    /// Returns whether it did.
    pub fn prestart(&self) -> Result<bool> {
        let mut slot = self.slot();
        let empty = matches!(*slot, Slot::Empty);
        if empty {
            *slot = Slot::Starting(Box::new(self.start()?));
        }
        Ok(empty)
    }

    pub(super) fn acquire(&self) -> Result<(Arc<Worker>, WorkerUse)> {
        const PATIENCE: Duration = Duration::from_secs(30);
        let waited = Instant::now();
        let mut work = WorkerUse::default();
        let mut slot = self.slot();
        let starting = match std::mem::take(&mut *slot) {
            Slot::Ready(worker) if !worker.space.worn() && worker.live() => {
                *slot = Slot::Ready(worker.clone());
                work.reused = true;
                work.acquire = waited.elapsed();
                return Ok((worker, work));
            }
            Slot::Starting(starting) => {
                work.prestarted = true;
                *starting
            }
            _ => self.start()?,
        };
        ensure!(
            starting.socket.wait(waited + PATIENCE)?,
            "the Jitter worker does not start"
        );
        let words = starting.socket.recv();
        let (words, []) = words.context("worker initialization failed")?;
        let words: [u64; 1 + RUNTIME.len()] = words;
        let [missing, runtime @ ..] = words;
        starting.space.started(Addresses { missing, runtime })?;
        work.start = Some(starting.at.elapsed());
        work.acquire = waited.elapsed();
        let worker = Arc::new(Worker {
            process: starting.process,
            socket: starting.socket,
            space: starting.space,
        });
        *slot = Slot::Ready(worker.clone());
        Ok((worker, work))
    }

    /// Prepare a program to run. The bodies of `roots` are linked at once,
    /// all others when a run calls them.
    pub fn prepare(
        &self,
        client: &Client,
        program: impl Into<Snapshot>,
        roots: &[String],
    ) -> Result<(Image, WorkerUse)> {
        let (worker, work) = self.acquire()?;
        let image = Image::new(client.clone(), worker, program.into(), roots)?;
        Ok((image, work))
    }
}

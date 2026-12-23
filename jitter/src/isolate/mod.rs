//! Shared ORC images pinned to immutable snapshots with one disposable Linux process per test.
//! This confines crashes and mutable state. All inputs must still be trusted.
mod base;
pub use base::{Base, BaseWork};
mod cache;
mod factory;
pub use cache::{ImageCache, ImageFactory};
use factory::{Factory, Process, Template};
mod promotion;
use promotion::Promoter;
pub use promotion::Promotions;
mod wire;
mod worker;
use crate::{Bytes, Client, Origin, Priority, Snapshot, Timing, Timings};
use anyhow::{Context, Result, bail, ensure};
use rustix::process::{Signal, pidfd_send_signal};
use std::{
    os::{fd::OwnedFd, unix::net::UnixStream as Socket},
    path::PathBuf,
    sync::Arc,
    time::{Duration, Instant},
};
use tokio::{
    io::{AsyncWriteExt, Interest, unix::AsyncFd},
    net::UnixStream,
    sync::Semaphore,
    time::timeout,
};
use wire::{Call, Event, Header, Init};
#[doc(hidden)]
pub use worker::worker_main;

/// Clones and all images built through this pool share the same concurrency limit.
#[derive(Clone)]
pub struct Pool {
    client: Client,
    executable: PathBuf,
    slots: Arc<Semaphore>,
    promote: bool,
}
#[derive(Clone, Debug)]
pub struct Limits {
    pub prepare: Duration,
    /// Includes fork, lazy artifact requests and linking. Excludes waiting for a slot.
    pub test: Duration,
    /// Address space the template and each child may map beyond what the
    /// process starts with, including LLVM mappings (RLIMIT_AS).
    pub memory_bytes: u64,
}
impl Limits {
    fn validate(&self) -> Result<()> {
        ensure!(
            !self.test.is_zero() && !self.prepare.is_zero() && self.memory_bytes > 0,
            "invalid image limits"
        );
        Ok(())
    }
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            prepare: Duration::from_secs(120),
            test: Duration::from_secs(30),
            memory_bytes: 1024 * 1024 * 1024,
        }
    }
}

struct Running(AsyncFd<OwnedFd>);
impl Drop for Running {
    fn drop(&mut self) {
        // A pidfd cannot be recycled to refer to an unrelated process.
        let _ = pidfd_send_signal(self.0.get_ref(), Signal::KILL);
    }
}

pub struct Image {
    pool: Pool,
    program: Snapshot,
    control: Arc<UnixStream>,
    promoter: Option<Promoter>,
    template: Template,
    timeout: Duration,
    /// Initial prelinks only. See flush_promotions for subsequent additions.
    pub linked: Vec<String>,
    pub timings: Vec<Timing>,
    inherited: Option<base::Bindings>,
    private: std::sync::Mutex<base::Private>,
}
/// The admitted test exhausted its budget. Distinct from image startup,
/// linking and compiler failures so an embedding harness can report the
/// same test outcome as an eager child.
#[derive(Debug)]
pub struct TestTimeout {
    entry: String,
    budget: Duration,
}

impl std::fmt::Display for TestTimeout {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "test {} timed out after {:?}", self.entry, self.budget)
    }
}
impl std::error::Error for TestTimeout {}

/// A deliberate abort reported by an isolated guest. The payload is
/// opaque to Jitter. A crash without this report is a worker error.
#[derive(Debug)]
pub struct TestAbort(pub u64);

impl std::fmt::Display for TestAbort {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        use std::os::unix::process::ExitStatusExt;
        std::process::ExitStatus::from_raw(libc::SIGABRT).fmt(f)
    }
}
impl std::error::Error for TestAbort {}

#[derive(Debug, serde::Serialize)]
pub struct TestRun {
    pub value: u64,
    /// Bodies linked privately on this path, beyond the shared image.
    pub materialized: Vec<String>,
    pub timings: Vec<Timing>,
    pub queue_ns: u64,
    pub elapsed_ns: u64,
}
enum Operation<'a> {
    Prelink,
    Test(&'a Image),
    Promote(&'a str, &'a Bytes),
}
impl Pool {
    /// Use the matching jitter executable, which implements --image-worker.
    pub fn new(client: Client, executable: impl Into<PathBuf>, jobs: usize) -> Result<Self> {
        ensure!(
            (1..=Semaphore::MAX_PERMITS).contains(&jobs),
            "invalid test concurrency"
        );
        Ok(Self {
            client,
            executable: executable.into(),
            slots: Arc::new(Semaphore::new(jobs)),
            promote: true,
        })
    }

    /// Default on. Disable to keep the initial image fixed across tests.
    pub fn with_promotion(mut self, enabled: bool) -> Self {
        self.promote = enabled;
        self
    }

    /// Link the named bodies once, leaving all other symbols lazy. Building
    /// another image never retargets calls in an existing snapshot.
    pub async fn prepare(
        &self,
        program: impl Into<Snapshot>,
        roots: &[String],
        limits: Limits,
    ) -> Result<Arc<Image>> {
        self.prepare_with(program.into(), roots, &limits, None)
            .await
    }

    async fn prepare_with(
        &self,
        program: Snapshot,
        roots: &[String],
        limits: &Limits,
        factory: Option<Arc<Factory>>,
    ) -> Result<Arc<Image>> {
        limits.validate()?;
        let (template, control, linked, timings) = timeout(limits.prepare, async {
            let gates = program.check_initializers().await?;
            for name in roots {
                program.get(name).await?;
            }
            let (template, mut control) = match factory {
                Some(factory) => factory.fork(roots).await?,
                None => {
                    let (worker, socket) = Process::start(
                        self,
                        Init {
                            factory: false,
                            roots: roots.to_vec(),
                            timed: self.client.timings.is_some(),
                            memory_bytes: limits.memory_bytes,
                        },
                    )
                    .await?;
                    (Template::Direct(worker), socket)
                }
            };
            // Prebind only over-aligned tables. All table bytes and
            // offsets follow the first import, including during promotion.
            wire::write(&mut control, &(program.zeroed(), gates)).await?;
            let (_, linked, timings) = self
                .serve(&program, &mut control, Operation::Prelink)
                .await?;
            Ok::<_, anyhow::Error>((template, control, linked, timings))
        })
        .await
        .context("image preparation timed out")??;
        let control = Arc::new(control);
        let promoter = self.promote.then(|| {
            Promoter::start(
                self.clone(),
                program.clone(),
                control.clone(),
                limits.prepare,
            )
        });
        Ok(Arc::new(Image {
            promoter,
            pool: self.clone(),
            program,
            control,
            template,
            timeout: limits.test,
            linked,
            timings,
            inherited: None,
            private: Default::default(),
        }))
    }

    async fn serve(
        &self,
        program: &Snapshot,
        socket: &mut UnixStream,
        op: Operation<'_>,
    ) -> Result<(wire::Outcome, Vec<String>, Vec<Timing>)> {
        let mut pending = None;
        let log = self.client.timings.as_ref().map(|_| Timings::default());
        let client = match &log {
            Some(t) => self.client.with_timings(t.clone()),
            None => self.client.clone(),
        };
        loop {
            match wire::read(socket)
                .await
                .context("worker stopped before returning a result")?
            {
                Event::Data(name) => {
                    let data = program
                        .initialized()
                        .get(&name)
                        .context("unknown image data")?;
                    let bytes = data.bytes()?;
                    wire::write(socket, &(bytes.len(), data.align, &data.functions)).await?;
                    socket.write_all(bytes).await?;
                }
                Event::Need(name) => {
                    let private = match op {
                        Operation::Test(image)
                            if image.inherited.is_some()
                                && image.promoter.as_ref().is_none_or(|p| !p.accepts(&name)) =>
                        {
                            Some(&image.private)
                        }
                        _ => None,
                    };
                    let result = async {
                        if let Some(cache) = private
                            && let Some(bytes) = cache.lock().unwrap().get(&name)
                        {
                            return Ok((bytes, vec![]));
                        }
                        let bytes = match op {
                            Operation::Promote(expected, bytes) => {
                                // This exact object was admitted before its private link.
                                ensure!(expected == name, "unexpected promotion dependency");
                                return Ok((bytes.clone(), vec![]));
                            }
                            _ => {
                                client
                                    .request(program.get(&name).await?, Priority::Demand)
                                    .await?
                            }
                        };
                        ensure!(bytes.len() <= wire::MAX, "object exceeds transport limit");
                        let imports = program
                            .check_imports(
                                &bytes,
                                matches!(op, Operation::Test(image) if private.is_none() && image.inherited.is_some()),
                            )
                            .await?;
                        if let Some(cache) = private {
                            cache.lock().unwrap().remember(&name, &bytes);
                        }
                        Ok::<_, anyhow::Error>((bytes, imports))
                    }
                    .await;
                    let stage = log.as_ref().and_then(|t| t.take().pop());
                    let ((bytes, imports), error) = match result {
                        Ok(b) => (b, None),
                        Err(e) => (Default::default(), Some(e.to_string())),
                    };
                    wire::write(
                        socket,
                        &Header {
                            size: bytes.len(),
                            stage,
                            error,
                        },
                    )
                    .await?;
                    socket.write_all(&bytes).await?;
                    if matches!(op, Operation::Test(image) if image.promoter.is_some())
                        && !bytes.is_empty()
                    {
                        ensure!(pending.is_none(), "overlapping lazy materializations");
                        pending = Some((name, bytes, imports));
                    }
                }
                Event::Ready => {
                    let Operation::Test(image) = op else {
                        bail!("unexpected ready notification")
                    };
                    let (name, bytes, imports) =
                        pending.take().context("ready without a matching object")?;
                    let promoter = image
                        .promoter
                        .as_ref()
                        .context("unexpected ready notification")?;
                    if promoter.accepts(&name) {
                        promoter.ready(name, bytes, imports).await?;
                    }
                }
                Event::Done {
                    value,
                    loaded,
                    mut events,
                } => {
                    for row in &mut events {
                        row.origin = match op {
                            Operation::Prelink => Origin::Prelink,
                            Operation::Promote(..) => Origin::Promotion,
                            Operation::Test(_) => Origin::Lazy,
                        };
                    }
                    if let Some(t) = &self.client.timings {
                        t.append(&events);
                    }
                    let value = value.map_err(anyhow::Error::msg)?;
                    ensure!(
                        matches!(op, Operation::Test(_))
                            || matches!(value, wire::Outcome::Return(_)),
                        "abort outside a test"
                    );
                    return Ok((value, loaded, events));
                }
            }
        }
    }
}

impl Image {
    /// Barrier for completed requests. Later forks inherit all reported links.
    pub async fn flush_promotions(&self) -> Result<Promotions> {
        match &self.promoter {
            Some(p) => p.flush().await,
            None => Ok(Promotions::default()),
        }
    }
    /// Wait for earlier links without cloning the entire link history.
    pub async fn promotion_barrier(&self) -> Result<()> {
        if let Some(p) = &self.promoter {
            p.barrier().await?;
        }
        Ok(())
    }

    /// Cancel and join the promoter before returning the snapshot to
    /// an incremental publisher. Drop alone only requests cancellation.
    pub async fn retire(mut self) -> Result<()> {
        if let Some(p) = &mut self.promoter {
            p.stop().await?;
        }
        Ok(())
    }

    /// A failed template or stopped promoter must be retired before reuse.
    pub fn is_live(&self) -> bool {
        self.template.live() && self.promoter.as_ref().is_none_or(|p| !p.stopped())
    }
    pub fn pid(&self) -> u32 {
        self.template.pid()
    }
    pub async fn run(&self, entry: &str, arg: u64) -> Result<TestRun> {
        self.run_with_timeout(entry, arg, self.timeout).await
    }
    /// Dropping this future closes the admission channel or kills the current
    /// child. The template and other tests remain usable after a guest crash.
    pub async fn run_with_timeout(
        &self,
        entry: &str,
        arg: u64,
        budget: Duration,
    ) -> Result<TestRun> {
        ensure!(!budget.is_zero(), "invalid timeout");
        let queued = Instant::now();
        let _slot = self.pool.slots.acquire().await?;
        let queue_ns = queued.elapsed().as_nanos() as u64;
        let start = Instant::now();
        let result = timeout(budget, async {
            self.program.get(entry).await?;
            let (socket, peer) = Socket::pair()?;
            socket.set_nonblocking(true)?;
            let mut io = UnixStream::from_std(socket)?;
            self.control
                .async_io(Interest::WRITABLE, || {
                    wire::pass(&*self.control, &peer, wire::FORK)
                })
                .await
                .context("image process unavailable")?;
            drop(peer);
            // Until the pidfd is held the child can only wait for a call.
            let (tag, fd) = io
                .async_io(Interest::READABLE, || wire::receive(&io))
                .await
                .context("fork failed")?;
            ensure!(tag == wire::PID, "expected child pidfd");
            // SAFETY: AsyncFd exclusively owns this stable pidfd until deregistration.
            let child = Running(unsafe { AsyncFd::register(fd)? });
            wire::write(
                &mut io,
                &Call {
                    entry: entry.into(),
                    arg,
                    promote: self.promoter.is_some(),
                },
            )
            .await?;
            let (value, materialized, timings) = self
                .pool
                .serve(&self.program, &mut io, Operation::Test(self))
                .await?;
            let _exit = child.0.readable().await?;
            let value = match value {
                wire::Outcome::Return(n) => n,
                wire::Outcome::Abort(payload) => return Err(TestAbort(payload).into()),
            };
            Ok(TestRun {
                value,
                materialized,
                timings,
                queue_ns,
                elapsed_ns: start.elapsed().as_nanos() as u64,
            })
        })
        .await;
        match result {
            Ok(run) => run,
            Err(_) => Err(TestTimeout {
                entry: entry.into(),
                budget,
            }
            .into()),
        }
    }
}

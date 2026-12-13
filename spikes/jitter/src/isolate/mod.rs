//! Shared ORC images pinned to immutable snapshots with one disposable Linux process per test.
//! This confines crashes and mutable state. All inputs must still be trusted.
mod cache;
pub use cache::ImageCache;
mod promotion;
use promotion::Promoter;
pub use promotion::Promotions;
mod wire;
mod worker;
use crate::{Bytes, Client, Origin, Priority, Program, Timing, Timings};
use anyhow::{Context, Result, bail, ensure};
use rustix::process::{Signal, pidfd_send_signal};
use std::{
    os::{fd::OwnedFd, unix::net::UnixStream as Socket},
    path::PathBuf,
    process::{Child, Command, Stdio},
    sync::{Arc, Mutex},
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
    /// RLIMIT_AS on the template and each child, including LLVM mappings.
    pub memory_bytes: u64,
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

struct Template(Mutex<Child>);
impl Drop for Template {
    fn drop(&mut self) {
        let child = self.0.get_mut().unwrap_or_else(|e| e.into_inner());
        let _ = child.kill();
        let _ = child.wait();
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
    program: Program,
    control: Arc<UnixStream>,
    promoter: Option<Promoter>,
    template: Template,
    timeout: Duration,
    /// Initial prelinks only. See flush_promotions for subsequent additions.
    pub linked: Vec<String>,
    pub timings: Vec<Timing>,
}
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
    Test(Option<&'a Promoter>),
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
        program: Program,
        roots: &[String],
        limits: Limits,
    ) -> Result<Arc<Image>> {
        ensure!(
            !limits.test.is_zero() && !limits.prepare.is_zero() && limits.memory_bytes > 0,
            "invalid image limits"
        );
        for name in roots {
            program.get(name)?;
        }
        let init = Init {
            roots: roots.to_vec(),
            timed: self.client.timings.is_some(),
            memory_bytes: limits.memory_bytes,
        };
        let (socket, peer) = Socket::pair()?;
        socket.set_nonblocking(true)?;
        let mut control = UnixStream::from_std(socket)?;
        let template = Template(Mutex::new(
            Command::new(&self.executable)
                .arg("--image-worker")
                .stdin(Stdio::from(OwnedFd::from(peer)))
                .stdout(Stdio::null())
                .spawn()
                .context("starting Jitter image")?,
        ));
        let (_, linked, timings) = timeout(limits.prepare, async {
            wire::write(&mut control, &init).await?;
            self.serve(&program, &mut control, Operation::Prelink).await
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
        }))
    }

    async fn serve(
        &self,
        program: &Program,
        socket: &mut UnixStream,
        op: Operation<'_>,
    ) -> Result<(u64, Vec<String>, Vec<Timing>)> {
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
                Event::Declared(names) => {
                    let found: Vec<_> = names.iter().map(|n| program.contains(n)).collect();
                    wire::write(socket, &found).await?;
                }
                Event::Need(name) => {
                    let f = program.get(&name)?;
                    let result = match op {
                        Operation::Promote(expected, bytes) => {
                            ensure!(expected == name, "unexpected promotion dependency");
                            Ok(bytes.clone())
                        }
                        _ => client.request(f, Priority::Demand).await,
                    };
                    let stage = log.as_ref().and_then(|t| t.take().pop());
                    let (bytes, error) = match result {
                        Ok(b) if b.len() <= wire::MAX => (b, None),
                        Ok(_) => (
                            Default::default(),
                            Some("object exceeds transport limit".to_string()),
                        ),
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
                    if matches!(op, Operation::Test(Some(_))) && !bytes.is_empty() {
                        ensure!(pending.is_none(), "overlapping lazy materializations");
                        pending = Some((name, bytes));
                    }
                }
                Event::Ready => {
                    let Operation::Test(Some(promoter)) = op else {
                        bail!("unexpected ready notification")
                    };
                    let (name, bytes) =
                        pending.take().context("ready without a matching object")?;
                    promoter.ready(name, bytes).await?;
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
                    return Ok((value.map_err(anyhow::Error::msg)?, loaded, events));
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
    fn is_live(&self) -> bool {
        matches!(self.template.0.lock().unwrap().try_wait(), Ok(None))
            && self.promoter.as_ref().is_none_or(|p| !p.stopped())
    }
    pub fn pid(&self) -> u32 {
        self.template.0.lock().unwrap().id()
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
        self.program.get(entry)?;
        ensure!(!budget.is_zero(), "invalid timeout");
        let queued = Instant::now();
        let _slot = self.pool.slots.acquire().await?;
        let queue_ns = queued.elapsed().as_nanos() as u64;
        let start = Instant::now();
        let result = timeout(budget, async {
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
                .serve(
                    &self.program,
                    &mut io,
                    Operation::Test(self.promoter.as_ref()),
                )
                .await?;
            let _exit = child.0.readable().await?;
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
            Err(_) => bail!("test {entry} timed out after {budget:?}"),
        }
    }
}

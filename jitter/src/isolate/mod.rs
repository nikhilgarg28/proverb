//! Runs functions of an immutable program, each in a process of its own.
//! That confines crashes and state. The program must still be trusted.
//!
//! A run starts before its functions are compiled. Where it calls one that
//! has no address yet, it waits while the compiler links it into memory that
//! all runs share, so each body is compiled and linked once. The next image
//! of the same [`ImageFactory`] finds what was linked for this one.
mod factory;
use factory::Worker;
pub use factory::{ImageFactory, WorkerUse};
mod wire;
mod worker;
use crate::link::{Import, Object};
use crate::space::{Body, Slots};
use crate::{Client, Function, Origin, Priority, Snapshot, Timing, Timings};
use anyhow::{Context, Result, ensure};
use rustix::process::{Signal, pidfd_send_signal};
use std::{
    collections::HashMap,
    os::{
        fd::{AsFd, OwnedFd},
        unix::net::UnixStream as Socket,
    },
    path::PathBuf,
    sync::{
        Arc, Mutex,
        atomic::{AtomicU64, Ordering},
    },
    time::{Duration, Instant},
};
use tokio::{
    io::{Interest, unix::AsyncFd},
    net::UnixStream,
    sync::Semaphore,
    time::timeout,
};
use wire::Event;
#[doc(hidden)]
pub use worker::worker_main;

/// Clones and all images built through this pool share the same concurrency limit.
#[derive(Clone)]
pub struct Pool {
    client: Client,
    executable: PathBuf,
    slots: Arc<Semaphore>,
}

#[derive(Clone, Debug)]
pub struct Limits {
    pub prepare: Duration,
    /// Includes forking, compiling and linking. Excludes waiting for a slot.
    pub test: Duration,
    /// Address space the worker and each run may map beyond what the
    /// process starts with (RLIMIT_AS).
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

/// How many bodies of an image were linked for it, and how many it took
/// over from an earlier one.
#[derive(Debug, Default)]
pub struct Links {
    pub linked: AtomicU64,
    pub taken_over: AtomicU64,
}

pub struct Image {
    pool: Pool,
    worker: Arc<Worker>,
    program: Snapshot,
    slots: Slots,
    /// Where the storage is that some body of this image reads.
    data: Mutex<HashMap<String, u64>>,
    timeout: Duration,
    pub links: Links,
    /// The times of the roots.
    pub timings: Vec<Timing>,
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
    /// The functions that got their address in this image for this run.
    pub materialized: Vec<String>,
    pub timings: Vec<Timing>,
    pub queue_ns: u64,
    pub elapsed_ns: u64,
}

/// What one run, or the preparation of an image, made the compiler do.
struct Work {
    origin: Origin,
    materialized: Vec<String>,
    log: Option<Timings>,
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
        })
    }

    /// Prepare a program to run on a worker of its own. The bodies of
    /// `roots` are linked at once, all others when a run calls them.
    pub async fn prepare(
        &self,
        program: impl Into<Snapshot>,
        roots: &[String],
        limits: Limits,
    ) -> Result<Arc<Image>> {
        limits.validate()?;
        let prepare = async {
            let worker = Arc::new(Worker::start(self, &limits).await?);
            let image = Image::new(self.clone(), worker, program.into(), roots, &limits);
            image.await.map(Arc::new)
        };
        (timeout(limits.prepare, prepare).await).context("image preparation timed out")?
    }
}

impl Image {
    async fn new(
        pool: Pool,
        worker: Arc<Worker>,
        program: Snapshot,
        roots: &[String],
        limits: &Limits,
    ) -> Result<Self> {
        program.check_storage().await?;
        let mut image = Self {
            pool,
            worker,
            program,
            slots: Slots::new()?,
            data: Mutex::default(),
            timeout: limits.test,
            links: Links::default(),
            timings: vec![],
        };
        let mut work = image.work(Origin::Prelink);
        for name in roots {
            let number = image.worker.space.number(name)?;
            image.demand(number, &mut work).await?;
        }
        image.timings = image.timed(&work);
        Ok(image)
    }

    /// Whether it can still run something.
    pub fn is_live(&self) -> bool {
        self.worker.live()
    }

    /// The process that forks the runs.
    pub fn pid(&self) -> u32 {
        self.worker.pid()
    }

    fn work(&self, origin: Origin) -> Work {
        Work {
            origin,
            materialized: vec![],
            log: (self.pool.client.timings.as_ref()).map(|_| Timings::default()),
        }
    }

    fn timed(&self, work: &Work) -> Vec<Timing> {
        let rows = work.log.as_ref().map(Timings::take).unwrap_or_default();
        if let Some(log) = &self.pool.client.timings {
            log.append(&rows);
        }
        rows
    }

    /// The address of a function's body, compiled and linked if need be.
    async fn demand(&self, number: u32, work: &mut Work) -> Result<u64> {
        let space = &self.worker.space;
        let at = self.slots.get(number);
        if at != 0 && at != space.missing() {
            return Ok(at);
        }
        let name = space.name(number).context("unknown function number")?;
        let f = self.program.get(&name).await?;
        let trace = (work.log.as_ref()).map(|log| log.start(&name, work.origin));
        let result = self.link(number, &f, &trace).await;
        if let Some(probe) = trace {
            probe.finish(result.as_ref().err().map(|e| format!("{e:#}")));
        }
        let (body, first) = result?;
        if first {
            work.materialized.push(name.to_string());
        }
        self.take_over(&body.calls).await?;
        Ok(body.address)
    }

    /// Returns whether the function had no address before, so that nothing
    /// else gave it one meanwhile.
    async fn link(
        &self,
        number: u32,
        f: &Function,
        trace: &crate::timing::Trace,
    ) -> Result<(Arc<Body>, bool)> {
        let (space, build) = (&self.worker.space, &self.pool.client.build);
        if let Some(body) = space.find(build, f, number, |name| self.address(name).ok()) {
            let first = self.publish(number, &body).await?;
            (self.links.taken_over).fetch_add(first.into(), Ordering::Relaxed);
            return Ok((body, first));
        }
        let bytes = (self.pool.client)
            .fetch(f.clone(), Priority::Demand, trace.clone())
            .await?;
        if let Some(probe) = trace {
            probe.object();
        }
        let object = Object::parse(&bytes, &f.body())?;
        let (body, new) = space.link(build, f, number, &object, |name| self.address(name))?;
        let first = self.publish(number, &body).await?;
        (self.links.linked).fetch_add(new.into(), Ordering::Relaxed);
        Ok((body, first))
    }

    /// Let runs call a linked body. The functions that it calls have to be in
    /// the program, as a run could reach any of them, and ask for their
    /// address until they have one. Returns whether the body is the first
    /// that this function has in this image.
    async fn publish(&self, number: u32, body: &Body) -> Result<bool> {
        let space = &self.worker.space;
        let new = (body.calls.iter().copied()).filter(|&callee| self.slots.get(callee) == 0);
        let names = (new.clone().map(|callee| space.name(callee)))
            .collect::<Option<Vec<_>>>()
            .context("unknown function number")?;
        let names = names.iter().map(|name| &**name).collect::<Vec<_>>();
        self.program.check_functions(&names).await?;
        for callee in new {
            self.slots.expect(callee, space.missing());
        }
        let before = self.slots.publish(number, body.address);
        Ok(before == 0 || before == space.missing())
    }

    /// Give functions their address that an earlier image left, and in turn
    /// those that they call, so that a run need not ask for each.
    async fn take_over(&self, functions: &[u32]) -> Result<()> {
        const MOST: usize = 256;
        let (space, build) = (&self.worker.space, &self.pool.client.build);
        let mut open = functions.to_vec();
        let mut count = 0;
        while let Some(number) = open.pop()
            && count < MOST
        {
            if self.slots.get(number) != space.missing() {
                continue;
            }
            let name = space.name(number).context("unknown function number")?;
            let Some(f) = self.program.retained(&name) else {
                continue;
            };
            if let Some(body) = space.find(build, &f, number, |name| self.address(name).ok()) {
                let first = self.publish(number, &body).await?;
                (self.links.taken_over).fetch_add(first.into(), Ordering::Relaxed);
                open.extend(&body.calls);
                count += 1;
            }
        }
        Ok(())
    }

    /// Where storage of this image is. It is placed when a body reads it.
    fn address(&self, name: &str) -> Result<u64> {
        let mut data = self.data.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(&address) = data.get(name) {
            return Ok(address);
        }
        let space = &self.worker.space;
        let address = match self.program.initialized().get(name) {
            Some(init) => {
                let address = space.table(name, init.align, init.bytes()?, &init.functions)?;
                for (_, function) in &init.functions {
                    self.slots.expect(space.number(function)?, space.missing());
                }
                address
            }
            None => {
                let zeroed = self.program.zeroed().iter().find(|d| d.name == name);
                let zeroed = zeroed.with_context(|| format!("undeclared image data {name}"))?;
                space.zeroed(name, zeroed.bytes, zeroed.align)?
            }
        };
        data.insert(name.to_owned(), address);
        Ok(address)
    }

    pub async fn run(&self, entry: &str, arg: u64) -> Result<TestRun> {
        self.run_with_timeout(entry, arg, self.timeout).await
    }

    /// Dropping this future kills the process of the run. Other runs go on,
    /// also after one crashed.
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
        let mut work = self.work(Origin::Lazy);
        let result = timeout(budget, self.fork(entry, arg, &mut work)).await;
        let timings = self.timed(&work);
        let Ok(result) = result else {
            return Err(TestTimeout {
                entry: entry.into(),
                budget,
            }
            .into());
        };
        Ok(TestRun {
            value: result?,
            materialized: work.materialized,
            timings,
            queue_ns,
            elapsed_ns: start.elapsed().as_nanos() as u64,
        })
    }

    async fn fork(&self, entry: &str, arg: u64, work: &mut Work) -> Result<u64> {
        let address = (self.demand(self.worker.space.number(entry)?, work)).await?;
        let (socket, peer) = Socket::pair()?;
        socket.set_nonblocking(true)?;
        let mut io = UnixStream::from_std(socket)?;
        let control = &self.worker.control;
        let fds = [peer.as_fd(), self.slots.fd().as_fd()];
        control
            .async_io(Interest::WRITABLE, || wire::pass(control, &fds, wire::FORK))
            .await
            .context("the worker stopped")?;
        drop(peer);
        // Until the pidfd is here the process can only wait for its call.
        let [pid] = io
            .async_io(Interest::READABLE, || wire::receive(&io, wire::PID))
            .await
            .context("fork failed")?;
        // SAFETY: AsyncFd exclusively owns this stable pidfd until deregistration.
        let process = Running(unsafe { AsyncFd::register(pid)? });
        wire::write(&mut io, &[address, arg]).await?;
        loop {
            let event =
                (wire::read(&mut io).await).context("worker stopped before returning a result")?;
            let value = match Event::read(event)? {
                Event::Need(function) => {
                    let address = self.demand(function, work).await?;
                    wire::write(&mut io, &[address]).await?;
                    continue;
                }
                Event::Return(value) => Ok(value),
                Event::Abort(payload) => Err(TestAbort(payload).into()),
            };
            let _exit = process.0.readable().await?;
            return value;
        }
    }
}

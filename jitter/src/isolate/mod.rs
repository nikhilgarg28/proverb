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
mod linker;
pub use crate::space::offers;
use linker::Linker;
pub use linker::Links;
#[cfg(target_arch = "aarch64")]
mod own;
#[cfg_attr(target_os = "linux", path = "process/linux.rs")]
#[cfg_attr(target_os = "macos", path = "process/macos.rs")]
mod process;
mod threads;
mod whole;
pub use whole::{Changes, Linked, Whole};
mod wire;
mod worker;
use crate::space::{Body, Slots};
use crate::{Client, Origin, Snapshot, Timing, Timings};
use anyhow::{Context, Result};
#[cfg(target_arch = "aarch64")]
pub(crate) use own::find_slot;
use process::Running;
use std::{
    io,
    os::fd::AsFd,
    sync::Arc,
    time::{Duration, Instant},
};
use wire::{Event, Socket};
#[cfg(target_arch = "x86_64")]
pub(crate) use worker::find;
#[doc(hidden)]
pub use worker::worker_main;

pub struct Image {
    linker: Linker,
    slots: Slots,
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
    pub elapsed_ns: u64,
}

/// What one run, or the preparation of an image, made the compiler do.
struct Work {
    origin: Origin,
    materialized: Vec<String>,
    log: Option<Timings>,
}

impl Image {
    fn new(
        client: Client,
        worker: Arc<Worker>,
        program: Snapshot,
        roots: &[String],
    ) -> Result<Self> {
        program.check_storage()?;
        let mut image = Self {
            linker: Linker::new(client, worker, program, false),
            slots: Slots::new()?,
            links: Links::default(),
            timings: vec![],
        };
        let mut work = image.work(Origin::Prelink);
        for name in roots {
            image.demand(image.linker.worker.space.number(name)?, &mut work)?;
        }
        image.timings = image.timed(&work);
        Ok(image)
    }

    /// Whether it can still run something.
    pub fn is_live(&self) -> bool {
        self.linker.worker.live()
    }

    /// The process that forks the runs.
    pub fn pid(&self) -> u32 {
        self.linker.worker.pid()
    }

    fn work(&self, origin: Origin) -> Work {
        Work {
            origin,
            materialized: vec![],
            log: (self.linker.client.timings.as_ref()).map(|_| Timings::default()),
        }
    }

    fn timed(&self, work: &Work) -> Vec<Timing> {
        let rows = work.log.as_ref().map(Timings::take).unwrap_or_default();
        if let Some(log) = &self.linker.client.timings {
            log.append(&rows);
        }
        rows
    }

    /// The address of a function's body, compiled and linked if need be.
    fn demand(&self, number: u32, work: &mut Work) -> Result<u64> {
        let space = &self.linker.worker.space;
        let at = self.slots.get(number);
        if at != 0 && at != space.missing() {
            return Ok(at);
        }
        let name = space.name(number).context("unknown function number")?;
        let f = self.linker.program.get(&name)?;
        let trace = (work.log.as_ref()).map(|log| log.start(&name, work.origin));
        let result = self.linker.link(number, &f, &trace);
        if let Some(probe) = trace {
            probe.finish(result.as_ref().err().map(|e| format!("{e:#}")));
        }
        let (body, new) = result?;
        if self.publish(number, &body, new)? {
            work.materialized.push(name.to_string());
        }
        self.take_over(&body.calls)?;
        Ok(body.address)
    }

    /// Let runs call a linked body. The functions that it calls have to be in
    /// the program, as a run could reach any of them, and ask for their
    /// address until they have one. Returns whether the function had no
    /// address before, so that nothing else gave it one meanwhile.
    fn publish(&self, number: u32, body: &Body, new: bool) -> Result<bool> {
        let space = &self.linker.worker.space;
        for &callee in &body.calls {
            if self.slots.get(callee) == 0 {
                let name = space.name(callee).context("unknown function number")?;
                self.linker.program.check_function(&name)?;
                self.slots.expect(callee, space.missing());
            }
        }
        let before = self.slots.publish(number, body.address);
        let first = before == 0 || before == space.missing();
        if first || new {
            self.links.add(new);
        }
        Ok(first)
    }

    /// Give functions their address that an earlier image left, and in turn
    /// those that they call, so that a run need not ask for each.
    fn take_over(&self, functions: &[u32]) -> Result<()> {
        const MOST: usize = 256;
        let space = &self.linker.worker.space;
        let mut open = functions.to_vec();
        let mut count = 0;
        while let Some(number) = open.pop()
            && count < MOST
        {
            if self.slots.get(number) != space.missing() {
                continue;
            }
            let name = space.name(number).context("unknown function number")?;
            let Some(f) = self.linker.program.retained(&name) else {
                continue;
            };
            if let Some(body) = self.linker.find(number, self.linker.client.key(&f)) {
                self.publish(number, &body, false)?;
                open.extend(&body.calls);
                count += 1;
            }
        }
        Ok(())
    }

    /// Call a function in a process of its own, on whose behalf this thread
    /// compiles what it needs. It writes its errors where this process does.
    /// The time for all that is limited. Runs of other threads go on, also
    /// after one crashed.
    pub fn run(&self, entry: &str, arg: u64, budget: Duration) -> Result<TestRun> {
        let start = Instant::now();
        let mut work = self.work(Origin::Lazy);
        let result = self.fork(entry, arg, start + budget, &mut work);
        let timings = self.timed(&work);
        let Some(value) = result? else {
            return Err(TestTimeout {
                entry: entry.into(),
                budget,
            }
            .into());
        };
        Ok(TestRun {
            value,
            materialized: work.materialized,
            timings,
            elapsed_ns: start.elapsed().as_nanos() as u64,
        })
    }

    /// Nothing if it is not done in time.
    fn fork(
        &self,
        entry: &str,
        arg: u64,
        deadline: Instant,
        work: &mut Work,
    ) -> Result<Option<u64>> {
        // What took too long to compile is late however soon the rest is done.
        let mut demand = |function| -> Result<Option<u64>> {
            let address = self.demand(function, work)?;
            Ok((Instant::now() < deadline).then_some(address))
        };
        let Some(address) = demand(self.linker.worker.space.number(entry)?)? else {
            return Ok(None);
        };
        let (socket, peer) = Socket::pair()?;
        let worker = &self.linker.worker.socket;
        let errors = io::stderr();
        let fds = [peer.as_fd(), self.slots.fd().as_fd(), errors.as_fd()];
        let sent = worker.send(&[address, arg], &fds);
        sent.context("the worker stopped")?;
        // macOS can lose a connection that is closed here before it arrived. So
        // the worker says that it did, or ends, which this end does not notice
        // as long as the other one is open here too.
        #[cfg(target_os = "macos")]
        {
            while !socket.wait(Instant::now() + Duration::from_millis(100))? {
                anyhow::ensure!(self.is_live(), "the worker stopped");
            }
            socket.recv::<0, 0>()?;
        }
        drop(peer);
        // A process that this one could not end must not go on.
        let (_, [running]) = socket.recv::<1, 1>().context("fork failed")?;
        let _process = Running::from(running);
        while socket.wait(deadline)? {
            let (event, []) = socket
                .recv()
                .context("worker stopped before returning a result")?;
            match Event::read(event)? {
                Event::Need(function) => match demand(function)? {
                    Some(address) => socket.send(&[address], &[])?,
                    None => return Ok(None),
                },
                Event::Return(value) => return Ok(Some(value)),
                Event::Abort(payload) => return Err(TestAbort(payload).into()),
            }
        }
        Ok(None)
    }
}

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
use crate::link::Object;
use crate::space::{Body, Slots};
use crate::{Client, Function, Origin, Snapshot, Timing, Timings};
use anyhow::{Context, Result};
use rustix::process::{Signal, pidfd_send_signal};
use std::{
    collections::HashMap,
    io,
    os::fd::{AsFd, OwnedFd},
    sync::{
        Arc, Mutex,
        atomic::{AtomicU64, Ordering},
    },
    time::{Duration, Instant},
};
use wire::{Event, Socket};
#[doc(hidden)]
pub use worker::worker_main;

/// The process of a run, by a descriptor that never means another one.
struct Running(OwnedFd);

impl Drop for Running {
    fn drop(&mut self) {
        // It has nothing left to do, or is to stop.
        let _ = pidfd_send_signal(&self.0, Signal::KILL);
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
    client: Client,
    worker: Arc<Worker>,
    program: Snapshot,
    slots: Slots,
    /// Where the storage is that some body of this image reads.
    data: Mutex<HashMap<String, u64>>,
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
            client,
            worker,
            program,
            slots: Slots::new()?,
            data: Mutex::default(),
            links: Links::default(),
            timings: vec![],
        };
        let mut work = image.work(Origin::Prelink);
        for name in roots {
            image.demand(image.worker.space.number(name)?, &mut work)?;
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
            log: (self.client.timings.as_ref()).map(|_| Timings::default()),
        }
    }

    fn timed(&self, work: &Work) -> Vec<Timing> {
        let rows = work.log.as_ref().map(Timings::take).unwrap_or_default();
        if let Some(log) = &self.client.timings {
            log.append(&rows);
        }
        rows
    }

    /// The address of a function's body, compiled and linked if need be.
    fn demand(&self, number: u32, work: &mut Work) -> Result<u64> {
        let space = &self.worker.space;
        let at = self.slots.get(number);
        if at != 0 && at != space.missing() {
            return Ok(at);
        }
        let name = space.name(number).context("unknown function number")?;
        let f = self.program.get(&name)?;
        let trace = (work.log.as_ref()).map(|log| log.start(&name, work.origin));
        let result = self.link(number, &f, &trace);
        if let Some(probe) = trace {
            probe.finish(result.as_ref().err().map(|e| format!("{e:#}")));
        }
        let (body, first) = result?;
        if first {
            work.materialized.push(name.to_string());
        }
        self.take_over(&body.calls)?;
        Ok(body.address)
    }

    /// Returns whether the function had no address before, so that nothing
    /// else gave it one meanwhile.
    fn link(
        &self,
        number: u32,
        f: &Function,
        trace: &crate::timing::Trace,
    ) -> Result<(Arc<Body>, bool)> {
        let (space, client) = (&self.worker.space, &self.client);
        let key = client.key(f);
        if let Some(body) = space.find(number, key, |name| self.address(name).ok()) {
            let first = self.publish(number, &body)?;
            (self.links.taken_over).fetch_add(first.into(), Ordering::Relaxed);
            return Ok((body, first));
        }
        let made = client.object(f, key, trace)?;
        if let Some(probe) = trace {
            probe.object();
        }
        let object = Object::parse(&made.bytes, &f.body())?;
        let (body, new) = space.link(number, key, &object, |name| self.address(name))?;
        let first = self.publish(number, &body)?;
        (self.links.linked).fetch_add(new.into(), Ordering::Relaxed);
        Ok((body, first))
    }

    /// Let runs call a linked body. The functions that it calls have to be in
    /// the program, as a run could reach any of them, and ask for their
    /// address until they have one. Returns whether the body is the first
    /// that this function has in this image.
    fn publish(&self, number: u32, body: &Body) -> Result<bool> {
        let space = &self.worker.space;
        for &callee in &body.calls {
            if self.slots.get(callee) == 0 {
                let name = space.name(callee).context("unknown function number")?;
                self.program.check_function(&name)?;
                self.slots.expect(callee, space.missing());
            }
        }
        let before = self.slots.publish(number, body.address);
        Ok(before == 0 || before == space.missing())
    }

    /// Give functions their address that an earlier image left, and in turn
    /// those that they call, so that a run need not ask for each.
    fn take_over(&self, functions: &[u32]) -> Result<()> {
        const MOST: usize = 256;
        let (space, client) = (&self.worker.space, &self.client);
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
            if let Some(body) = space.find(number, client.key(&f), |name| self.address(name).ok()) {
                let first = self.publish(number, &body)?;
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

    /// Call a function in a process of its own, on whose behalf this thread
    /// compiles what it needs. It writes its errors where this process does. The time for all that is limited. Runs of
    /// other threads go on, also after one crashed.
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
        let Some(address) = demand(self.worker.space.number(entry)?)? else {
            return Ok(None);
        };
        let (socket, peer) = Socket::pair()?;
        let worker = &self.worker.socket;
        let errors = io::stderr();
        let fds = [peer.as_fd(), self.slots.fd().as_fd(), errors.as_fd()];
        let sent = worker.send(&[address, arg], &fds);
        sent.context("the worker stopped")?;
        drop(peer);
        // A process that this one could not end must not go on.
        let (_, [pid]) = socket.recv::<1, 1>().context("fork failed")?;
        let _process = Running(pid);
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

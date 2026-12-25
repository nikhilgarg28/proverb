//! Links the functions of one program into the memory of a worker.
use super::Worker;
use crate::link::Object;
use crate::space::{Body, Placed};
use crate::{Client, Function, Key, Snapshot, timing::Trace};
use anyhow::{Context, Result, ensure};
use std::{
    collections::HashMap,
    sync::{
        Arc, Mutex,
        atomic::{AtomicU64, Ordering},
    },
};

/// How many bodies were linked for a program, and how many it took over
/// from what was linked before.
#[derive(Debug, Default)]
pub struct Links {
    pub linked: AtomicU64,
    pub taken_over: AtomicU64,
}

pub(super) struct Linker {
    pub client: Client,
    pub worker: Arc<Worker>,
    pub program: Snapshot,
    /// Whether it may call the C library.
    outside: bool,
    /// Where the storage is that some body of this program reads.
    data: Mutex<HashMap<String, Placed>>,
}

impl Linker {
    pub fn new(client: Client, worker: Arc<Worker>, program: Snapshot, outside: bool) -> Self {
        Self {
            client,
            worker,
            program,
            outside,
            data: Mutex::default(),
        }
    }

    /// The body of a function, compiled and linked if need be. Returns
    /// whether it was.
    pub fn link(&self, number: u32, f: &Function, trace: &Trace) -> Result<(Arc<Body>, bool)> {
        let (space, client) = (&self.worker.space, &self.client);
        let key = client.key(f);
        if let Some(body) = self.find(number, key) {
            return Ok((body, false));
        }
        let made = client.object(f, key, trace)?;
        if let Some(probe) = trace {
            probe.object();
        }
        let object = Object::parse(&made.bytes, &f.body())?;
        let (body, new) = space.link(number, key, &object, |name| self.place(name))?;
        self.admit(&body)?;
        Ok((body, new))
    }

    fn admit(&self, body: &Body) -> Result<()> {
        ensure!(
            self.outside || !body.outside,
            "a run of an image cannot call the C library"
        );
        Ok(())
    }

    /// The body of a function if it was linked before, with its storage
    /// where this program has it.
    pub fn find(&self, number: u32, key: Key) -> Option<Arc<Body>> {
        let place = |name: &str| self.place(name).ok();
        let body = self.worker.space.find(number, key, place);
        body.filter(|body| self.admit(body).is_ok())
    }

    /// Storage of this program. It gets its place when a body reads it.
    fn place(&self, name: &str) -> Result<Placed> {
        let mut data = self.data.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(placed) = data.get(name) {
            return Ok(placed.clone());
        }
        let space = &self.worker.space;
        let placed = match self.program.initializer(name)? {
            Some(init) => space.table(name, init.align, init.bytes()?, &init.functions)?,
            None => {
                let zeroed = self.program.zeroed().iter().find(|d| d.name == name);
                let zeroed = zeroed.with_context(|| format!("undeclared image data {name}"))?;
                Placed {
                    address: space.zeroed(name, zeroed.bytes, zeroed.align)?,
                    functions: Arc::default(),
                }
            }
        };
        data.insert(name.to_owned(), placed.clone());
        Ok(placed)
    }
}

impl Links {
    pub(super) fn add(&self, new: bool) {
        let counter = if new { &self.linked } else { &self.taken_over };
        counter.fetch_add(1, Ordering::Relaxed);
    }
}

//! Links the functions of one program into the memory of a worker.
use super::Worker;
use crate::link::{Import, Object};
use crate::space::{Body, Placed};
use crate::{Client, Function, Key, Snapshot, timing::Trace};
use anyhow::{Context, Result, ensure};
use std::{
    collections::{HashMap, HashSet},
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
    data: Mutex<HashMap<Arc<str>, Placed>>,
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
        // Another thread can link it at any time until this one makes it.
        let made = loop {
            if let Some(body) = self.find(number, key) {
                return Ok((body, false));
            }
            let needed = || self.find(number, key).is_none();
            if let Some(made) = client.object(f, key, trace, needed)? {
                break made;
            }
        };
        if let Some(probe) = trace {
            probe.object();
        }
        let object = Object::parse(&made.bytes, &f.body())?;
        for import in &object.imports {
            if let Import::Outside(name) = import {
                ensure!(self.program.offers(name), "no library has {name}");
            }
        }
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

    /// Storage of this program. It gets its place when a body reads it, and
    /// so does all that it leads to.
    pub fn place(&self, name: &str) -> Result<Placed> {
        let mut data = self.data.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(placed) = data.get(name) {
            return Ok(placed.clone());
        }
        let space = &self.worker.space;
        let mut new = vec![];
        let mut seen = HashSet::new();
        let mut open: Vec<Arc<str>> = vec![name.into()];
        while let Some(name) = open.pop() {
            if data.contains_key(&*name) || !seen.insert(name.clone()) {
                continue;
            }
            if let Some(init) = self.program.initializer(&name)? {
                open.extend(init.data.iter().map(|(_, name)| name.as_str().into()));
                new.push((name, init));
                continue;
            }
            let zeroed = self.program.zeroed().iter().find(|d| *d.name == *name);
            let zeroed = zeroed.with_context(|| format!("undeclared image data {name}"))?;
            let placed = Placed {
                address: space.zeroed(&name, zeroed.bytes, zeroed.align)?,
                functions: Arc::default(),
                reaches: Arc::new([name.clone()]),
            };
            data.insert(name, placed);
        }
        let placed = space.tables(&new, |name| data.get(name).cloned())?;
        data.extend(new.into_iter().map(|(name, _)| name).zip(placed));
        Ok(data[name].clone())
    }
}

impl Links {
    pub(super) fn add(&self, new: bool) {
        let counter = if new { &self.linked } else { &self.taken_over };
        counter.fetch_add(1, Ordering::Relaxed);
    }
}

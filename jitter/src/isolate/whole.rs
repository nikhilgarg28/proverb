//! A function together with all that it can reach, for a process that runs it
//! without the compiler.
use super::{ImageFactory, Links, Worker, linker::Linker, worker};
use crate::space::{map_lent, map_runtime, map_slots, write_slots};
use crate::{Client, Origin, Snapshot, Timings, arch, memory};
use anyhow::{Context, Result};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    os::fd::OwnedFd,
    path::PathBuf,
    sync::{Arc, Condvar, Mutex, MutexGuard},
    thread,
};

/// What such a process maps, and where the function starts. Nothing that the
/// compiler does later changes it.
#[derive(Debug)]
pub struct Whole {
    pub text: OwnedFd,
    pub slots: OwnedFd,
    pub entry: u64,
    /// The functions that it may call in the C library, and in its own.
    pub outside: Vec<Arc<str>>,
    /// A dynamic library of its own, with more C functions. Whoever linked it sets this.
    pub library: Option<PathBuf>,
}

impl Whole {
    /// Map it into this process. Returns the address of the function, which
    /// calls `abort` where the program asks for that.
    ///
    /// # Safety
    /// Nothing else in this process may use the addresses that a worker keeps
    /// for compiled code, which only the first call finds free.
    pub unsafe fn enter(&self, abort: extern "C" fn(u64) -> !) -> Result<*const ()> {
        // SAFETY: As the caller says, and no code of it has run yet.
        unsafe {
            map_lent(&self.text)?;
            map_runtime(
                worker::runtime(abort),
                &self.outside,
                self.library.as_deref(),
            )?;
            map_slots(&self.slots)?;
        }
        arch::synchronize();
        Ok(self.entry as *const ())
    }
}

/// The names of what is not as it was in an earlier revision.
#[derive(Debug, Default)]
pub struct Changes {
    /// These have another input, or are gone.
    pub functions: BTreeSet<String>,
    /// This storage has other contents or another layout, or is gone.
    pub data: BTreeSet<String>,
}

/// All that a function can reach, linked. It goes on from one revision of its
/// program to the next, in time for what changed and not for all there is.
pub struct Linked {
    worker: Arc<Worker>,
    entry: u32,
    /// Where each function is by its number, or zero. Some that an earlier
    /// revision could reach stay, as it does no harm.
    slots: Vec<[u8; 8]>,
    /// The storage that each of them can reach, if [`whole`](Self::whole) has to
    /// copy that.
    storage: Vec<Box<[u64]>>,
    /// The functions that can reach some storage, or once could.
    readers: HashMap<Arc<str>, BTreeSet<u32>>,
    pub links: Links,
}

/// The functions that are left to link.
#[derive(Default)]
struct Open {
    todo: Vec<u32>,
    seen: HashSet<u32>,
    linked: Vec<Unit>,
    /// How many threads may still find more.
    busy: usize,
    failed: bool,
}

struct Unit {
    function: u32,
    address: u64,
    /// Storage, and where it is.
    reaches: BTreeMap<Arc<str>, u64>,
}

impl Linked {
    /// Link the function of this name on that many threads.
    pub fn new(
        factory: &ImageFactory,
        client: &Client,
        program: impl Into<Snapshot>,
        entry: &str,
        threads: usize,
    ) -> Result<Self> {
        let (worker, _) = factory.acquire()?;
        let entry = worker.space.number(entry)?;
        let mut linked = Self {
            worker,
            entry,
            slots: vec![],
            storage: vec![],
            readers: HashMap::new(),
            links: Links::default(),
        };
        linked.link(client, program.into(), vec![entry], threads)?;
        Ok(linked)
    }

    /// Whether the next revision can share its memory with what the factory
    /// links now.
    pub fn lasts(&self, factory: &ImageFactory) -> bool {
        let now = factory.acquire();
        now.is_ok_and(|(worker, _)| Arc::ptr_eq(&worker, &self.worker))
    }

    /// Go on to a revision that has only these changes. After an error this
    /// is of no use any more, and the revision may still link anew: some of
    /// what changed may be out of reach.
    pub fn update(
        &mut self,
        client: &Client,
        program: impl Into<Snapshot>,
        changes: &Changes,
        threads: usize,
    ) -> Result<()> {
        let program = program.into();
        let mut todo = BTreeSet::new();
        for name in &changes.functions {
            let number = self.worker.space.number(name)?;
            if program.declares(name)? {
                todo.insert(number);
            } else if let Some(slot) = self.slots.get_mut(number as usize) {
                *slot = [0; 8];
            }
        }
        for name in &changes.data {
            todo.extend(self.readers.remove(name.as_str()).unwrap_or_default());
        }
        todo.retain(|&function| self.has(function));
        self.link(client, program, todo.into_iter().collect(), threads)
    }

    /// For a process to run it as it is now.
    pub fn whole(&self) -> Result<Whole> {
        let entry = self.slots.get(self.entry as usize);
        let functions = self.slots.iter().map(|slot| u64::from_le_bytes(*slot));
        let storage = self.storage.iter().flatten().copied();
        let reached = functions.filter(|at| *at != 0).chain(storage);
        Ok(Whole {
            text: self.worker.space.lend(reached)?,
            slots: write_slots(&self.slots)?,
            entry: u64::from_le_bytes(*entry.context("the entry is not linked")?),
            outside: self.worker.space.outsiders(),
            library: None,
        })
    }

    fn has(&self, function: u32) -> bool {
        self.slots
            .get(function as usize)
            .is_some_and(|s| *s != [0; 8])
    }

    /// Link these functions, and each that they reach and that has no address.
    fn link(
        &mut self,
        client: &Client,
        program: Snapshot,
        todo: Vec<u32>,
        threads: usize,
    ) -> Result<()> {
        let linker = Linker::new(client.clone(), self.worker.clone(), program, true);
        let open = Mutex::new(Open {
            seen: todo.iter().copied().collect(),
            todo,
            ..Open::default()
        });
        let more = Condvar::new();
        // A small change is linked before other threads would have started.
        self.work(&linker, &open, &more, BATCH)?;
        if !lock(&open).todo.is_empty() {
            thread::scope(|scope| {
                let work = || self.work(&linker, &open, &more, usize::MAX);
                let others: Vec<_> = (1..threads).map(|_| scope.spawn(work)).collect();
                let mine = work();
                let ended = others.into_iter().map(|t| t.join().expect("linking"));
                ended.fold(mine, Result::and)
            })?;
        }
        for unit in open.into_inner().unwrap_or_else(|e| e.into_inner()).linked {
            let at = unit.function as usize;
            if self.slots.len() <= at {
                self.slots.resize(at + 1, [0; 8]);
            }
            self.slots[at] = unit.address.to_le_bytes();
            if memory::COPIES {
                self.storage.resize(self.slots.len(), Box::default());
                self.storage[at] = unit.reaches.values().copied().collect();
            }
            for name in unit.reaches.into_keys() {
                self.readers.entry(name).or_default().insert(unit.function);
            }
        }
        Ok(())
    }

    /// Take part until nothing is left, or more than `most`.
    fn work(&self, linker: &Linker, open: &Mutex<Open>, more: &Condvar, most: usize) -> Result<()> {
        loop {
            let batch = {
                let mut open = lock(open);
                while open.todo.is_empty() && open.busy > 0 && !open.failed {
                    open = more.wait(open).unwrap_or_else(|e| e.into_inner());
                }
                if open.todo.is_empty() || open.todo.len() > most || open.failed {
                    return Ok(());
                }
                open.busy += 1;
                let rest = open.todo.len().saturating_sub(BATCH);
                open.todo.split_off(rest)
            };
            let mut units = vec![];
            let mut next = vec![];
            let result = batch.iter().try_for_each(|&function| {
                units.push(self.link_one(linker, function, &mut next)?);
                anyhow::Ok(())
            });
            let mut open = lock(open);
            open.busy -= 1;
            open.failed |= result.is_err();
            open.linked.extend(units);
            for function in next {
                if open.seen.insert(function) {
                    open.todo.push(function);
                }
            }
            drop(open);
            more.notify_all();
            result?;
        }
    }

    /// Adds the functions that it refers to and that have no address.
    fn link_one(&self, linker: &Linker, function: u32, next: &mut Vec<u32>) -> Result<Unit> {
        let name = linker.worker.space.name(function);
        let name = name.context("unknown function number")?;
        let f = linker.program.get(&name)?;
        let log = linker.client.timings.as_ref();
        let trace = log.map(|log: &Timings| log.start(&name, Origin::Prelink));
        let result = linker.link(function, &f, &trace);
        if let Some(probe) = trace {
            probe.finish(result.as_ref().err().map(|e| format!("{e:#}")));
        }
        let (body, new) = result?;
        self.links.add(new);
        next.extend(body.calls.iter().filter(|callee| !self.has(**callee)));
        let mut reaches = BTreeMap::new();
        for (name, _) in &body.data {
            for name in &*linker.place(name)?.reaches {
                let address = match memory::COPIES {
                    true => linker.place(name)?.address,
                    false => 0,
                };
                reaches.insert(name.clone(), address);
            }
        }
        Ok(Unit {
            function,
            address: body.address,
            reaches,
        })
    }
}

/// Enough at a time that threads seldom wait for each other to say what is
/// next.
const BATCH: usize = 16;

fn lock(open: &Mutex<Open>) -> MutexGuard<'_, Open> {
    open.lock().unwrap_or_else(|e| e.into_inner())
}

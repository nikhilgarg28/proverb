//! Gets the object of each function: from the store, or from the code
//! generator. The thread that waits for an object also makes it, so nothing
//! else has to wake up in between.
use crate::{
    Bytes, Codegen, Function, Key, Source, Timings, hash,
    link::Object,
    store::Store,
    timing::{Stage, Trace},
};
use anyhow::{Result, ensure};
use std::{
    collections::HashMap,
    sync::{
        Arc, Mutex, MutexGuard, OnceLock,
        atomic::{AtomicBool, AtomicU64, Ordering::Relaxed},
    },
};
use tokio::{runtime::Handle, task::JoinHandle};

#[derive(Default, Debug)]
pub struct Stats {
    /// Objects that the store had.
    pub stored: AtomicU64,
    pub emitted: AtomicU64,
    /// Requests that waited for the same object as an earlier one.
    pub joined: AtomicU64,
    pub store_errors: AtomicU64,
}

type Answer = std::result::Result<Option<Bytes>, Arc<str>>;

struct Engine {
    codegen: Arc<dyn Codegen>,
    store: Arc<dyn Store>,
    /// Tells objects of this code generator from others, in every key.
    build: Key,
    /// Whether the store has any object of this build, once it was asked.
    seeded: AtomicBool,
    asked: OnceLock<()>,
    jobs: Mutex<HashMap<Key, Arc<OnceLock<Answer>>>>,
    writes: Mutex<Writes>,
    /// Runs the store.
    host: Handle,
    stats: Stats,
}

/// Objects on their way to the store. No run waits for them.
#[derive(Default)]
struct Writes {
    rows: Vec<(Key, Bytes)>,
    tasks: Vec<JoinHandle<()>>,
}

/// Clones share their work. Drop them all to stop.
#[derive(Clone)]
pub struct Client {
    engine: Arc<Engine>,
    pub(crate) timings: Option<Timings>,
}

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(|e| e.into_inner())
}

/// Keeps an object for others that ask for it. What is linked is not asked
/// for again, and a failure can pass.
struct Making<'a> {
    engine: &'a Engine,
    key: Key,
}

impl Drop for Making<'_> {
    fn drop(&mut self) {
        lock(&self.engine.jobs).remove(&self.key);
    }
}

pub(crate) struct Made<'a> {
    pub bytes: Bytes,
    _making: Option<Making<'a>>,
}

impl Client {
    /// The runtime is the one that the store works on. No task of it may use
    /// this client, because that waits for the store.
    pub fn new(host: Handle, store: Arc<dyn Store>, codegen: Arc<dyn Codegen>) -> Result<Self> {
        ensure!(!codegen.identity().is_empty(), "missing build identity");
        let build = hash(&[
            b"jitter/object/v2",
            crate::ABI.as_bytes(),
            codegen.identity().as_bytes(),
        ]);
        Ok(Self {
            engine: Arc::new(Engine {
                codegen,
                store,
                build,
                seeded: AtomicBool::new(false),
                asked: OnceLock::new(),
                jobs: Mutex::default(),
                writes: Mutex::default(),
                host,
                stats: Stats::default(),
            }),
            timings: None,
        })
    }

    /// Return an instrumented handle. Existing clients are unaffected.
    pub fn with_timings(&self, timings: Timings) -> Self {
        Self {
            timings: Some(timings),
            ..self.clone()
        }
    }

    pub fn stats(&self) -> &Stats {
        &self.engine.stats
    }

    /// What the object of a function depends on.
    pub(crate) fn key(&self, f: &Function) -> Key {
        f.key(&self.engine.build)
    }

    /// The object with this key, made once for all who ask for it before the
    /// first of them drops it. Nothing if it is not `needed` any more by the
    /// time that it would be made.
    pub(crate) fn object(
        &self,
        f: &Function,
        key: Key,
        trace: &Trace,
        needed: impl FnOnce() -> bool,
    ) -> Result<Option<Made<'_>>> {
        let engine = &self.engine;
        let job = lock(&engine.jobs).entry(key).or_default().clone();
        let mut made = None;
        let answer = job.get_or_init(|| {
            made = Some(Making { engine, key });
            if !needed() {
                return Ok(None);
            }
            let object = engine.make(f, key, trace);
            object.map(Some).map_err(|e| format!("{e:#}").into())
        });
        if made.is_none() {
            engine.stats.joined.fetch_add(1, Relaxed);
            if let Some(probe) = trace {
                probe.source(Source::Joined);
            }
        }
        match answer {
            Ok(object) => Ok(object.as_ref().map(|bytes| Made {
                bytes: bytes.clone(),
                _making: made,
            })),
            Err(e) => Err(anyhow::anyhow!("{e}")),
        }
    }

    /// Start to write the objects made since the last call to the store.
    pub fn save(&self) {
        self.engine.save(1);
    }

    /// Wait until all objects made so far are in the store.
    pub fn saved(&self) {
        self.save();
        let tasks = std::mem::take(&mut lock(&self.engine.writes).tasks);
        for task in tasks {
            let _ = self.engine.host.block_on(task);
            self.engine.seeded.store(true, Relaxed);
        }
    }
}

impl Engine {
    fn make(self: &Arc<Self>, f: &Function, key: Key, trace: &Trace) -> Result<Bytes> {
        if let Some(bytes) = self.stored(f, key, trace) {
            self.stats.stored.fetch_add(1, Relaxed);
            if let Some(probe) = trace {
                probe.source(Source::Stored);
            }
            return Ok(bytes);
        }
        if let Some(probe) = trace {
            probe.source(Source::Emitted);
        }
        self.stats.emitted.fetch_add(1, Relaxed);
        let bytes: Bytes = {
            let _emit = Stage::start(trace, |s| &mut s.codegen_ns);
            self.codegen.emit(f)?.into()
        };
        lock(&self.writes).rows.push((key, bytes.clone()));
        self.save(256);
        Ok(bytes)
    }

    fn stored(&self, f: &Function, key: Key, trace: &Trace) -> Option<Bytes> {
        let _lookup = Stage::start(trace, |s| &mut s.lookup_ns);
        // The first build of all is not to ask for each function in vain.
        self.asked.get_or_init(|| {
            let any = self.read(self.build).is_some();
            self.seeded.fetch_or(any, Relaxed);
        });
        if !self.seeded.load(Relaxed) {
            return None;
        }
        let bytes = self.read(key)?;
        if Object::parse(&bytes, &f.body()).is_err() {
            self.stats.store_errors.fetch_add(1, Relaxed);
            return None;
        }
        Some(bytes)
    }

    fn read(&self, key: Key) -> Option<Bytes> {
        self.host.block_on(self.store.get(key)).unwrap_or_else(|_| {
            self.stats.store_errors.fetch_add(1, Relaxed);
            None
        })
    }

    /// Write to the store if that many objects wait for it.
    fn save(self: &Arc<Self>, least: usize) {
        let mut writes = lock(&self.writes);
        if writes.rows.len() < least {
            return;
        }
        let mut rows = std::mem::take(&mut writes.rows);
        rows.push((self.build, Bytes::from([1])));
        let engine = self.clone();
        let write = async move {
            if engine.store.put_many(rows).await.is_err() {
                engine.stats.store_errors.fetch_add(1, Relaxed);
            }
        };
        writes.tasks.push(self.host.spawn(write));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Origin, demo, store::Memory};
    use anyhow::Context;
    use async_trait::async_trait;
    use std::{sync::atomic::AtomicUsize, thread, time::Duration};
    use tokio::runtime::Runtime;

    fn function(source: &str) -> Function {
        let program = demo::program(&format!("main = {source}")).unwrap();
        program.get("main").unwrap()
    }

    fn object(client: &Client, f: &Function) -> Result<Bytes> {
        let made = client.object(f, client.key(f), &None, || true)?;
        Ok(made.context("an object that is needed")?.bytes)
    }

    fn emitted(client: &Client) -> u64 {
        client.stats().emitted.load(Relaxed)
    }

    fn runtime() -> Runtime {
        let mut builder = tokio::runtime::Builder::new_multi_thread();
        builder.worker_threads(1).build().unwrap()
    }

    /// Counts what goes through it, and lets a test hold up the reads.
    #[derive(Default)]
    struct Watched {
        memory: Memory,
        reads: AtomicUsize,
        batches: AtomicUsize,
        gate: tokio::sync::RwLock<()>,
    }

    #[async_trait]
    impl Store for Watched {
        async fn get(&self, key: Key) -> Result<Option<Bytes>> {
            self.reads.fetch_add(1, Relaxed);
            let _open = self.gate.read().await;
            self.memory.get(key).await
        }
        async fn put(&self, key: Key, data: Bytes) -> Result<()> {
            self.memory.put(key, data).await
        }
        async fn put_many(&self, records: Vec<(Key, Bytes)>) -> Result<()> {
            self.batches.fetch_add(1, Relaxed);
            for (key, data) in records {
                self.put(key, data).await?;
            }
            Ok(())
        }
    }

    struct Named(&'static str, AtomicBool);

    impl Codegen for Named {
        fn identity(&self) -> &str {
            self.0
        }
        fn emit(&self, f: &Function) -> Result<Vec<u8>> {
            ensure!(!self.1.load(Relaxed), "out of order");
            demo::Native.emit(f)
        }
    }

    fn named(name: &'static str) -> Arc<Named> {
        Arc::new(Named(name, false.into()))
    }

    #[test]
    fn requests_at_a_time_share_an_object() -> Result<()> {
        let runtime = runtime();
        let store = Arc::new(Watched::default());
        let client = Client::new(
            runtime.handle().clone(),
            store.clone(),
            Arc::new(demo::Native),
        )?;
        let log = Timings::default();
        let closed = store.gate.blocking_write();
        thread::scope(|scope| {
            for _ in 0..8 {
                scope.spawn(|| {
                    let f = function("add 1");
                    let trace = Some(log.start(f.name(), Origin::Lazy));
                    let made = client.object(&f, client.key(&f), &trace, || true);
                    let made = made.unwrap().unwrap();
                    assert!(made.bytes.starts_with(b"\x7fELF"));
                    let probe = trace.as_ref().unwrap();
                    probe.object();
                    probe.finish(None);
                    // until all others have it too
                    while client.stats().joined.load(Relaxed) < 7 {
                        thread::yield_now();
                    }
                });
            }
            thread::sleep(Duration::from_millis(20));
            drop(closed);
        });
        assert_eq!(emitted(&client), 1);
        assert!(lock(&client.engine.jobs).is_empty());
        let rows = log.take();
        assert_eq!(rows.len(), 8);
        for row in &rows {
            let made = row.source == Some(Source::Emitted);
            assert_eq!(row.stages.codegen_ns > 0, made);
            assert!(made || row.source == Some(Source::Joined));
        }
        let made = rows.iter().filter(|r| r.source == Some(Source::Emitted));
        assert_eq!(made.count(), 1);
        Ok(())
    }

    #[test]
    fn a_failure_is_not_kept() -> Result<()> {
        let (runtime, codegen) = (runtime(), named("a"));
        let store = Arc::new(Memory::default());
        let client = Client::new(runtime.handle().clone(), store, codegen.clone())?;
        codegen.1.store(true, Relaxed);
        let error = object(&client, &function("add 1")).unwrap_err();
        assert_eq!(error.to_string(), "out of order");
        codegen.1.store(false, Relaxed);
        object(&client, &function("add 1"))?;
        client.saved();
        assert_eq!(client.stats().store_errors.load(Relaxed), 0);
        Ok(())
    }

    #[test]
    fn objects_are_stored_by_all_that_they_depend_on() -> Result<()> {
        let runtime = runtime();
        let store = Arc::new(Watched::default());
        let client = |name| Client::new(runtime.handle().clone(), store.clone(), named(name));
        let first = client("a")?;
        for n in 0..300 {
            object(&first, &function(&format!("add {n}")))?;
        }
        first.saved();
        // Only the first one asked whether there is anything.
        assert_eq!(store.reads.load(Relaxed), 1);
        assert_eq!(store.batches.load(Relaxed), 2);
        // Now it knows that there is something.
        object(&first, &function("add 7"))?;
        assert_eq!(
            (first.stats().stored.load(Relaxed), emitted(&first)),
            (1, 300)
        );

        let next = client("a")?;
        let f = function("add 7");
        assert_eq!(object(&next, &f)?, object(&first, &f)?);
        assert_eq!((next.stats().stored.load(Relaxed), emitted(&next)), (1, 0));
        let changed = Function {
            environment: [1; 32],
            ..f.clone()
        };
        object(&next, &changed)?;
        assert_eq!(emitted(&next), 1);
        let other = client("b")?;
        object(&other, &f)?;
        assert_eq!(emitted(&other), 1);

        // an object of something else under the key
        let wrong = object(&first, &demo::program("other = add 7")?.get("other")?)?;
        runtime.block_on(store.put(next.key(&f), wrong.clone()))?;
        assert_ne!(object(&next, &f)?, wrong);
        assert_eq!(next.stats().store_errors.load(Relaxed), 1);
        Ok(())
    }
}

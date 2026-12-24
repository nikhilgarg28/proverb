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
        Arc, Mutex, MutexGuard,
        atomic::{AtomicU64, Ordering::Relaxed},
    },
};
use tokio::{
    runtime::{Handle, RuntimeFlavor},
    sync::OnceCell,
    task::JoinSet,
};

#[derive(Default, Debug)]
pub struct Stats {
    /// Objects that the store had.
    pub stored: AtomicU64,
    pub emitted: AtomicU64,
    /// Requests that waited for the same object as an earlier one.
    pub joined: AtomicU64,
    pub store_errors: AtomicU64,
}

type Answer = std::result::Result<Bytes, Arc<str>>;

struct Engine {
    codegen: Arc<dyn Codegen>,
    store: Arc<dyn Store>,
    /// Tells objects of this code generator from others, in every key.
    build: Key,
    /// Whether the store has any object of this build.
    seeded: OnceCell<bool>,
    jobs: Mutex<HashMap<Key, Arc<OnceCell<Answer>>>>,
    writes: Mutex<Writes>,
    host: Handle,
    stats: Stats,
}

/// Objects on their way to the store. No run waits for them.
#[derive(Default)]
struct Writes {
    rows: Vec<(Key, Bytes)>,
    tasks: JoinSet<()>,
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

/// Do work that takes a while on this thread, wherever it belongs.
fn block<T>(work: impl FnOnce() -> T) -> T {
    match Handle::current().runtime_flavor() {
        RuntimeFlavor::MultiThread => tokio::task::block_in_place(work),
        _ => work(),
    }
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
    /// Call it in a Tokio runtime, which writes objects to the store.
    pub fn new(store: Arc<dyn Store>, codegen: Arc<dyn Codegen>) -> Result<Self> {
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
                seeded: OnceCell::new(),
                jobs: Mutex::default(),
                writes: Mutex::default(),
                host: Handle::try_current()?,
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
    /// first of them drops it. Where that one gives up, the next takes over.
    pub(crate) async fn object(&self, f: &Function, key: Key, trace: &Trace) -> Result<Made<'_>> {
        let engine = &self.engine;
        let job = lock(&engine.jobs).entry(key).or_default().clone();
        let mut made = None;
        let answer = job
            .get_or_init(|| {
                made = Some(Making { engine, key });
                async { (engine.make(f, key, trace).await).map_err(|e| format!("{e:#}").into()) }
            })
            .await;
        if made.is_none() {
            engine.stats.joined.fetch_add(1, Relaxed);
            if let Some(probe) = trace {
                probe.source(Source::Joined);
            }
        }
        match answer {
            Ok(bytes) => Ok(Made {
                bytes: bytes.clone(),
                _making: made,
            }),
            Err(e) => Err(anyhow::anyhow!("{e}")),
        }
    }

    /// Start to write the objects made since the last call to the store.
    pub fn save(&self) {
        self.engine.save(1);
    }

    /// Wait until all objects made so far are in the store.
    pub async fn saved(&self) {
        self.save();
        let mut tasks = std::mem::take(&mut lock(&self.engine.writes).tasks);
        while tasks.join_next().await.is_some() {}
    }
}

impl Engine {
    async fn make(self: &Arc<Self>, f: &Function, key: Key, trace: &Trace) -> Result<Bytes> {
        if let Some(bytes) = self.stored(f, key, trace).await {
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
            block(|| self.codegen.emit(f))?.into()
        };
        lock(&self.writes).rows.push((key, bytes.clone()));
        self.save(256);
        Ok(bytes)
    }

    async fn stored(&self, f: &Function, key: Key, trace: &Trace) -> Option<Bytes> {
        let _lookup = Stage::start(trace, |s| &mut s.lookup_ns);
        let seeded = async || self.read(self.build).await.is_some();
        // The first build of all is not to ask for each function in vain.
        if !*self.seeded.get_or_init(seeded).await {
            return None;
        }
        let bytes = self.read(key).await?;
        if Object::parse(&bytes, &f.body()).is_err() {
            self.stats.store_errors.fetch_add(1, Relaxed);
            return None;
        }
        Some(bytes)
    }

    async fn read(&self, key: Key) -> Option<Bytes> {
        self.store.get(key).await.unwrap_or_else(|_| {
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
        writes.tasks.spawn_on(write, &self.host);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Origin, demo, store::Memory};
    use async_trait::async_trait;
    use std::{
        sync::atomic::{AtomicBool, AtomicUsize},
        time::Duration,
    };

    fn function(source: &str) -> Function {
        let program = demo::program(&format!("main = {source}")).unwrap();
        program.get("main").unwrap()
    }

    async fn object(client: &Client, f: &Function) -> Result<Bytes> {
        Ok(client.object(f, client.key(f), &None).await?.bytes)
    }

    fn emitted(client: &Client) -> u64 {
        client.stats().emitted.load(Relaxed)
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

    #[tokio::test]
    async fn requests_at_a_time_share_an_object_also_when_the_first_gives_up() -> Result<()> {
        let store = Arc::new(Watched::default());
        let client = Client::new(store.clone(), Arc::new(demo::Native))?;
        let closed = store.gate.write().await;
        let mut waiting: Vec<_> = (0..32)
            .map(|_| {
                let client = client.clone();
                tokio::spawn(async move { object(&client, &function("add 1")).await })
            })
            .collect();
        while store.reads.load(Relaxed) == 0 {
            tokio::task::yield_now().await;
        }
        waiting.remove(0).abort();
        drop(closed);
        for request in waiting {
            assert!(request.await??.starts_with(b"\x7fELF"));
        }
        assert_eq!(emitted(&client), 1);
        assert_eq!(client.stats().joined.load(Relaxed), 30);
        assert!(lock(&client.engine.jobs).is_empty());
        Ok(())
    }

    #[tokio::test]
    async fn a_failure_is_not_kept() -> Result<()> {
        let codegen = named("a");
        let client = Client::new(Arc::new(Memory::default()), codegen.clone())?;
        codegen.1.store(true, Relaxed);
        let error = object(&client, &function("add 1")).await.unwrap_err();
        assert_eq!(error.to_string(), "out of order");
        codegen.1.store(false, Relaxed);
        object(&client, &function("add 1")).await?;
        client.saved().await;
        assert_eq!(client.stats().store_errors.load(Relaxed), 0);
        Ok(())
    }

    #[tokio::test]
    async fn objects_are_stored_by_all_that_they_depend_on() -> Result<()> {
        let store = Arc::new(Watched::default());
        let first = Client::new(store.clone(), named("a"))?;
        for n in 0..300 {
            object(&first, &function(&format!("add {n}"))).await?;
        }
        first.saved().await;
        // Only the first one asked whether there is anything.
        assert_eq!(store.reads.load(Relaxed), 1);
        assert_eq!(store.batches.load(Relaxed), 2);

        let next = Client::new(store.clone(), named("a"))?;
        let f = function("add 7");
        assert_eq!(object(&next, &f).await?, object(&first, &f).await?);
        assert_eq!((next.stats().stored.load(Relaxed), emitted(&next)), (1, 0));
        let changed = Function {
            environment: [1; 32],
            ..f.clone()
        };
        object(&next, &changed).await?;
        assert_eq!(emitted(&next), 1);
        let other = Client::new(store.clone(), named("b"))?;
        object(&other, &f).await?;
        assert_eq!(emitted(&other), 1);

        // an object of something else under the key
        let wrong = object(&first, &demo::program("other = add 7")?.get("other")?).await?;
        store.put(next.key(&f), wrong.clone()).await?;
        assert_ne!(object(&next, &f).await?, wrong);
        assert_eq!(next.stats().store_errors.load(Relaxed), 1);
        Ok(())
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn waiting_requests_have_rows_of_their_own() -> Result<()> {
        let store = Arc::new(Watched::default());
        let client = Client::new(store.clone(), Arc::new(demo::Native))?;
        let log = Timings::default();
        let closed = store.gate.write().await;
        let mut requests = JoinSet::new();
        for _ in 0..4 {
            let (client, log) = (client.clone(), log.clone());
            requests.spawn(async move {
                let f = function("add 1");
                let trace = Some(log.start(f.name(), Origin::Lazy));
                client.object(&f, client.key(&f), &trace).await?;
                let probe = trace.unwrap();
                probe.object();
                probe.finish(None);
                Ok::<_, anyhow::Error>(())
            });
        }
        tokio::time::sleep(Duration::from_millis(20)).await;
        drop(closed);
        while let Some(done) = requests.join_next().await {
            done??;
        }
        let rows = log.take();
        assert_eq!(rows.len(), 4);
        for row in &rows {
            let made = row.source == Some(Source::Emitted);
            assert_eq!(row.stages.codegen_ns > 0, made);
            assert!(made || row.source == Some(Source::Joined));
            assert!(row.object_ns.unwrap() >= 5_000_000);
        }
        let made = rows.iter().filter(|r| r.source == Some(Source::Emitted));
        assert_eq!(made.count(), 1);
        Ok(())
    }
}

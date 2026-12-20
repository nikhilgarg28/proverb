mod launch;
use crate::{Bytes, Codegen, Compiler, Function, Key, Priority, store::Store};
use crate::{
    Source, Timings,
    timing::{Stage, Trace},
};
use anyhow::{Context, Result, ensure};
use std::{
    collections::HashMap,
    sync::{
        Arc,
        atomic::{AtomicBool, AtomicU64, Ordering::Relaxed},
    },
    thread,
    time::Duration,
};
use tokio::{
    runtime::{Builder, Handle},
    sync::{Semaphore, mpsc, oneshot, watch},
    task::JoinSet,
    time::timeout,
};

#[derive(Clone, Debug)]
pub struct Config {
    pub shards: usize,
    pub queue: usize,
    pub concurrent_per_shard: usize,
    pub codegen_jobs: usize,
    pub timeout: Duration,
}
impl Default for Config {
    fn default() -> Self {
        Self {
            shards: 2,
            queue: 64,
            concurrent_per_shard: 8,
            codegen_jobs: 2,
            timeout: Duration::from_secs(30),
        }
    }
}
#[derive(Default, Debug)]
pub struct Stats {
    pub native_hits: AtomicU64,
    pub preload_reads: AtomicU64,
    pub preload_hits: AtomicU64,
    pub ir_hits: AtomicU64,
    pub compiles: AtomicU64,
    pub emits: AtomicU64,
    pub joined: AtomicU64,
    pub store_errors: AtomicU64,
}
struct Workers {
    compiler: Arc<dyn Compiler>,
    backend: Arc<dyn Codegen>,
    store: Arc<dyn Store>,
    cpu: Arc<Semaphore>,
    host: Handle,
    stats: Arc<Stats>,
    cfg: Config,
}

type Answer = std::result::Result<Bytes, Arc<str>>;
type Reply = oneshot::Sender<Answer>;
struct Job {
    function: Function,
    priority: Priority,
    reply: Reply,
    trace: Trace,
}
struct Pending {
    replies: Vec<Reply>,
    // Only prefetches can be promoted. The shard and its task share this
    // one-way signal until compiler dispatch, never across revisions.
    promote: Option<Arc<AtomicBool>>,
}

struct Mailbox {
    demand: mpsc::Sender<Job>,
    prefetch: mpsc::Sender<Job>,
}
#[derive(Clone)]
pub struct Client {
    pub(crate) build: Key,
    pub(crate) timings: Option<Timings>,
    queues: Arc<Vec<Mailbox>>,
    window: std::sync::Weak<launch::Window>,
    stats: Arc<Stats>,
}
pub struct Service {
    client: Client,
    stop: watch::Sender<bool>,
    threads: Vec<thread::JoinHandle<()>>,
    tasks: Vec<tokio::task::JoinHandle<()>>,
    workers: Arc<Workers>,
    launch: Option<launch::Launch>,
}
impl Service {
    pub fn start(
        cfg: Config,
        store: Arc<dyn Store>,
        compiler: Arc<dyn Compiler>,
        backend: Arc<dyn Codegen>,
    ) -> Result<Self> {
        Self::launch(cfg, store, compiler, backend, false)
    }

    /// Run the same shard mailboxes on the current multi-thread Tokio
    /// runtime. The embedder must keep its timer enabled and drive the
    /// runtime until shutdown. Synchronous ORC callbacks must run outside
    /// the pool. Blocking code generation still uses the CPU semaphore.
    pub fn start_on_host(
        cfg: Config,
        store: Arc<dyn Store>,
        compiler: Arc<dyn Compiler>,
        backend: Arc<dyn Codegen>,
    ) -> Result<Self> {
        ensure!(
            Handle::try_current()?.runtime_flavor() == tokio::runtime::RuntimeFlavor::MultiThread,
            "host scheduling requires a multi-thread runtime"
        );
        Self::launch(cfg, store, compiler, backend, true)
    }

    fn launch(
        cfg: Config,
        store: Arc<dyn Store>,
        compiler: Arc<dyn Compiler>,
        backend: Arc<dyn Codegen>,
        shared: bool,
    ) -> Result<Self> {
        ensure!(
            cfg.shards > 0
                && cfg.queue > 0
                && cfg.concurrent_per_shard > 0
                && cfg.codegen_jobs > 0
                && !cfg.timeout.is_zero(),
            "invalid service limits"
        );
        ensure!(
            !compiler.identity().is_empty() && !backend.identity().is_empty(),
            "missing build identity"
        );
        let build = crate::hash(&[
            b"jitter/image/v1",
            crate::ABI.as_bytes(),
            compiler.identity().as_bytes(),
            backend.identity().as_bytes(),
        ]);
        let stats = Arc::new(Stats::default());
        let workers = Arc::new(Workers {
            compiler,
            store,
            backend,
            host: Handle::try_current()?,
            cpu: Arc::new(Semaphore::new(cfg.codegen_jobs)),
            stats: stats.clone(),
            cfg: cfg.clone(),
        });
        let (stop, _) = watch::channel(false);
        let mut threads = vec![];
        let mut tasks = vec![];
        let mut queues = vec![];
        for index in 0..cfg.shards {
            let (demand, d) = mpsc::channel(cfg.queue);
            let (prefetch, p) = mpsc::channel(cfg.queue);
            queues.push(Mailbox { demand, prefetch });
            let (workers, signal) = (workers.clone(), stop.subscribe());
            if shared {
                tasks.push(tokio::spawn(shard(workers, d, p, signal)));
                continue;
            }
            // Construct each runtime on its owner thread. Report initialization
            // errors before exposing the service to ORC.
            let (ready, started) = std::sync::mpsc::sync_channel(1);
            threads.push(
                thread::Builder::new()
                    .name(format!("jitter-shard-{index}"))
                    .spawn(move || {
                        match Builder::new_current_thread()
                            .enable_time()
                            .max_blocking_threads(workers.cfg.concurrent_per_shard)
                            .build()
                        {
                            Ok(rt) => {
                                if ready.send(Ok(())).is_ok() {
                                    rt.block_on(shard(workers, d, p, signal));
                                }
                            }
                            Err(e) => {
                                let _ = ready.send(Err(e));
                            }
                        }
                    })?,
            );
            started.recv().context("shard did not start")??;
        }
        Ok(Self {
            client: Client {
                build,
                timings: None,
                queues: Arc::new(queues),
                window: Default::default(),
                stats,
            },
            stop,
            threads,
            workers,
            launch: None,
            tasks,
        })
    }
    /// Before cloning clients for a new image, overlap the previous
    /// launch's native lookups with setup. The entry is a hint namespace,
    /// never part of the identity of a compiled function.
    pub fn preload(&mut self, entry: Key) {
        let key = crate::hash(&[b"jitter/start/v1", &self.client.build, &entry]);
        let (launch, window) = launch::Launch::start(&self.workers, key);
        self.launch = Some(launch);
        self.client.window = Arc::downgrade(&window);
    }
    /// After the first run, record only successful native demands.
    pub async fn finish_preload(&mut self) {
        if let Some(launch) = self.launch.take() {
            self.client.window = Default::default();
            let _ = timeout(
                self.workers.cfg.timeout,
                launch.finish(self.workers.store.as_ref()),
            )
            .await;
        }
    }

    pub fn client(&self) -> Client {
        self.client.clone()
    }
    /// Stop accepting requests, drain queued work, then join every shard.
    pub async fn shutdown(self) -> Result<()> {
        self.stop.send_replace(true);
        if let Some(mut launch) = self.launch {
            launch.cancel().await;
        }
        for task in self.tasks {
            task.await?;
        }
        if self.threads.is_empty() {
            return Ok(());
        }
        tokio::task::spawn_blocking(move || {
            for thread in self.threads {
                thread
                    .join()
                    .map_err(|_| anyhow::anyhow!("shard panicked"))?;
            }
            Ok(())
        })
        .await?
    }
}
impl Client {
    /// Return an instrumented handle. Existing clients are unaffected.
    pub fn with_timings(&self, timings: Timings) -> Self {
        Self {
            timings: Some(timings),
            ..self.clone()
        }
    }
    pub fn stats(&self) -> &Stats {
        &self.stats
    }
    fn sender(&self, f: &Function, p: Priority) -> &mpsc::Sender<Job> {
        let h = blake3::hash(f.name().as_bytes());
        let i =
            u64::from_le_bytes(h.as_bytes()[..8].try_into().unwrap()) as usize % self.queues.len();
        match p {
            Priority::Demand => &self.queues[i].demand,
            Priority::Prefetch => &self.queues[i].prefetch,
        }
    }
    pub async fn request(&self, f: Function, p: Priority) -> Result<Bytes> {
        let trace = self
            .timings
            .as_ref()
            .map(|log| log.start(f.name(), p.into()));
        let result = if p == Priority::Demand
            && let Some(window) = self.window.upgrade()
        {
            let (_, key) = f.keys(&window.compiler, &window.backend);
            let result = if let Some(obj) = window.lookup(key)
                && !self.sender(&f, p).is_closed()
                && validate(&f, &obj).is_ok()
            {
                if let Some(t) = &trace {
                    t.source(Source::Native);
                }
                self.stats.native_hits.fetch_add(1, Relaxed);
                self.stats.preload_hits.fetch_add(1, Relaxed);
                Ok(obj)
            } else {
                self.request_inner(f, p, trace.clone()).await
            };
            if let Ok(obj) = &result {
                window.record(key, obj.len());
            }
            result
        } else {
            self.request_inner(f, p, trace.clone()).await
        };
        if let Some(probe) = trace {
            if result.is_ok() {
                probe.object();
            }
            probe.finish(result.as_ref().err().map(ToString::to_string));
        }
        result
    }
    async fn request_inner(&self, f: Function, p: Priority, trace: Trace) -> Result<Bytes> {
        let (reply, rx) = oneshot::channel();
        self.sender(&f, p)
            .send(Job {
                function: f,
                priority: p,
                reply,
                trace,
            })
            .await
            .map_err(|_| anyhow::anyhow!("shard closed"))?;
        rx.await
            .context("shard stopped")?
            .map_err(|e| anyhow::anyhow!("{e}"))
    }
    pub(crate) fn blocking_request(&self, f: Function, trace: Trace) -> Result<Bytes> {
        let (reply, rx) = oneshot::channel();
        self.sender(&f, Priority::Demand)
            .blocking_send(Job {
                function: f,
                priority: Priority::Demand,
                reply,
                trace,
            })
            .map_err(|_| anyhow::anyhow!("shard closed"))?;
        rx.blocking_recv()
            .context("shard stopped")?
            .map_err(|e| anyhow::anyhow!("{e}"))
    }
}

async fn shard(
    workers: Arc<Workers>,
    mut demand: mpsc::Receiver<Job>,
    mut prefetch: mpsc::Receiver<Job>,
    mut stop: watch::Receiver<bool>,
) {
    let mut tasks = JoinSet::<Answer>::new();
    let mut keys = HashMap::new();
    let mut pending = HashMap::<Key, Pending>::new();
    // Inspect the head demand even at capacity. Joining an existing
    // artifact needs no worker. Hold at most one distinct demand here
    // so a full shard still applies backpressure in FIFO order.
    let mut held = None;
    let mut draining = false;
    loop {
        let room = tasks.len() < workers.cfg.concurrent_per_shard;
        let job = tokio::select! {
            biased;
            _=stop.changed(), if !draining=>{
                draining=true; demand.close();prefetch.close(); continue;
            }
            Some(done)=tasks.join_next_with_id(),if !tasks.is_empty()=>{
                let (id,result)=match done{
                    Ok(pair)=>pair,
                    Err(e)=>(e.id(),Err(Arc::from(e.to_string()))),
                };
                let key=keys.remove(&id).unwrap();
                for waiter in pending.remove(&key).unwrap().replies {
                    let _ = waiter.send(result.clone());
                }
                continue;
            }
            _=std::future::ready(()),if room && held.is_some()=>held.take().unwrap(),
            Some(job)=demand.recv(),if held.is_none()=>job,
            Some(job)=prefetch.recv(),if room=>job,
            else=>break,
        };
        let (ir, key) = job
            .function
            .keys(workers.compiler.identity(), workers.backend.identity());
        if !room && !pending.contains_key(&key) {
            held = Some(job);
            continue;
        }
        if let Some(probe) = &job.trace {
            probe.dequeue();
        }
        if let Some(waiters) = pending.get_mut(&key) {
            if let Some(probe) = &job.trace {
                probe.source(Source::Joined);
            }
            if job.priority == Priority::Demand
                && let Some(promote) = &waiters.promote
            {
                promote.store(true, Relaxed);
            }
            workers.stats.joined.fetch_add(1, Relaxed);
            waiters.replies.push(job.reply);
            continue;
        }
        let promote =
            (job.priority == Priority::Prefetch).then(|| Arc::new(AtomicBool::new(false)));
        pending.insert(
            key,
            Pending {
                replies: vec![job.reply],
                promote: promote.clone(),
            },
        );
        let w = workers.clone();
        let task = tasks.spawn(async move {
            let work = w.materialize(job.function, promote, ir, key, job.trace);
            match timeout(w.cfg.timeout, work).await {
                Ok(Ok(bytes)) => Ok(bytes),
                Ok(Err(err)) => Err(format!("{err:#}").into()),
                Err(_) => Err("artifact resolution timed out".into()),
            }
        });
        keys.insert(task.id(), key);
    }
}

impl Workers {
    async fn read(&self, key: Key) -> Option<Bytes> {
        self.store.get(key).await.unwrap_or_else(|_| {
            self.stats.store_errors.fetch_add(1, Relaxed);
            None
        })
    }
    async fn save(&self, key: Key, bytes: Bytes) {
        if self.store.put(key, bytes).await.is_err() {
            self.stats.store_errors.fetch_add(1, Relaxed);
        }
    }
    async fn materialize(
        &self,
        f: Function,
        promote: Option<Arc<AtomicBool>>,
        slot: crate::IrSlot,
        key: Key,
        trace: Trace,
    ) -> Result<Bytes> {
        {
            let _lookup = Stage::start(&trace, |s| &mut s.native_lookup_ns);
            if let Some(bytes) = self.read(key).await {
                if validate(&f, &bytes).is_ok() {
                    if let Some(t) = &trace {
                        t.source(Source::Native);
                    }
                    self.stats.native_hits.fetch_add(1, Relaxed);
                    return Ok(bytes);
                }
                self.stats.store_errors.fetch_add(1, Relaxed);
            }
        }
        let cached = {
            let _lookup = Stage::start(&trace, |s| &mut s.ir_lookup_ns);
            self.read(slot.key()).await
        };
        if let Some(ir) = cached {
            if let Some(t) = &trace {
                t.source(Source::Erased);
            }
            match self.emit_and_save(f.clone(), ir, key, &trace).await {
                Err(e) if e.is::<crate::InvalidIr>() => {
                    self.stats.store_errors.fetch_add(1, Relaxed);
                }
                result => {
                    self.stats.ir_hits.fetch_add(1, Relaxed);
                    return result;
                }
            }
        }
        if let Some(t) = &trace {
            t.source(Source::Compiler);
        }
        self.stats.compiles.fetch_add(1, Relaxed);
        let ir = {
            let _compile = Stage::start(&trace, |s| &mut s.compiler_ns);
            // A demand may have joined during either lookup or while
            // validating stale IR. Never restart an already dispatched job.
            let priority = match promote {
                Some(flag) if !flag.load(Relaxed) => Priority::Prefetch,
                _ => Priority::Demand,
            };
            self.compiler.compile(f.clone(), priority).await?
        };
        {
            let _write = Stage::start(&trace, |s| &mut s.cache_write_ns);
            if slot.publish(self.store.as_ref(), ir.clone()).await.is_err() {
                self.stats.store_errors.fetch_add(1, Relaxed);
            }
        }
        self.emit_and_save(f, ir, key, &trace).await
    }

    async fn emit_and_save(
        &self,
        f: Function,
        ir: Bytes,
        key: Key,
        trace: &Trace,
    ) -> Result<Bytes> {
        let queued = Stage::start(trace, |s| &mut s.codegen_queue_ns);
        let permit = self.cpu.clone().acquire_owned().await?;
        let backend = self.backend.clone();
        self.stats.emits.fetch_add(1, Relaxed);
        let worker_trace = trace.clone();
        let obj = self
            .host
            .spawn_blocking(move || {
                let _permit = permit;
                drop(queued);
                let _emit = Stage::start(&worker_trace, |s| &mut s.codegen_ns);
                let obj = backend.emit(&f, &ir)?;
                validate(&f, &obj)?;
                Ok::<_, anyhow::Error>(Bytes::from(obj))
            })
            .await??;
        let _write = Stage::start(trace, |s| &mut s.cache_write_ns);
        self.save(key, obj.clone()).await;
        Ok(obj)
    }
}

// Structural sanity only. This is not a native-code sandbox.
fn validate(f: &Function, data: &[u8]) -> Result<()> {
    use object::{Object, ObjectSymbol};
    let o = object::File::parse(data)?;
    ensure!(
        o.format() == object::BinaryFormat::Elf
            && o.kind() == object::ObjectKind::Relocatable
            && o.architecture() == object::Architecture::X86_64,
        "wrong native target"
    );
    let name = f.body();
    let mut found = false;
    for s in o.symbols().filter(|s| s.is_global()) {
        if s.is_undefined() {
            let import = s.name()?;
            ensure!(
                crate::orc::is_runtime_helper(import)
                    || import
                        .strip_prefix("jitter_call_")
                        .or_else(|| import.strip_prefix("jitter_data_"))
                        .is_some_and(crate::valid_name),
                "unexpected import {import}"
            );
        } else {
            ensure!(
                !found && s.name()? == name && s.kind() == object::SymbolKind::Text,
                "unexpected export"
            );
            found = true;
        }
    }
    ensure!(found, "missing implementation {name}");
    Ok(())
}

impl Client {
    /// Populate native artifacts independently of any image. A watcher can
    /// supply just the affected symbols of the next immutable snapshot.
    /// Bound the submission window as well as the shard mailboxes.
    pub async fn warm(&self, functions: impl IntoIterator<Item = Function>) -> Result<usize> {
        let mut jobs = JoinSet::new();
        let mut functions = functions.into_iter();
        let mut count = 0;
        let mut first_error = None;
        loop {
            while jobs.len() < self.queues.len() * 2 {
                let Some(f) = functions.next() else { break };
                let client = self.clone();
                jobs.spawn(async move {
                    let name = f.name().to_owned();
                    client
                        .request(f, Priority::Prefetch)
                        .await
                        .map(drop)
                        .with_context(|| format!("warming {name}"))
                });
            }
            let Some(job) = jobs.join_next().await else {
                break;
            };
            match job? {
                Ok(()) => count += 1,
                Err(e) => {
                    first_error.get_or_insert(e);
                }
            }
        }
        first_error.map_or(Ok(count), Err)
    }
}

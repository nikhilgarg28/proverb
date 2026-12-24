//! Synchronous compiler boundary to the same database the async object
//! service uses. Each immutable record can be published independently.
use jitter_store::{Batch, Bytes, Gravel, Key, Kv, Lmdb};
use std::sync::{Arc, Mutex, OnceLock};
use tokio::{runtime::Runtime, task::JoinHandle};

pub(crate) struct Database {
    pub runtime: Arc<Runtime>,
    backend: Backend,
    later: Mutex<Vec<JoinHandle<()>>>,
}

enum Backend {
    Gravel(Arc<Gravel>),
    Lmdb(Arc<Lmdb>),
}
// The runtime and database open only once, inside the first request.
static OPEN: Mutex<Option<(u64, u64)>> = Mutex::new(None);
static DB: OnceLock<Option<Database>> = OnceLock::new();

pub(crate) fn shutdown() {
    settle();
    if let Some(Some(Database {
        runtime,
        backend: Backend::Gravel(store),
        ..
    })) = DB.get()
        && let Err(err) = runtime.block_on(store.shutdown())
    {
        eprintln!("warning: compiler cache shutdown failed ({err})");
    }
}

/// Wait for what [`Database::publish_later`] has begun.
fn settle() {
    if let Some(Some(db)) = DB.get() {
        for write in std::mem::take(&mut *db.later.lock().unwrap()) {
            let _ = db.runtime.block_on(write);
        }
    }
}

pub(crate) fn stats() -> serde_json::Value {
    settle();
    let mut stats = match DB.get().and_then(Option::as_ref).map(|db| &db.backend) {
        Some(Backend::Gravel(store)) => {
            let s = store.take_stats();
            serde_json::json!({
                "backend":"gravel","read_batches":s.read_batches, "reads":s.reads, "hits":s.hits,
                "puts":s.puts, "batches":s.batches, "errors":s.errors,
                "response_ns":s.response_ns,"decode_ns":s.decode_ns,"payload_bytes":s.payload_bytes,"pinned_bytes":s.pinned_bytes,
                "read_shards":s.read_shards, "first_response_ns":s.first_response_ns,
                "prepared":s.prepared, "prepare_ns":s.prepare_ns,
                "read_ns":s.read_ns, "write_ns":s.write_ns,
            })
        }
        Some(Backend::Lmdb(_)) => serde_json::json!({"backend":"lmdb"}),
        None => serde_json::json!({"backend":"none"}),
    };
    if let Some((runtime, open)) = OPEN.lock().unwrap().take() {
        stats["runtime_ns"] = runtime.into();
        stats["open_ns"] = open.into();
    }
    stats
}

pub(crate) fn database() -> Option<&'static Database> {
    DB.get_or_init(|| {
        let root = std::env::var_os("PROVERB_KV_DIR").filter(|s| !s.is_empty())?;
        let started=std::time::Instant::now();
        let runtime = tokio::runtime::Builder::new_multi_thread()
            .worker_threads(2)
            .enable_all()
            .build()
            .ok()?;
        let choice = std::env::var_os("PROVERB_KV_BACKEND").unwrap_or_else(|| "gravel".into());
        let start_open=std::time::Instant::now();
        let opened = match choice.to_str() {
            Some("gravel") => runtime.block_on(Gravel::open_compact(root, 2))
                .map(|store| Backend::Gravel(Arc::new(store))),
            // SAFETY: explicit opt-in to a private local cache. Open once
            // before Jitter. The template execs before any guest forks.
            Some("lmdb") => runtime.block_on(unsafe { Lmdb::open(root) })
                .map(|store| Backend::Lmdb(Arc::new(store))),
            _ => {
                eprintln!("warning: expected gravel or lmdb in PROVERB_KV_BACKEND, ignoring compiler cache");
                return None;
            }
        };
        let backend = opened
            .map_err(|e| eprintln!("warning: ignoring unavailable compiler cache ({e:#})"))
            .ok()?;
        *OPEN.lock().unwrap()=Some((start_open.duration_since(started).as_nanos() as u64,start_open.elapsed().as_nanos() as u64));
        Some(Database {
            runtime: Arc::new(runtime),
            backend,
            later: Default::default(),
        })
    })
    .as_ref()
}

/// Keys name individual entries. A concurrent build adding another slot
/// never has to replace a module archive. Reuse validation stays in types.
pub(crate) fn key(context: &Key, stage: &str, archive: &Key, slot: &Key, revision: &Key) -> Key {
    jitter_store::hash(&[
        b"proverb/item/v1",
        context,
        stage.as_bytes(),
        archive,
        slot,
        revision,
    ])
}

impl Database {
    #[cfg(feature = "jitter")]
    pub fn store(&self) -> Arc<dyn jitter_store::Store> {
        match &self.backend {
            Backend::Gravel(s) => s.clone(),
            Backend::Lmdb(s) => s.clone(),
        }
    }

    pub fn gravel(&self) -> Option<&Gravel> {
        match &self.backend {
            Backend::Gravel(s) => Some(s),
            Backend::Lmdb(_) => None,
        }
    }

    pub fn read_pinned(&self, key: Key) -> Option<jitter_store::GravelView> {
        match &self.backend {
            Backend::Gravel(s) => self.runtime.block_on(s.read_pinned(key)).ok().flatten(),
            Backend::Lmdb(s) => s.read_blocking(&key).ok().flatten().map(Into::into),
        }
    }

    pub fn read(&self, key: Key) -> Option<Vec<u8>> {
        match &self.backend {
            Backend::Gravel(s) => self.runtime.block_on(s.read(key)).ok().flatten(),
            Backend::Lmdb(s) => s.read_blocking(&key).ok().flatten(),
        }
    }

    /// Make and write these entries while the caller goes on. A read may
    /// miss one until then, which costs only its reuse.
    pub fn publish_later(
        &'static self,
        entries: impl Iterator<Item = (Key, Bytes)> + Send + 'static,
    ) {
        let write = move || {
            let mut puts = vec![];
            let mut size = 0;
            for (key, payload) in entries {
                size += payload.len();
                puts.push((key, payload));
                if size >= 4 * 1024 * 1024 || puts.len() >= 512 {
                    self.publish(std::mem::take(&mut puts));
                    size = 0;
                }
            }
            self.publish(puts);
        };
        let mut later = self.later.lock().unwrap();
        later.retain(|write| !write.is_finished());
        later.push(self.runtime.spawn_blocking(write));
    }

    pub fn publish(&self, puts: Vec<(Key, Bytes)>) {
        self.try_publish(puts);
    }
    pub fn try_publish(&self, puts: Vec<(Key, Bytes)>) -> bool {
        if puts.is_empty() {
            return true;
        }
        // A failed write loses reuse only. No acceptance decisions live here.
        let result = match &self.backend {
            Backend::Gravel(s) => self.runtime.block_on(s.publish(puts)),
            Backend::Lmdb(s) => self
                .runtime
                .block_on(s.commit(Batch { guard: None, puts }))
                .map(|_| ()),
        };
        if let Err(e) = result {
            eprintln!("warning: compiler cache write failed ({e})");
            return false;
        }
        true
    }
}

// Only algebraic cancellation choices cross this boundary. The plan
// format refers to normalized integer rows, never to a program's terms.
pub(crate) struct LinearPlans {
    pub db: &'static Database,
    pub context: Key,
}

impl proverb_elab::from_typed::PlanStore for LinearPlans {
    fn read_plan(&self, key: &Key) -> Option<Vec<u8>> {
        let address = jitter_store::hash(&[b"proverb/linear/v1", &self.context, key]);
        let bytes = self.db.read(address)?;
        let (check, plan) = bytes.split_at_checked(32)?;
        (jitter_store::hash(&[&address, plan]) == check).then(|| plan.to_vec())
    }

    fn write_plan(&self, key: Key, plan: Vec<u8>) {
        let address = jitter_store::hash(&[b"proverb/linear/v1", &self.context, &key]);
        let check = jitter_store::hash(&[&address, &plan]);
        self.db
            .publish(vec![(address, [check.as_slice(), &plan].concat().into())]);
    }
}

/// Begin metadata recovery concurrently with package loading. Join before
/// reporting stats or shutting down the session.
pub(crate) fn prepare() -> Option<impl FnOnce()> {
    if std::env::var_os("PROVERB_KV_BACKEND").is_some_and(|s| s != "gravel") {
        return None;
    }
    let db = database()?;
    let Backend::Gravel(store) = &db.backend else {
        return None;
    };
    let work = db.runtime.spawn(store.clone().prepare());
    Some(move || {
        let _ = db.runtime.block_on(work);
    })
}

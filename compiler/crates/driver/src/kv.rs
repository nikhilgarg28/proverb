//! Results of builds on disk, for the daemon that comes after this one. It
//! has all of them in memory itself, so it writes only while nobody waits
//! for it. No accepted program rests on them: whoever reads a result compares
//! it with the source, or replays it.
use jitter_store::{Bytes, Gravel, GravelView, Key, Store};
use std::{
    collections::HashMap,
    path::{Path, PathBuf},
    sync::{Arc, Mutex, MutexGuard, OnceLock, PoisonError, RwLock},
    time::Duration,
};
use tokio::{runtime::Runtime, task::JoinHandle};

/// How long the daemon before this one may take to write its last results.
/// It leaves its socket to this one before it begins.
const PATIENCE: Duration = Duration::from_secs(10);

/// The databases that this process has open, usually one. They stay open.
static OPEN: Mutex<Vec<Arc<Database>>> = Mutex::new(Vec::new());

/// The database in one package's folder. It is absent if that failed, which
/// costs only the reuse.
pub(crate) struct Database {
    root: PathBuf,
    runtime: Arc<Runtime>,
    store: RwLock<Option<Arc<Gravel>>>,
    /// What is not on disk yet.
    fresh: Mutex<HashMap<Key, Bytes>>,
    writer: Mutex<Option<JoinHandle<()>>>,
}

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

/// The threads that serve a database, or programs that are compiled into
/// memory.
pub(crate) fn runtime() -> std::io::Result<Arc<Runtime>> {
    static RUNTIME: OnceLock<Arc<Runtime>> = OnceLock::new();
    if let Some(known) = RUNTIME.get() {
        return Ok(known.clone());
    }
    let mut new = tokio::runtime::Builder::new_multi_thread();
    let new = new.worker_threads(2).enable_all().build()?;
    Ok(RUNTIME.get_or_init(|| Arc::new(new)).clone())
}

/// The database of the package whose cache is in this folder.
pub(crate) fn open(cache: &Path) -> Option<Arc<Database>> {
    let mut open = lock(&OPEN);
    if let Some(known) = open.iter().find(|db| db.root == cache) {
        known.follow();
        return Some(known.clone());
    }
    let runtime = runtime().ok()?;
    let new = Arc::new(Database {
        store: RwLock::new(runtime.block_on(connect(cache))),
        root: cache.to_owned(),
        runtime,
        fresh: Mutex::default(),
        writer: Mutex::default(),
    });
    open.push(new.clone());
    Some(new)
}

async fn connect(cache: &Path) -> Option<Arc<Gravel>> {
    match Gravel::open(cache, budget(), PATIENCE).await {
        Ok(store) => {
            let store = Arc::new(store);
            tokio::spawn(store.clone().prepare());
            Some(store)
        }
        Err(e) => {
            eprintln!("warning: cannot keep the results of this build on disk: {e:#}");
            None
        }
    }
}

/// Write what is new, in the background. The command has its answer.
pub(crate) fn save() {
    for db in lock(&OPEN).iter() {
        db.save();
    }
}

/// Close the databases, with all that is new in them.
pub(crate) fn shutdown() {
    for db in std::mem::take(&mut *lock(&OPEN)) {
        db.save();
        db.settle();
        if let Some(store) = db.store()
            && let Err(e) = db.runtime.block_on(store.shutdown())
        {
            eprintln!("warning: cannot keep the results of the last build on disk: {e:#}");
        }
    }
}

/// What was read and written since the last call.
pub(crate) fn stats() -> serde_json::Value {
    let open = lock(&OPEN);
    let Some((db, store)) = open.first().and_then(|db| Some((db, db.store()?))) else {
        return serde_json::json!({"backend":"none"});
    };
    db.settle();
    let s = store.take_stats();
    serde_json::json!({
        "backend":"gravel", "read_batches":s.read_batches, "reads":s.reads, "hits":s.hits,
        "puts":s.puts, "batches":s.batches, "errors":s.errors,
        "payload_bytes":s.payload_bytes, "pinned_bytes":s.pinned_bytes,
        "read_ns":s.read_ns, "write_ns":s.write_ns,
    })
}

/// The size budget of a database: `PROVERB_CACHE_BUDGET` (bytes, or with a
/// K, M or G suffix) when set, else 2G.
fn budget() -> u64 {
    let given = std::env::var("PROVERB_CACHE_BUDGET").ok();
    given
        .and_then(|text| parse_size(text.trim()))
        .unwrap_or(2 << 30)
}

fn parse_size(text: &str) -> Option<u64> {
    let (digits, shift) = match text.as_bytes().last()? {
        b'K' | b'k' => (&text[..text.len() - 1], 10),
        b'M' | b'm' => (&text[..text.len() - 1], 20),
        b'G' | b'g' => (&text[..text.len() - 1], 30),
        _ => (text, 0),
    };
    digits.parse::<u64>().ok()?.checked_mul(1 << shift)
}

/// The key of one result: the stage and what it is about, and the revision
/// of all that it was made from.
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
    fn store(&self) -> Option<Arc<Gravel>> {
        let store = self.store.read().unwrap_or_else(PoisonError::into_inner);
        store.clone()
    }

    pub fn is_open(&self) -> bool {
        self.store().is_some()
    }

    /// Begin a new one if someone deleted the folder.
    fn follow(&self) {
        if let Some(gone) = self.store().filter(|store| !store.is_there()) {
            self.settle();
            let _ = self.runtime.block_on(gone.shutdown());
            self.runtime.block_on(self.renew());
        }
    }

    async fn renew(&self) {
        let new = connect(&self.root).await;
        *self.store.write().unwrap_or_else(PoisonError::into_inner) = new;
    }

    fn fresh(&self, key: &Key) -> Option<Bytes> {
        lock(&self.fresh).get(key).cloned()
    }

    pub fn read(&self, key: Key) -> Option<Vec<u8>> {
        if let Some(fresh) = self.fresh(&key) {
            return Some(fresh.to_vec());
        }
        let read = self.runtime.block_on(self.store()?.read(key));
        read.ok().flatten()
    }

    /// Without a copy.
    pub fn read_pinned(&self, key: Key) -> Option<GravelView> {
        if let Some(fresh) = self.fresh(&key) {
            return Some(GravelView::from_owner(fresh));
        }
        let read = self.runtime.block_on(self.store()?.read_pinned(key));
        read.ok().flatten()
    }

    /// In one request. If it fails, they can still be read one by one.
    pub fn read_many(&self, keys: &[Key]) -> Option<Vec<Option<Vec<u8>>>> {
        let mut read = (self.runtime)
            .block_on(self.store()?.read_many(keys))
            .ok()?;
        let fresh = lock(&self.fresh);
        if !fresh.is_empty() {
            for (row, key) in read.iter_mut().zip(keys).filter(|(row, _)| row.is_none()) {
                *row = fresh.get(key).map(|bytes| bytes.to_vec());
            }
        }
        Some(read)
    }

    /// Every reader sees them from now on. They are not on disk before the
    /// next [`save`].
    pub fn publish(&self, rows: impl IntoIterator<Item = (Key, Bytes)>) {
        if self.is_open() {
            lock(&self.fresh).extend(rows);
        }
    }

    fn save(self: &Arc<Self>) {
        let mut writer = lock(&self.writer);
        if lock(&self.fresh).is_empty() {
            return;
        }
        let (db, before) = (self.clone(), writer.take());
        *writer = Some(self.runtime.spawn(async move {
            if let Some(before) = before {
                let _ = before.await;
            }
            db.write().await;
        }));
    }

    /// Wait for what [`Self::save`] has begun.
    fn settle(&self) {
        if let Some(writer) = lock(&self.writer).take() {
            let _ = self.runtime.block_on(writer);
        }
    }

    async fn write(&self) {
        let rows: Vec<_> = (lock(&self.fresh).iter())
            .map(|(key, bytes)| (*key, bytes.clone()))
            .collect();
        if let Some(store) = self.store()
            && let Err(e) = write_to(&store, &rows).await
        {
            eprintln!("warning: the results of earlier builds on disk are lost: {e:#}");
            let _ = store.delete().await;
            self.renew().await;
            // Someone who has no space, for example, has to do without.
            if let Some(store) = self.store()
                && write_to(&store, &rows).await.is_err()
            {
                let _ = store.delete().await;
                *self.store.write().unwrap_or_else(PoisonError::into_inner) = None;
            }
        }
        let mut fresh = lock(&self.fresh);
        for (key, _) in rows {
            fresh.remove(&key);
        }
    }
}

async fn write_to(store: &Gravel, rows: &[(Key, Bytes)]) -> anyhow::Result<()> {
    for rows in rows.chunks(512) {
        store.publish(rows.to_vec()).await?;
    }
    store.trim().await
}

/// For functions that are compiled into memory.
#[async_trait::async_trait]
impl Store for Database {
    async fn get(&self, key: Key) -> anyhow::Result<Option<Bytes>> {
        if let Some(fresh) = self.fresh(&key) {
            return Ok(Some(fresh));
        }
        match self.store() {
            Some(store) => store.read(key).await,
            None => Ok(None),
        }
    }

    async fn put(&self, key: Key, data: Bytes) -> anyhow::Result<()> {
        self.publish([(key, data)]);
        Ok(())
    }

    async fn put_many(&self, records: Vec<(Key, Bytes)>) -> anyhow::Result<()> {
        self.publish(records);
        Ok(())
    }
}

/// Which steps of linear arithmetic led to a proof. A plan speaks of
/// normalized rows of integers, never of a program's terms.
pub(crate) struct LinearPlans {
    pub db: Arc<Database>,
    pub context: Key,
}

impl proverb_elab::from_typed::PlanStore for LinearPlans {
    fn read_plan(&self, key: &Key) -> Option<Vec<u8>> {
        self.db.read(self.address(key))
    }

    fn write_plan(&self, key: Key, plan: Vec<u8>) {
        self.db.publish([(self.address(&key), plan.into())]);
    }
}

impl LinearPlans {
    fn address(&self, key: &Key) -> Key {
        jitter_store::hash(&[b"proverb/linear/v2", &self.context, key])
    }
}

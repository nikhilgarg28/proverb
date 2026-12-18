//! Synchronous compiler boundary to the same database the async object
//! service uses. A transaction belongs to an operation, never a compilation.
use jitter_store::{Batch, Bytes, Key, Kv, Lmdb};
use std::sync::{Arc, OnceLock};
use tokio::runtime::Runtime;

pub(crate) struct Database {
    pub runtime: Arc<Runtime>,
    pub store: Arc<Lmdb>,
}

pub(crate) fn database() -> Option<&'static Database> {
    static DB: OnceLock<Option<Database>> = OnceLock::new();
    DB.get_or_init(|| {
        let root = std::env::var_os("PROVERB_KV_DIR").filter(|s| !s.is_empty())?;
        let runtime = tokio::runtime::Builder::new_multi_thread()
            .worker_threads(2)
            .enable_all()
            .build()
            .ok()?;
        // SAFETY: explicit opt-in to a private local cache. Open once before
        // starting Jitter. Its template execs before any guest forks.
        let store = runtime
            .block_on(unsafe { Lmdb::open(root) })
            .map_err(|e| eprintln!("warning: ignoring unavailable compiler cache ({e})"))
            .ok()?;
        Some(Database {
            runtime: Arc::new(runtime),
            store: Arc::new(store),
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
    pub fn read(&self, key: Key) -> Option<Vec<u8>> {
        let rows = self.runtime.block_on(self.store.read_many(&[key])).ok()?;
        rows.into_iter().next().flatten().map(|b| b.to_vec())
    }

    pub fn publish(&self, puts: Vec<(Key, Bytes)>) {
        if puts.is_empty() {
            return;
        }
        // A failed write loses reuse only. No acceptance decisions live here.
        if let Err(e) = self
            .runtime
            .block_on(self.store.commit(Batch { guard: None, puts }))
        {
            eprintln!("warning: compiler cache write failed ({e})");
        }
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

//! Disposable host with the compiler's immutable index and both artifact
//! types in a single store. Only the synthetic benchmark has a fixed base.
#[path = "../edit_latency/backend.rs"]
mod backend;
use anyhow::{Context, Result, ensure};
use async_trait::async_trait;
use backend::{Rustc, Source};
use jitter::{
    Bytes, Config, Function, Key, Priority, Revision, Service, Snapshot,
    isolate::{Limits, Pool},
    store::{Batch, Cached, Disk, Kv, Lmdb, Store},
};
use serde_json::json;
use std::{
    collections::BTreeMap,
    fs,
    sync::{Arc, Mutex, atomic::Ordering::Relaxed},
    time::Instant,
};

fn key(base: &Key, name: &str) -> Key {
    let mut h = blake3::Hasher::new();
    h.update(b"fixture-index-v1");
    h.update(base);
    h.update(name.as_bytes());
    h.finalize().into()
}

// Workload samples for future storage engines. Capture operation metadata,
// never the source or machine code. Keep tracing outside the timed trials.
struct Trace {
    store: Arc<dyn Store>,
    start: Instant,
    rows: Mutex<Vec<serde_json::Value>>,
}
impl Trace {
    fn log(&self, op: &str, k: Key, size: Option<usize>, start: Instant) {
        let elapsed = start.elapsed().as_nanos();
        self.rows.lock().unwrap().push(json!({
            "op":op,"key":blake3::Hash::from_bytes(k).to_hex().as_str(),
            "size":size,"start_ns":start.duration_since(self.start).as_nanos(),"duration_ns":elapsed
        }));
    }
}
#[async_trait]
impl Store for Trace {
    async fn get(&self, k: Key) -> Result<Option<Bytes>> {
        let start = Instant::now();
        let r = self.store.get(k).await?;
        self.log("get", k, r.as_ref().map(|v| v.len()), start);
        Ok(r)
    }
    async fn put(&self, k: Key, v: Bytes) -> Result<()> {
        let start = Instant::now();
        let size = v.len();
        self.store.put(k, v).await?;
        self.log("put", k, Some(size), start);
        Ok(())
    }
}

struct Edit {
    store: Arc<dyn Store>,
    base: Key,
    leaf: Function,
    id: Key,
}
#[async_trait]
impl Revision for Edit {
    fn id(&self) -> Key {
        self.id
    }
    async fn resolve(&self, name: &str) -> Result<Option<Function>> {
        if name == "leaf" {
            return Ok(Some(self.leaf.clone()));
        }
        self.store
            .get(key(&self.base, name))
            .await?
            .map(|b| Function::new(name, b, [0; 32]))
            .transpose()
    }
}

#[tokio::main(worker_threads = 2)]
async fn main() -> Result<()> {
    let start = Instant::now();
    let mut args = std::env::args().skip(1);
    let worker = args.next().context("missing worker")?;
    let exe = args.next().context("missing rustc")?;
    let engine = args.next().context("missing backend")?;
    let mode = args.next().context("missing operation")?;
    let head: Key = blake3::hash(b"fixture-head-v1").into();
    let lmdb = match engine.as_str() {
        // SAFETY: the harness creates a private local temporary directory.
        "lmdb" => Some(unsafe { Lmdb::open("cache").await? }),
        "files" => None,
        _ => anyhow::bail!("unknown backend"),
    };
    let store: Arc<dyn Store> = match &lmdb {
        Some(db) => Arc::new(db.clone()),
        None => Arc::new(Disk::open("cache").await?),
    };
    let open_ns = start.elapsed().as_nanos();
    if mode == "index" {
        let raw = fs::read("manifest.json")?;
        let root: Key = blake3::hash(&raw).into();
        let sources: BTreeMap<String, String> = serde_json::from_slice(&raw)?;
        let count = sources.len();
        let mut puts: Vec<_> = sources
            .into_iter()
            .map(|(n, b)| (key(&root, &n), Bytes::from(b.into_bytes())))
            .collect();
        puts.push((head, root.into()));
        if let Some(db) = lmdb {
            ensure!(
                db.commit(Batch {
                    guard: Some((head, None)),
                    puts
                })
                .await?,
                "index already exists"
            );
        } else {
            for (k, v) in puts {
                store.put(k, v).await?;
            }
        }
        println!(
            "{}",
            json!({"count":count,"index_ns":start.elapsed().as_nanos()})
        );
        return Ok(());
    }
    let trace = Arc::new(Trace {
        store: store.clone(),
        start,
        rows: Mutex::default(),
    });
    let store: Arc<dyn Store> = if mode == "trace" {
        trace.clone()
    } else {
        store
    };
    let base: Key = store
        .get(head)
        .await?
        .context("missing index")?
        .as_ref()
        .try_into()?;
    // The head may change across invocations. Cache only immutable data.
    // Disk already maintains an equivalent per-process memory tier.
    let store: Arc<dyn Store> = if lmdb.is_some() {
        Arc::new(Cached::new(store))
    } else {
        store
    };
    let leaf = Function::new("leaf", fs::read("leaf.rs")?.into(), [0; 32])?;
    let mut id = blake3::Hasher::new();
    id.update(b"edit-v1");
    id.update(&base);
    id.update(leaf.source());
    let snapshot: Snapshot = Edit {
        store: store.clone(),
        base,
        leaf: leaf.clone(),
        id: id.finalize().into(),
    }
    .into();
    let flags: Vec<String> = serde_json::from_slice(&fs::read("flags.json")?)?;
    let id = format!(
        "rust-edit-v1/{:?}/{}",
        flags,
        fs::read_to_string("version.txt")?
    );
    let service = Service::start(
        Config::default(),
        store,
        Arc::new(Source),
        Arc::new(Rustc { exe, flags, id }),
    )?;
    let client = service.client();
    let pool = Pool::new(client.clone(), worker, 4)?;
    let bg = client.clone();
    let job = tokio::spawn(async move { bg.request(leaf, Priority::Prefetch).await });
    let image = pool.prepare(snapshot, &[], Limits::default()).await?;
    let prepared_ns = start.elapsed().as_nanos();
    let run = image.run("entry", 7).await?;
    job.await??;
    let promoted = image.flush_promotions().await?;
    drop(image);
    service.shutdown().await?;
    let stats = client.stats();
    println!(
        "{}",
        json!({"value":run.value,"private":run.materialized.len(),"promoted":promoted.linked.len(),
        "emits":stats.emits.load(Relaxed),"hits":stats.native_hits.load(Relaxed),
        "errors":stats.store_errors.load(Relaxed),"open_ns":open_ns,"prepared_ns":prepared_ns,
        "trace":*trace.rows.lock().unwrap()})
    );
    Ok(())
}

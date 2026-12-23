//! Linux-only experiment for trusted, standalone no_std Rust functions emitted by
//! the accompanying generator. No general Rust ABI or Cargo support is implied.
use anyhow::Result;
use async_trait::async_trait;
use jitter::{
    Config, Function, Key, Priority, Revision, Service, Snapshot,
    isolate::{ImageCache, Limits, Pool},
    store::{Disk, Store},
};
use serde_json::json;
use std::{
    collections::BTreeMap,
    fs,
    io::{self, BufRead},
    process::Command,
    sync::{Arc, atomic::Ordering::Relaxed},
    time::Instant,
};

#[path = "edit_latency/backend.rs"]
mod backend;
use backend::{Rustc, Source};

// The compiler knows this fixture has one independently editable source.
// General adapters can use their own immutable query database instead.
struct Edit {
    store: Arc<Disk>,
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
            Ok(Some(self.leaf.clone()))
        } else {
            match self.store.get(key(&self.base, name)).await? {
                Some(bytes) => Ok(Some(Function::new(name, bytes, [0; 32])?)),
                None => Ok(None),
            }
        }
    }
}

fn key(base: &Key, name: &str) -> Key {
    let mut h = blake3::Hasher::new();
    h.update(b"fixture-index-v1");
    h.update(base);
    h.update(name.as_bytes());
    h.finalize().into()
}

#[tokio::main(worker_threads = 2)]
async fn main() -> Result<()> {
    let mut args = std::env::args().skip(1);
    let worker = args.next().unwrap();
    let exe = args.next().unwrap();
    let flags: Vec<String> = serde_json::from_slice(&fs::read("flags.json")?)?;
    let store = Arc::new(Disk::open("cache").await?);
    let option = args.next();
    if option.as_deref() == Some("index") {
        let bytes = fs::read("manifest.json")?;
        let root: Key = blake3::hash(&bytes).into();
        let sources: BTreeMap<String, String> = serde_json::from_slice(&bytes)?;
        for (n, source) in sources {
            store
                .put(key(&root, &n), source.into_bytes().into())
                .await?;
        }
        fs::write("base", root)?;
        return Ok(());
    }
    let base: Key = fs::read("base")?.try_into().unwrap();
    let id = format!(
        "rust-edit-v1/{:?}/{}",
        flags,
        if option.as_deref() == Some("serial") {
            String::from_utf8(Command::new(&exe).arg("-vV").output()?.stdout)?
        } else {
            fs::read_to_string("version.txt")?
        }
    );
    let service = Service::start(
        Config::default(),
        store.clone(),
        Arc::new(Source),
        Arc::new(Rustc { exe, flags, id }),
    )?;
    let client = service.client();
    let images = ImageCache::new(
        Pool::new(client.clone(), worker, 4)?,
        2,
        vec![],
        Limits::default(),
    )?;
    let snapshot = || -> Result<Snapshot> {
        let leaf = Function::new("leaf", fs::read("leaf.rs")?.into(), [0; 32])?;
        let mut id = blake3::Hasher::new();
        id.update(b"edit-v1");
        id.update(&base);
        id.update(leaf.source());
        Ok(Edit {
            store: store.clone(),
            base,
            leaf,
            id: id.finalize().into(),
        }
        .into())
    };
    if option.as_deref() == Some("serial") {
        let warm = Instant::now();
        images.prewarm().await?;
        println!("factory {}", warm.elapsed().as_nanos());
    } else {
        println!("factory 0");
    }
    println!("ready");
    for line in io::stdin().lock().lines() {
        let mode = line?;
        let start = Instant::now();
        let stats = client.stats();
        let initial = (stats.emits.load(Relaxed), stats.native_hits.load(Relaxed));
        let program = snapshot()?;
        let snapshot_ns = start.elapsed().as_nanos();
        let prefetch = if mode == "prefetch" {
            let c = client.clone();
            let leaf = program.get("leaf").await?;
            Some(tokio::spawn(async move {
                c.request(leaf, Priority::Prefetch).await
            }))
        } else {
            None
        };
        let image = images.get(program).await?;
        let prepared_ns = start.elapsed().as_nanos();
        let run = image.run("entry", 7).await?;
        let result_ns = start.elapsed().as_nanos();
        if let Some(t) = prefetch {
            t.await??;
        }
        let promoted = image.flush_promotions().await?;
        println!(
            "{}",
            json!({"snapshot_ns":snapshot_ns,"prepared_ns":prepared_ns,"result_ns":result_ns,
            "value":run.value,"private":run.materialized.len(),"promoted":promoted.linked.len(),
            "emits":stats.emits.load(Relaxed)-initial.0,"hits":stats.native_hits.load(Relaxed)-initial.1})
        );
    }
    service.shutdown().await
}

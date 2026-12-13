//! Linux-only experiment for trusted, standalone no_std Rust functions emitted by
//! the accompanying generator. No general Rust ABI or Cargo support is implied.
use anyhow::{Result, ensure};
use async_trait::async_trait;
use jitter::{
    Bytes, Codegen, Compiler, Config, Function, Key, Priority, Program, Revision, Service,
    Snapshot,
    isolate::{ImageCache, Limits, Pool},
    store::Disk,
};
use serde_json::json;
use std::{
    collections::BTreeMap,
    fs,
    io::{self, BufRead, Write},
    process::{Command, Stdio},
    sync::{Arc, atomic::Ordering::Relaxed},
    time::Instant,
};

// The full Rust frontend runs inside the rustc process in emit. This stage
// passes a complete, independently compilable Rust source unit through.
struct Source;
#[async_trait]
impl Compiler for Source {
    fn identity(&self) -> &str {
        "standalone-rust-source-v1"
    }
    async fn compile(&self, f: Function, _: Priority) -> Result<Bytes> {
        Ok(f.source().into())
    }
}
struct Rustc {
    exe: String,
    flags: Vec<String>,
    id: String,
}
impl Codegen for Rustc {
    fn identity(&self) -> &str {
        &self.id
    }
    fn emit(&self, _: &Function, source: &[u8]) -> Result<Vec<u8>> {
        let mut child = Command::new(&self.exe)
            .args(&self.flags)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        child.stdin.take().unwrap().write_all(source)?;
        let out = child.wait_with_output()?;
        ensure!(out.status.success(), "rustc failed");
        Ok(out.stdout)
    }
}

// The compiler knows this fixture has one independently editable source.
// General adapters can use their own immutable query database instead.
struct Edit {
    base: Program,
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
            self.base.resolve(name).await
        }
    }
    async fn declared(&self, names: &[&str]) -> Result<Vec<bool>> {
        Ok(names
            .iter()
            .map(|&n| n == "leaf" || self.base.get(n).is_ok())
            .collect())
    }
}

#[tokio::main(worker_threads = 2)]
async fn main() -> Result<()> {
    let mut args = std::env::args().skip(1);
    let worker = args.next().unwrap();
    let exe = args.next().unwrap();
    let flags: Vec<String> = serde_json::from_slice(&fs::read("flags.json")?)?;
    let id = format!(
        "rust-edit-v1/{:?}/{}",
        flags,
        String::from_utf8(Command::new(&exe).arg("-vV").output()?.stdout)?
    );
    let service = Service::start(
        Config::default(),
        Arc::new(Disk::open("cache").await?),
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
    let sources: BTreeMap<String, String> = serde_json::from_slice(&fs::read("manifest.json")?)?;
    let indexed: BTreeMap<String, Bytes> = sources
        .into_iter()
        .map(|(n, b)| (n, b.into_bytes().into()))
        .collect();
    let base = Program::new(indexed, [0; 32])?;
    let snapshot = || -> Result<Snapshot> {
        let leaf = Function::new("leaf", fs::read("leaf.rs")?.into(), [0; 32])?;
        let mut id = blake3::Hasher::new();
        id.update(b"edit-v1");
        id.update(&base.id());
        id.update(leaf.source());
        Ok(Edit {
            base: base.clone(),
            leaf,
            id: id.finalize().into(),
        }
        .into())
    };
    // Pay for the first exec and LLJIT setup once per host.
    let warm = Instant::now();
    images.prewarm().await?;
    println!("factory {}", warm.elapsed().as_nanos());
    println!("ready");
    for line in io::stdin().lock().lines() {
        let mode = line?;
        let start = Instant::now();
        let stats = client.stats();
        let initial = (stats.emits.load(Relaxed), stats.native_hits.load(Relaxed));
        let program = snapshot()?;
        let snapshot_ns = start.elapsed().as_nanos();
        if mode == "seed" {
            let leaf = program.get("leaf").await?;
            for f in base
                .functions()
                .filter(|f| !f.name().starts_with("cold"))
                .chain([&leaf])
            {
                let obj = client.request(f.clone(), Priority::Demand).await?;
                fs::write(format!("hot/{}.o", f.name()), obj)?;
            }
            println!("seeded");
            continue;
        }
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

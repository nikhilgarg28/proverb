//! Replay the logical point requests captured by disk_first. Synthetic values
//! preserve sizes and key equality. This checks semantics, not concurrency.
use anyhow::{Context, Result, ensure};
use jitter::{
    Bytes, Key,
    store::{Batch, Kv, Lmdb, Store},
};
use std::{
    collections::{HashMap, HashSet},
    time::Instant,
};

#[derive(serde::Deserialize)]
struct Capture {
    trace: HashMap<String, Vec<Event>>,
}
#[derive(serde::Deserialize)]
struct Event {
    op: String,
    key: String,
    size: Option<usize>,
}
fn payload(key: Key, n: usize) -> Result<Bytes> {
    ensure!(n <= 64 * 1024 * 1024, "oversize trace record");
    let mut bytes = vec![0; n];
    blake3::Hasher::new()
        .update(&key)
        .finalize_xof()
        .fill(&mut bytes);
    Ok(bytes.into())
}

async fn replay(db: &dyn Kv, events: &[Event]) -> Result<()> {
    let mut seen = HashSet::new();
    let mut seed = Batch::default();
    let mut requests = vec![];
    for e in events {
        let key: Key = blake3::Hash::from_hex(&e.key)?.into();
        let value = e.size.map(|len| payload(key, len)).transpose()?;
        if seen.insert(key)
            && e.op == "get"
            && let Some(v) = &value
        {
            seed.puts.push((key, v.clone()));
        }
        requests.push((e.op.as_str(), key, value));
    }
    ensure!(db.commit(seed).await?, "cannot seed replay");
    let start = Instant::now();
    let mut hits = 0;
    let mut writes = 0;
    for (op, key, value) in requests {
        match op {
            "get" => {
                let got = db.get(key).await?;
                ensure!(
                    got == value,
                    "replay mismatch at {}",
                    blake3::Hash::from_bytes(key)
                );
                hits += usize::from(got.is_some());
            }
            "put" => {
                db.put(key, value.context("missing value length")?).await?;
                writes += 1;
            }
            _ => anyhow::bail!("bad opcode"),
        }
    }
    println!(
        "{} requests, {hits} hits, {writes} writes in {:?}",
        events.len(),
        start.elapsed()
    );
    Ok(())
}

#[tokio::main(flavor = "current_thread")]
async fn main() -> Result<()> {
    let file = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "Jitter-LMDB.json".into());
    let data: Capture = serde_json::from_slice(&std::fs::read(file)?)?;
    for name in ["edit", "repeat"] {
        let dir = tempfile::tempdir()?;
        // SAFETY: unique local temporary directory exclusively for replay.
        let db = unsafe { Lmdb::open(dir.path()).await? };
        print!("{name}  ");
        replay(&db, data.trace.get(name).context("missing workload")?).await?;
    }
    Ok(())
}

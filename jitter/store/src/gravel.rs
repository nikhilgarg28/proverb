//! Independent, immutable artifacts in a Gravel database on disk.
use crate::{Bytes, Key, LIMIT, Store, decode_record, hash};
use ::gravel::{CacheLimits, DBOptions, IoBackend, ShardOptions, ShardedDB};
use anyhow::{Context, Result, ensure};
use async_trait::async_trait;
use bytes::Bytes as Buffer;
use std::{
    fs::{File, TryLockError},
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering::Relaxed},
    time::{Duration, Instant},
};
use tokio::sync::RwLock;

const SHARDS: usize = 4;
/// The threads that own them.
const OWNERS: usize = 2;
/// What all shards hold in memory and in their logs before they write a run.
const MEMTABLES: u64 = 64 << 20;
/// Runs of one shard, each of which a lookup may have to ask.
const RUNS: usize = 64;
/// To replay thousands of small records from its log makes the next process
/// slow to start, so a process that wrote that many leaves runs behind.
const BULK: u64 = 8192;

/// One process at a time can have a database open.
pub struct Gravel {
    root: PathBuf,
    /// The file that says so, to see whether the database is still there.
    lock: File,
    budget: u64,
    /// Only shutdown takes the write side. Reads and publications share it.
    db: RwLock<Option<ShardedDB>>,
    /// Since it was opened.
    records: AtomicU64,
    /// Since it was opened or last trimmed.
    bytes: AtomicU64,
    stats: Counters,
}

#[derive(Default)]
struct Counters {
    read_batches: AtomicU64,
    reads: AtomicU64,
    hits: AtomicU64,
    puts: AtomicU64,
    batches: AtomicU64,
    payload_bytes: AtomicU64,
    pinned_bytes: AtomicU64,
    read_ns: AtomicU64,
    write_ns: AtomicU64,
    errors: AtomicU64,
}

#[derive(Debug, Default)]
pub struct GravelStats {
    pub read_batches: u64,
    pub reads: u64,
    pub hits: u64,
    pub puts: u64,
    pub batches: u64,
    pub payload_bytes: u64,
    pub pinned_bytes: u64,
    pub read_ns: u64,
    pub write_ns: u64,
    pub errors: u64,
}

fn spent(ns: &AtomicU64, since: Instant) {
    ns.fetch_add(since.elapsed().as_nanos() as u64, Relaxed);
}

impl Gravel {
    /// Open the database in a private folder of a local file system. Another
    /// process that still has it open gets `patience` to finish. If the
    /// folder is damaged, or someone deleted a part of it, this begins a new
    /// database. [`trim`] keeps it to `budget` bytes.
    ///
    /// Its owners read files themselves, which saves a thread handoff for
    /// data that is in memory already. A cold read holds up what else waits
    /// for that owner.
    ///
    /// [`trim`]: Self::trim
    pub async fn open(root: impl AsRef<Path>, budget: u64, patience: Duration) -> Result<Self> {
        // The name holds what determines where a key is.
        let root = root.as_ref().join("gravel-4-v1");
        let mut dir = tokio::fs::DirBuilder::new();
        dir.recursive(true);
        #[cfg(unix)]
        dir.mode(0o700);
        let mut storage = DBOptions::new(root.clone(), 3, MEMTABLES / SHARDS as u64, 8);
        storage.cache_limits = Some(CacheLimits {
            max_runs: RUNS,
            max_bytes: budget.max(1),
        });
        let mut options = ShardOptions::new(storage, OWNERS);
        options.shards = SHARDS;
        options.lazy_open = true;
        options.io = IoBackend::Inline;
        let (start, mut anew) = (Instant::now(), false);
        let db = loop {
            dir.create(&root).await?;
            match ShardedDB::open(options.clone()).await {
                Err(e) if is_locked(&e) && start.elapsed() < patience => {
                    tokio::time::sleep(Duration::from_millis(2)).await;
                }
                Err(e) if !is_locked(&e) && !anew => {
                    anew = true;
                    tokio::fs::remove_dir_all(&root).await?;
                }
                opened => break opened?,
            }
        };
        Ok(Self {
            lock: File::open(root.join("LOCK"))?,
            root,
            budget,
            db: RwLock::new(Some(db)),
            records: 0.into(),
            bytes: 0.into(),
            stats: Counters::default(),
        })
    }

    /// Whether nobody took its folder away.
    pub fn is_there(&self) -> bool {
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            let at_path = std::fs::metadata(self.root.join("LOCK"));
            let ours = self.lock.metadata();
            matches!((at_path, ours), (Ok(a), Ok(b)) if (a.dev(), a.ino()) == (b.dev(), b.ino()))
        }
        #[cfg(not(unix))]
        self.root.is_dir()
    }

    /// Recover the shards that exist, for a caller that will read from most
    /// of them. A shard that fails to says so when it is read.
    pub async fn prepare(self: std::sync::Arc<Self>) {
        let mut probes = tokio::task::JoinSet::new();
        for shard in 0..SHARDS {
            let cache = self.clone();
            probes.spawn(async move {
                if let Some(db) = cache.db.read().await.as_ref() {
                    let _ = db.run_stats(shard).await;
                }
            });
        }
        while probes.join_next().await.is_some() {}
    }

    /// Remove what was read or written longest ago, in whole runs, if the
    /// database has outgrown its budget.
    pub async fn trim(&self) -> Result<()> {
        let guard = self.db.read().await;
        let db = guard.as_ref().context("Gravel cache closed")?;
        // What is in no run yet, or in one since.
        let mut size = self.bytes.load(Relaxed).min(MEMTABLES);
        for shard in 0..SHARDS {
            let runs = db.run_stats(shard).await?;
            size += runs.iter().map(|run| run.file_bytes).sum::<u64>();
        }
        if size > self.budget {
            db.trim_to_size(self.budget / 4 * 3).await?;
            self.bytes.store(0, Relaxed);
        }
        Ok(())
    }

    /// The counts since the last call.
    pub fn take_stats(&self) -> GravelStats {
        let take = |counter: &AtomicU64| counter.swap(0, Relaxed);
        let stats = &self.stats;
        GravelStats {
            read_batches: take(&stats.read_batches),
            reads: take(&stats.reads),
            hits: take(&stats.hits),
            puts: take(&stats.puts),
            batches: take(&stats.batches),
            payload_bytes: take(&stats.payload_bytes),
            pinned_bytes: take(&stats.pinned_bytes),
            read_ns: take(&stats.read_ns),
            write_ns: take(&stats.write_ns),
            errors: take(&stats.errors),
        }
    }

    /// Close it. What was read from it stays valid.
    pub async fn shutdown(&self) -> Result<()> {
        if let Some(db) = self.db.write().await.take() {
            if self.records.load(Relaxed) >= BULK {
                db.close().await?;
            } else {
                db.shutdown().await?;
            }
        }
        Ok(())
    }

    /// Close it and delete its files.
    pub async fn delete(&self) -> Result<()> {
        // Whatever is wrong with it goes away too.
        let _ = self.shutdown().await;
        Ok(tokio::fs::remove_dir_all(&self.root).await?)
    }

    /// Never put a mutable head or a conditionally visible group here.
    /// A failure can leave some or all keys readable on a subsequent run.
    pub async fn publish(&self, puts: Vec<(Key, Bytes)>) -> Result<()> {
        if puts.is_empty() {
            return Ok(());
        }
        let start = Instant::now();
        self.stats.batches.fetch_add(1, Relaxed);
        self.stats.puts.fetch_add(puts.len() as u64, Relaxed);
        let result = self.write(puts).await;
        spent(&self.stats.write_ns, start);
        if result.is_err() {
            self.stats.errors.fetch_add(1, Relaxed);
        }
        result
    }

    async fn write(&self, puts: Vec<(Key, Bytes)>) -> Result<()> {
        let (count, mut bytes) = (puts.len() as u64, 0);
        let mut rows = Vec::with_capacity(puts.len());
        for (key, data) in puts {
            ensure!(
                data.len() as u64 <= LIMIT,
                "artifact too large for disk cache"
            );
            let mut record = Vec::with_capacity(32 + data.len());
            record.extend_from_slice(&hash(&[&key, &data]));
            record.extend_from_slice(&data);
            bytes += (key.len() + record.len()) as u64;
            rows.push((Buffer::copy_from_slice(&key), Buffer::from(record)));
        }
        let guard = self.db.read().await;
        let db = guard.as_ref().context("Gravel cache closed")?;
        db.put_many(rows).await?;
        // Still holding the read guard, so shutdown observes this batch.
        self.records.fetch_add(count, Relaxed);
        self.bytes.fetch_add(bytes, Relaxed);
        Ok(())
    }

    /// Validate a record. Only a valid one counts as a hit.
    fn decode<T>(&self, key: &Key, record: &Buffer, convert: impl FnOnce(&[u8]) -> T) -> Result<T> {
        let payload = decode_record::<&[u8]>(key, record);
        match &payload {
            Ok(payload) => {
                self.stats.hits.fetch_add(1, Relaxed);
                let bytes = payload.len() as u64;
                self.stats.payload_bytes.fetch_add(bytes, Relaxed);
            }
            Err(_) => {
                self.stats.errors.fetch_add(1, Relaxed);
            }
        }
        payload.map(convert)
    }

    /// The records of these keys, in one request for each owner. A damaged
    /// one counts as absent. If the request itself fails, the caller can
    /// still read them one by one.
    pub async fn read_many(&self, keys: &[Key]) -> Result<Vec<Option<Vec<u8>>>> {
        if keys.is_empty() {
            return Ok(Vec::new());
        }
        let start = Instant::now();
        self.stats.read_batches.fetch_add(1, Relaxed);
        self.stats.reads.fetch_add(keys.len() as u64, Relaxed);
        let points = keys.iter().map(|k| (Buffer::copy_from_slice(k), 0));
        let points = points.collect::<Vec<_>>();
        let result = async {
            let guard = self.db.read().await;
            let db = guard.as_ref().context("Gravel cache closed")?;
            let records = db.get_many(&points).await?;
            ensure!(records.len() == keys.len(), "incomplete Gravel response");
            let decode = |(key, record): (&Key, Option<Buffer>)| {
                self.decode(key, &record?, |bytes| bytes.to_vec()).ok()
            };
            Ok(keys.iter().zip(records).map(decode).collect())
        }
        .await;
        spent(&self.stats.read_ns, start);
        if result.is_err() {
            self.stats.errors.fetch_add(1, Relaxed);
        }
        result
    }

    /// Decode directly into the caller's owned buffer (Vec or Arc).
    pub async fn read<T: for<'a> From<&'a [u8]>>(&self, key: Key) -> Result<Option<T>> {
        self.read_with(key, |_, bytes| T::from(bytes)).await
    }

    /// Retain the validated payload in the owner's response buffer.
    /// The view can outlive both a replacement and database shutdown.
    pub async fn read_pinned(&self, key: Key) -> Result<Option<Buffer>> {
        self.read_with(key, |record, bytes| {
            let pinned = bytes.len() as u64;
            self.stats.pinned_bytes.fetch_add(pinned, Relaxed);
            record.slice_ref(bytes)
        })
        .await
    }

    async fn read_with<T>(
        &self,
        key: Key,
        convert: impl FnOnce(&Buffer, &[u8]) -> T,
    ) -> Result<Option<T>> {
        let start = Instant::now();
        self.stats.reads.fetch_add(1, Relaxed);
        let record = async {
            let guard = self.db.read().await;
            let db = guard.as_ref().context("Gravel cache closed")?;
            // It hashes the key once and asks the owner of its shard.
            anyhow::Ok(db.get_key(&Buffer::copy_from_slice(&key)).await?)
        }
        .await;
        let result = match record {
            Ok(Some(record)) => self
                .decode(&key, &record, |bytes| convert(&record, bytes))
                .map(Some),
            Ok(None) => Ok(None),
            Err(e) => {
                self.stats.errors.fetch_add(1, Relaxed);
                Err(e)
            }
        };
        spent(&self.stats.read_ns, start);
        result
    }
}

fn is_locked(error: &anyhow::Error) -> bool {
    let mut causes = error.chain().filter_map(|e| e.downcast_ref());
    causes.any(|e| matches!(e, TryLockError::WouldBlock))
}

#[async_trait]
impl Store for Gravel {
    async fn get(&self, key: Key) -> Result<Option<Bytes>> {
        self.read(key).await
    }
    async fn put(&self, key: Key, data: Bytes) -> Result<()> {
        self.publish(vec![(key, data)]).await
    }
    async fn put_many(&self, records: Vec<(Key, Bytes)>) -> Result<()> {
        self.publish(records).await
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;

    const NOW: Duration = Duration::ZERO;

    async fn open(dir: &tempfile::TempDir) -> Result<Gravel> {
        Gravel::open(dir.path(), 1 << 30, NOW).await
    }

    fn key(i: u64) -> Key {
        hash(&[&i.to_le_bytes()])
    }

    async fn runs(cache: &Gravel) -> Result<usize> {
        let guard = cache.db.read().await;
        let mut runs = 0;
        for shard in 0..SHARDS {
            runs += guard.as_ref().unwrap().run_stats(shard).await?.len();
        }
        Ok(runs)
    }

    #[tokio::test]
    async fn pinned_records_keep_the_validated_storage() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let cache = open(&dir).await?;
        let k = [17; 32];
        let payload = b"original";
        let record = Buffer::from([&hash(&[&k, payload])[..], payload].concat());
        let view = cache.decode(&k, &record, |bytes| record.slice_ref(bytes))?;
        assert_eq!(view.as_ptr(), record[32..].as_ptr());
        let exposed = |_: &[u8]| panic!("invalid payload exposed");
        assert!(cache.decode(&[18; 32], &record, exposed).is_err());
        cache.take_stats();
        cache.put(k, Bytes::from(&payload[..])).await?;
        let old = cache.read_pinned(k).await?.unwrap();
        cache.put(k, Bytes::from(&b"new"[..])).await?;
        assert_eq!(&cache.read_pinned(k).await?.unwrap()[..], b"new");
        assert!(cache.read_pinned([18; 32]).await?.is_none());
        let stats = cache.take_stats();
        assert_eq!((stats.pinned_bytes, stats.payload_bytes), (11, 11));
        assert_eq!(cache.take_stats().pinned_bytes, 0);
        cache.shutdown().await?;
        assert_eq!(&old[..], payload);
        assert!(cache.get(k).await.is_err());
        Ok(())
    }

    #[tokio::test]
    async fn preparing_creates_no_shard() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let cache = Arc::new(open(&dir).await?);
        cache.clone().prepare().await;
        for shard in 0..SHARDS {
            let shard = format!("gravel-4-v1/shard-{shard:05}");
            assert!(!dir.path().join(shard).exists());
        }
        let value = Bytes::from(&b"record"[..]);
        cache.put(key(1), value.clone()).await?;
        cache.shutdown().await?;
        let cache = Arc::new(open(&dir).await?);
        let keys = [key(1), key(1)];
        let (_, found) = tokio::join!(cache.clone().prepare(), cache.read_many(&keys));
        assert_eq!(found?, vec![Some(value.to_vec()); 2]);
        let stats = cache.take_stats();
        assert_eq!((stats.reads, stats.hits, stats.errors), (2, 2, 0));
        cache.shutdown().await
    }

    #[tokio::test]
    async fn a_bulk_build_leaves_runs_and_an_edit_only_its_log() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let value = Bytes::from(&b"retained"[..]);
        let cache = open(&dir).await?;
        cache.put([42; 32], value.clone()).await?;
        cache.shutdown().await?;
        let cache = open(&dir).await?;
        assert_eq!(runs(&cache).await?, 0);
        for start in [0, BULK / 2] {
            let rows = start..start + BULK / 2;
            let rows = rows.map(|i| (key(i), value.clone())).collect();
            cache.publish(rows).await?;
            assert_eq!(cache.take_stats().puts, BULK / 2);
        }
        cache.shutdown().await?;
        let cache = open(&dir).await?;
        assert_eq!(runs(&cache).await?, SHARDS);
        assert_eq!(cache.get([42; 32]).await?, Some(value.clone()));
        assert_eq!(cache.get(key(0)).await?, Some(value));
        cache.shutdown().await
    }

    #[tokio::test]
    async fn over_its_budget_it_forgets_the_oldest() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let budget = 1 << 20;
        let cache = Gravel::open(dir.path(), budget, NOW).await?;
        // They do not compress.
        let filler = |i: u64| -> Bytes { (0..512).flat_map(|n| key(i << 32 | n)).collect() };
        let groups = 0..12;
        for i in groups.clone() {
            let puts = (0..SHARDS as u64 * 4).map(|n| (key(i * 100 + n), filler(i * 100 + n)));
            cache.publish(puts.collect()).await?;
            cache.trim().await?;
        }
        let mut kept = vec![];
        for i in groups {
            let keys: Vec<_> = (0..SHARDS as u64 * 4).map(|n| key(i * 100 + n)).collect();
            kept.push(cache.read_many(&keys).await?.iter().flatten().count());
        }
        assert_eq!(kept[0], 0, "{kept:?}");
        assert_eq!(kept[11], SHARDS * 4, "{kept:?}");
        assert!(kept.is_sorted(), "{kept:?}");
        cache.shutdown().await
    }

    #[tokio::test]
    async fn batches_keep_the_positions_of_their_keys() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let cache = open(&dir).await?;
        let (a, b) = (b"abc".to_vec(), b"abcd".to_vec());
        cache
            .publish(vec![([1; 32], a[..].into()), ([2; 32], b[..].into())])
            .await?;
        let keys = [[2; 32], [1; 32], [3; 32], [1; 32]];
        let rows = cache.read_many(&keys).await?;
        assert_eq!(rows, [Some(b), Some(a.clone()), None, Some(a)]);
        assert_eq!(cache.take_stats().read_batches, 1);
        cache.shutdown().await
    }

    #[tokio::test]
    async fn the_next_process_waits_for_the_last_one() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let cache = open(&dir).await?;
        assert!(open(&dir).await.is_err());
        let patience = Duration::from_secs(60);
        let (next, ended) = tokio::join!(Gravel::open(dir.path(), 1 << 30, patience), async {
            cache.put([1; 32], b"last"[..].into()).await?;
            tokio::time::sleep(Duration::from_millis(20)).await;
            cache.shutdown().await
        });
        ended?;
        let next = next?;
        assert_eq!(next.get([1; 32]).await?.as_deref(), Some(&b"last"[..]));
        assert!(next.is_there());
        next.delete().await?;
        assert!(!next.is_there());
        let new = open(&dir).await?;
        assert!(new.is_there() && !next.is_there());
        assert_eq!(new.get([1; 32]).await?, None);
        new.shutdown().await
    }

    #[tokio::test]
    async fn a_damaged_folder_becomes_a_new_database() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let layout = dir.path().join("gravel-4-v1/SHARDS");
        for damage in [None, Some("4 shards of something else")] {
            let cache = open(&dir).await?;
            cache.put([1; 32], b"lost"[..].into()).await?;
            cache.shutdown().await?;
            match damage {
                Some(text) => std::fs::write(&layout, text)?,
                None => std::fs::remove_file(&layout)?,
            }
            let cache = open(&dir).await?;
            assert_eq!(cache.get([1; 32]).await?, None);
            // One that is in use is never damaged.
            assert!(open(&dir).await.is_err());
            assert!(cache.is_there());
            cache.shutdown().await?;
        }
        Ok(())
    }

    #[tokio::test]
    async fn a_shard_that_fails_costs_only_its_own_records() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let cache = open(&dir).await?;
        let good = [0; 32];
        let (bad, id) = {
            let db = cache.db.read().await;
            let db = db.as_ref().unwrap();
            let elsewhere = |k: &Key| db.shard_for(k) != db.shard_for(&good);
            let bad = (1..=255).map(|i| [i; 32]).find(elsewhere).unwrap();
            (bad, db.shard_for(&bad))
        };
        let blocked = dir.path().join(format!("gravel-4-v1/shard-{id:05}"));
        assert!(!blocked.exists());
        std::fs::write(&blocked, b"not a directory")?;
        let value = Bytes::from(&b"live"[..]);
        let puts = vec![(good, value.clone()), (bad, value.clone())];
        assert!(cache.publish(puts).await.is_err());
        assert_eq!(cache.get(good).await?, Some(value.clone()));
        let stats = cache.take_stats();
        assert_eq!((stats.errors, stats.payload_bytes), (1, 4));
        cache.shutdown().await?;
        std::fs::remove_file(blocked)?;
        let reopened = open(&dir).await?;
        assert_eq!(reopened.get(bad).await?, None);
        assert_eq!(reopened.get(good).await?, Some(value));
        reopened.shutdown().await
    }

    #[tokio::test]
    async fn reject_misdirected_records() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let cache = open(&dir).await?;
        let other = [7; 32];
        let key = [8; 32];
        let record = [hash(&[&other, b"payload"]).as_slice(), b"payload"].concat();
        let rows = [(Buffer::copy_from_slice(&key), record.into())];
        let guard = cache.db.read().await;
        guard.as_ref().unwrap().put_many(rows).await?;
        drop(guard);
        assert!(cache.get(key).await.is_err());
        cache.put(other, Bytes::from(&b"valid"[..])).await?;
        cache.take_stats();
        assert_eq!(
            cache.read_many(&[other, key, [9; 32], other]).await?,
            [Some(b"valid".to_vec()), None, None, Some(b"valid".to_vec())]
        );
        let s = cache.take_stats();
        assert_eq!((s.payload_bytes, s.read_batches), (10, 1));
        assert_eq!((s.reads, s.hits, s.errors), (4, 2, 1));
        cache.shutdown().await
    }
}

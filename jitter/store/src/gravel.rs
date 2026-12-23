//! Independent, immutable artifacts. A successful subset is useful after
//! partial publication. This adapter intentionally does not implement Kv.
use crate::{Bytes, Key, LIMIT, Store, decode_record, hash};
use ::gravel::{DBOptions, IoBackend, ShardOptions, ShardedDB};
use anyhow::{Context, Result, ensure};
use async_trait::async_trait;
use bytes::Bytes as Buffer;
use std::{
    path::Path,
    sync::atomic::{AtomicU64, Ordering::Relaxed},
    time::Instant,
};
use tokio::sync::RwLock;

// Per owner lifetime, independent of the request counters. Thousands of
// small records per shard make WAL replay dominate subsequent fresh edits.
// Checkpoint bulk builds once, without making a run per edit.
const SHARDS: usize = 16;
const COMPACT_SHARDS: usize = 4;
const ROWS_PER_SHARD: u64 = 2048;

pub struct Gravel {
    shards: usize,
    read_mask: AtomicU64,
    prepared: AtomicU64,
    prepare_ns: AtomicU64,
    first_response_ns: AtomicU64,
    published: AtomicU64,
    // Only shutdown takes the write side. Reads and publications share it.
    db: RwLock<Option<ShardedDB>>,
    read_batches: AtomicU64,
    reads: AtomicU64,
    hits: AtomicU64,
    puts: AtomicU64,
    batches: AtomicU64,
    read_ns: AtomicU64,
    payload_bytes: AtomicU64,
    pinned_bytes: AtomicU64,
    decode_ns: AtomicU64,
    response_ns: AtomicU64,
    write_ns: AtomicU64,
    errors: AtomicU64,
}

#[derive(Debug, Default)]
pub struct GravelStats {
    pub prepared: u64,
    pub prepare_ns: u64,
    pub first_response_ns: u64,
    /// Distinct shards read over the owner lifetime, including misses.
    pub read_shards: u32,
    pub read_batches: u64,
    pub reads: u64,
    pub hits: u64,
    pub puts: u64,
    pub batches: u64,
    pub read_ns: u64,
    pub payload_bytes: u64,
    pub pinned_bytes: u64,
    pub decode_ns: u64,
    pub response_ns: u64,
    pub write_ns: u64,
    pub errors: u64,
}

impl Gravel {
    /// One owner process per private cache root. Logical shards persist
    /// across invocations, independently of the number of worker threads.
    pub async fn open(root: impl AsRef<Path>, workers: usize) -> Result<Self> {
        Self::open_layout(
            &root.as_ref().join("gravel-v1"),
            workers,
            SHARDS,
            IoBackend::Auto,
        )
        .await
    }

    /// For short-lived clients using at most four workers with a resident
    /// local cache. Owner-local reads avoid an extra blocking pool handoff.
    /// A cold read can stall other requests on that owner. Keep the
    /// physical layout separate so a previous wide cache can still be
    /// opened with `open` without reinterpreting any keys.
    pub async fn open_compact(root: impl AsRef<Path>, workers: usize) -> Result<Self> {
        Self::open_layout(
            &root.as_ref().join("gravel-4-v1"),
            workers,
            COMPACT_SHARDS,
            IoBackend::Inline,
        )
        .await
    }

    async fn open_layout(
        path: &Path,
        workers: usize,
        shards: usize,
        io: IoBackend,
    ) -> Result<Self> {
        let mut dir = tokio::fs::DirBuilder::new();
        dir.recursive(true);
        #[cfg(unix)]
        dir.mode(0o700);
        dir.create(path).await?;
        let mut options = ShardOptions::new(
            DBOptions::new(path.to_owned(), 3, (64 << 20) / shards as u64, 8),
            workers,
        );
        options.shards = shards;
        options.lazy_open = true;
        options.io = io;
        let db = ShardedDB::open(options).await?;
        Ok(Self {
            db: RwLock::new(Some(db)),
            shards,
            read_mask: 0.into(),
            prepared: 0.into(),
            prepare_ns: 0.into(),
            first_response_ns: 0.into(),
            published: 0.into(),
            read_batches: 0.into(),
            reads: 0.into(),
            hits: 0.into(),
            puts: 0.into(),
            batches: 0.into(),
            read_ns: 0.into(),
            payload_bytes: 0.into(),
            pinned_bytes: 0.into(),
            decode_ns: 0.into(),
            response_ns: 0.into(),
            write_ns: 0.into(),
            errors: 0.into(),
        })
    }

    /// For wide restores only. Queue metadata probes on the existing owners.
    /// Missing shards stay absent. An unsuccessful probe leaves normal
    /// on-demand error handling and retry in charge.
    pub async fn prepare(self: std::sync::Arc<Self>) {
        let start = Instant::now();
        let mut probes = tokio::task::JoinSet::new();
        for shard in 0..self.shards {
            let cache = self.clone();
            probes.spawn(async move {
                let guard = cache.db.read().await;
                if let Some(db) = guard.as_ref()
                    && db.run_stats(shard).await.is_ok()
                {
                    cache.prepared.fetch_add(1, Relaxed);
                }
            });
        }
        while probes.join_next().await.is_some() {}
        self.prepare_ns
            .fetch_add(start.elapsed().as_nanos() as u64, Relaxed);
    }

    // Count the whole response once if any shard in this request was
    // previously unread. Speculative probes never set these bits.
    fn demand(&self, db: &ShardedDB, keys: &[Key]) -> bool {
        // Once all shards have seen a read, skip diagnostic hashing even
        // for wide batches on the cold publication path.
        if self.read_mask.load(Relaxed) == (1 << self.shards) - 1 {
            return false;
        }
        let mask = keys.iter().fold(0u64, |m, k| m | (1 << db.shard_for(k)));
        mask & !self.read_mask.fetch_or(mask, Relaxed) != 0
    }

    fn response(&self, sent: Instant, first: bool) {
        let ns = sent.elapsed().as_nanos() as u64;
        self.response_ns.fetch_add(ns, Relaxed);
        if first {
            self.first_response_ns.fetch_add(ns, Relaxed);
        }
    }

    /// Consume request counters at a quiescent boundary. Work can overlap.
    /// The owner lifetime read mask survives this reset.
    pub fn take_stats(&self) -> GravelStats {
        GravelStats {
            prepared: self.prepared.swap(0, Relaxed),
            prepare_ns: self.prepare_ns.swap(0, Relaxed),
            first_response_ns: self.first_response_ns.swap(0, Relaxed),
            read_shards: self.read_mask.load(Relaxed).count_ones(),
            read_batches: self.read_batches.swap(0, Relaxed),
            reads: self.reads.swap(0, Relaxed),
            hits: self.hits.swap(0, Relaxed),
            puts: self.puts.swap(0, Relaxed),
            batches: self.batches.swap(0, Relaxed),
            read_ns: self.read_ns.swap(0, Relaxed),
            payload_bytes: self.payload_bytes.swap(0, Relaxed),
            pinned_bytes: self.pinned_bytes.swap(0, Relaxed),
            decode_ns: self.decode_ns.swap(0, Relaxed),
            response_ns: self.response_ns.swap(0, Relaxed),
            write_ns: self.write_ns.swap(0, Relaxed),
            errors: self.errors.swap(0, Relaxed),
        }
    }

    /// Checkpoint bulk publications. For small edits only sync active WALs.
    pub async fn shutdown(&self) -> Result<()> {
        if let Some(db) = self.db.write().await.take() {
            if self.published.load(Relaxed) >= self.shards as u64 * ROWS_PER_SHARD {
                db.close().await?;
            } else {
                db.shutdown().await?;
            }
        }
        Ok(())
    }

    /// Never put a mutable head or a conditionally visible group here.
    /// A failure can leave some or all keys readable on a subsequent run.
    pub async fn publish(&self, puts: Vec<(Key, Bytes)>) -> Result<()> {
        if puts.is_empty() {
            return Ok(());
        }
        let start = Instant::now();
        self.batches.fetch_add(1, Relaxed);
        self.puts.fetch_add(puts.len() as u64, Relaxed);
        let result = async {
            let mut rows = Vec::with_capacity(puts.len());
            for (key, data) in puts {
                ensure!(
                    data.len() as u64 <= LIMIT,
                    "artifact too large for disk cache"
                );
                let mut record = Vec::with_capacity(32 + data.len());
                record.extend_from_slice(&hash(&[&key, &data]));
                record.extend_from_slice(&data);
                rows.push((Buffer::copy_from_slice(&key), Buffer::from(record)));
            }
            let count = rows.len() as u64;
            let guard = self.db.read().await;
            guard
                .as_ref()
                .context("Gravel cache closed")?
                .put_many(rows)
                .await?;
            // Still holding the read guard, so shutdown observes this batch.
            self.published.fetch_add(count, Relaxed);
            Ok(())
        }
        .await;
        self.write_ns
            .fetch_add(start.elapsed().as_nanos() as u64, Relaxed);
        if result.is_err() {
            self.errors.fetch_add(1, Relaxed);
        }
        result
    }
    // Include checksum validation and conversion into the requested
    // owned type. Only successful rows contribute payload bytes.
    fn decode<T>(&self, key: &Key, record: &Buffer, convert: impl FnOnce(&[u8]) -> T) -> Result<T> {
        let start = Instant::now();
        let result = decode_record::<&[u8]>(key, record).map(convert);
        self.decode_ns
            .fetch_add(start.elapsed().as_nanos() as u64, Relaxed);
        if result.is_ok() {
            self.payload_bytes
                .fetch_add((record.len() - 32) as u64, Relaxed);
        }
        result
    }

    /// Submit one request per owner. A bad envelope invalidates only its
    /// row. A failed transport leaves the caller free to retry point reads.
    pub async fn read_many(&self, keys: &[Key]) -> Result<Vec<Option<Vec<u8>>>> {
        self.batch(keys, usize::MAX).await
    }

    async fn batch<T: for<'a> From<&'a [u8]>>(
        &self,
        keys: &[Key],
        max_bytes: usize,
    ) -> Result<Vec<Option<T>>> {
        if keys.is_empty() {
            return Ok(Vec::new());
        }
        let start = Instant::now();
        self.read_batches.fetch_add(1, Relaxed);
        self.reads.fetch_add(keys.len() as u64, Relaxed);
        let result = async {
            let points = keys
                .iter()
                .map(|k| (Buffer::copy_from_slice(k), 0))
                .collect::<Vec<_>>();
            let guard = self.db.read().await;
            let db = guard.as_ref().context("Gravel cache closed")?;
            let first = self.demand(db, keys);
            let sent = Instant::now();
            let records = db.get_many(&points).await;
            self.response(sent, first);
            let records = records?;
            ensure!(records.len() == keys.len(), "incomplete Gravel response");
            Ok(keys
                .iter()
                .zip(records)
                .map(|(k, r)| {
                    match self.decode(k, &r?, |bytes| {
                        (bytes.len() <= max_bytes).then(|| T::from(bytes))
                    }) {
                        Ok(data) => {
                            self.hits.fetch_add(1, Relaxed);
                            data
                        }
                        Err(_) => {
                            self.errors.fetch_add(1, Relaxed);
                            None
                        }
                    }
                })
                .collect())
        }
        .await;
        self.read_ns
            .fetch_add(start.elapsed().as_nanos() as u64, Relaxed);
        if result.is_err() {
            self.errors.fetch_add(1, Relaxed);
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
            self.pinned_bytes.fetch_add(bytes.len() as u64, Relaxed);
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
        self.reads.fetch_add(1, Relaxed);
        let result = async {
            let guard = self.db.read().await;
            let db = guard.as_ref().context("Gravel cache closed")?;
            // get_key hashes once and queues directly on the shard owner.
            let first = self.demand(db, &[key]);
            let lookup = Buffer::copy_from_slice(&key);
            let sent = Instant::now();
            let response = db.get_key(&lookup).await;
            self.response(sent, first);
            response?
                .map(|record| self.decode(&key, &record, |bytes| convert(&record, bytes)))
                .transpose()
        }
        .await;
        self.read_ns
            .fetch_add(start.elapsed().as_nanos() as u64, Relaxed);
        match &result {
            Ok(Some(_)) => {
                self.hits.fetch_add(1, Relaxed);
            }
            Err(_) => {
                self.errors.fetch_add(1, Relaxed);
            }
            _ => {}
        }
        result
    }
}
#[async_trait]
impl Store for Gravel {
    async fn preload(&self, keys: &[Key], max_bytes: usize) -> Result<Vec<Option<Bytes>>> {
        self.batch(keys, max_bytes).await
    }
    async fn get(&self, key: Key) -> Result<Option<Bytes>> {
        self.read(key).await
    }
    async fn put(&self, key: Key, data: Bytes) -> Result<()> {
        self.publish(vec![(key, data)]).await
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[tokio::test]
    async fn pinned_records_keep_the_validated_storage() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let cache = Gravel::open(dir.path(), 1).await?;
        let k = [17; 32];
        let payload = b"original";
        let record = Buffer::from([&hash(&[&k, payload])[..], payload].concat());
        let view = cache.decode(&k, &record, |bytes| record.slice_ref(bytes))?;
        assert_eq!(view.as_ptr(), record[32..].as_ptr());
        assert!(
            cache
                .decode(&[18; 32], &record, |_| panic!("invalid payload exposed"))
                .is_err()
        );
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
        Ok(())
    }

    #[tokio::test]
    async fn preparation_preserves_lazy_creation_and_demand_accounting() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let cache = std::sync::Arc::new(Gravel::open(dir.path(), 2).await?);
        cache.clone().prepare().await;
        let stats = cache.take_stats();
        assert_eq!(stats.prepared, SHARDS as u64);
        assert_eq!((stats.read_shards, stats.reads, stats.puts), (0, 0, 0));
        for shard in 0..SHARDS {
            assert!(
                !dir.path()
                    .join(format!("gravel-v1/shard-{shard:05}"))
                    .exists()
            );
        }
        let key = [42; 32];
        let value = Bytes::from(&b"record"[..]);
        cache.put(key, value.clone()).await?;
        cache.shutdown().await?;
        let cache = std::sync::Arc::new(Gravel::open(dir.path(), 1).await?);
        let keys = [key, key];
        let (_, first) = tokio::join!(cache.clone().prepare(), cache.read_many(&keys));
        assert_eq!(first?, vec![Some(value.to_vec()); 2]);
        let stats = cache.take_stats();
        assert_eq!((stats.read_shards, stats.reads, stats.hits), (1, 2, 2));
        assert_eq!(stats.first_response_ns, stats.response_ns);
        assert_eq!(cache.get(key).await?, Some(value));
        let stats = cache.take_stats();
        assert_eq!(
            (stats.read_shards, stats.prepared, stats.first_response_ns),
            (1, 0, 0)
        );
        cache.shutdown().await
    }

    #[tokio::test]
    async fn compact_and_wide_roots_keep_distinct_routing_across_worker_changes() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let key = [41; 32];
        let wide = Gravel::open(dir.path(), 2).await?;
        wide.put(key, Bytes::from(&b"wide"[..])).await?;
        wide.shutdown().await?;
        let compact = Gravel::open_compact(dir.path(), 1).await?;
        assert_eq!(compact.get(key).await?, None);
        compact.put(key, Bytes::from(&b"small"[..])).await?;
        compact.shutdown().await?;
        let compact = std::sync::Arc::new(Gravel::open_compact(dir.path(), 2).await?);
        compact.clone().prepare().await;
        assert_eq!(compact.take_stats().prepared, COMPACT_SHARDS as u64);
        assert_eq!(compact.get(key).await?.as_deref(), Some(&b"small"[..]));
        compact.shutdown().await?;
        let wide = Gravel::open(dir.path(), 1).await?;
        assert_eq!(wide.get(key).await?.as_deref(), Some(&b"wide"[..]));
        wide.shutdown().await
    }

    #[tokio::test]
    async fn compact_reads_existing_runs_on_the_owner_and_keeps_pinned_versions() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("gravel-4-v1");
        let old = Gravel::open_layout(&path, 1, COMPACT_SHARDS, IoBackend::Auto).await?;
        let key = [37; 32];
        old.put(key, Bytes::from(&b"first"[..])).await?;
        old.db.read().await.as_ref().unwrap().flush().await?;
        old.shutdown().await?;

        let cache = Gravel::open_compact(dir.path(), 2).await?;
        {
            let guard = cache.db.read().await;
            let db = guard.as_ref().unwrap();
            assert_eq!(db.io_backends(), &[IoBackend::Inline; 2]);
            assert!(!db.run_stats(db.shard_for(&key)).await?.is_empty());
        }
        let pinned = cache.read_pinned(key).await?.unwrap();
        assert_eq!(
            cache.read_many(&[key, [38; 32], key]).await?,
            [Some(b"first".to_vec()), None, Some(b"first".to_vec())]
        );
        cache.put(key, Bytes::from(&b"second"[..])).await?;
        cache.shutdown().await?;
        assert_eq!(&pinned[..], b"first");
        let reopened = Gravel::open_layout(&path, 1, COMPACT_SHARDS, IoBackend::Auto).await?;
        assert_eq!(reopened.get(key).await?.as_deref(), Some(&b"second"[..]));
        reopened.shutdown().await
    }

    #[tokio::test]
    async fn checkpoint_bulk_across_stats_resets_but_keep_edits_in_wal() -> Result<()> {
        for shards in [SHARDS, COMPACT_SHARDS] {
            let dir = tempfile::tempdir()?;
            let key = [42; 32];
            let value = Bytes::from(&b"retained"[..]);
            let bulk_rows = shards as u64 * ROWS_PER_SHARD;
            let first = Gravel::open_layout(dir.path(), 1, shards, IoBackend::Auto).await?;
            first.put(key, value.clone()).await?;
            first.shutdown().await?;
            let bulk = Gravel::open_layout(dir.path(), 2, shards, IoBackend::Auto).await?;
            async fn has_run(cache: &Gravel, key: &Key) -> bool {
                let guard = cache.db.read().await;
                let db = guard.as_ref().unwrap();
                !db.run_stats(db.shard_for(key)).await.unwrap().is_empty()
            }
            assert!(!has_run(&bulk, &key).await);
            for start in [0, bulk_rows / 2] {
                let rows = (start..start + bulk_rows / 2)
                    .map(|i| {
                        let mut k = [0; 32];
                        k[..8].copy_from_slice(&i.to_le_bytes());
                        (k, value.clone())
                    })
                    .collect();
                bulk.publish(rows).await?;
                assert_eq!(bulk.take_stats().puts, bulk_rows / 2);
            }
            bulk.shutdown().await?;
            let reopened = Gravel::open_layout(dir.path(), 1, shards, IoBackend::Auto).await?;
            assert!(has_run(&reopened, &key).await);
            assert_eq!(reopened.get(key).await?, Some(value.clone()));
            assert_eq!(reopened.get([0; 32]).await?, Some(value));
            reopened.shutdown().await?;
        }
        Ok(())
    }

    #[tokio::test]
    async fn preload_keeps_positions_and_filters_oversize_objects() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let cache = Gravel::open_compact(dir.path(), 2).await?;
        let small = Bytes::from(&b"abc"[..]);
        cache
            .publish(vec![
                ([1; 32], small.clone()),
                ([2; 32], Bytes::from(&b"abcd"[..])),
            ])
            .await?;
        let rows = cache
            .preload(&[[2; 32], [1; 32], [3; 32], [1; 32]], 3)
            .await?;
        assert_eq!(rows, vec![None, Some(small.clone()), None, Some(small)]);
        assert_eq!(cache.take_stats().read_batches, 1);
        cache.shutdown().await
    }

    #[tokio::test]
    async fn lazy_open_partial_batches_and_wal_handoff() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let cache = Gravel::open(dir.path(), 2).await?;
        let root = dir.path().join("gravel-v1");
        assert!(Gravel::open(dir.path(), 1).await.is_err());
        let good = [0; 32];
        let (bad, id) = {
            let db = cache.db.read().await;
            let db = db.as_ref().unwrap();
            let id = db.shard_for(&good);
            (1..=255)
                .map(|i| [i; 32])
                .map(|k| (k, db.shard_for(&k)))
                .find(|(_, shard)| *shard != id)
                .unwrap()
        };
        let blocked = root.join(format!("shard-{id:05}"));
        assert!(!blocked.exists());
        std::fs::write(&blocked, b"not a directory")?;
        let value = Bytes::from(&b"live"[..]);
        assert!(
            cache
                .publish(vec![(good, value.clone()), (bad, value.clone())])
                .await
                .is_err()
        );
        assert_eq!(cache.get(good).await?, Some(value.clone()));
        let stats = cache.take_stats();
        assert_eq!((stats.errors, stats.payload_bytes), (1, 4));
        assert_eq!(cache.take_stats().payload_bytes, 0);
        cache.shutdown().await?;
        assert!(cache.get(good).await.is_err());
        std::fs::remove_file(blocked)?;
        let reopened = Gravel::open(dir.path(), 1).await?;
        assert_eq!(reopened.get(bad).await?, None);
        assert_eq!(reopened.get(good).await?, Some(value));
        reopened.shutdown().await
    }

    #[tokio::test]
    async fn reject_misdirected_records() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let cache = Gravel::open(dir.path(), 1).await?;
        let other = [7; 32];
        let key = [8; 32];
        let record = [hash(&[&other, b"payload"]).as_slice(), b"payload"].concat();
        cache
            .db
            .read()
            .await
            .as_ref()
            .unwrap()
            .put_many([(Buffer::copy_from_slice(&key), record.into())])
            .await?;
        assert!(cache.get(key).await.is_err());
        cache.put(other, Bytes::from(&b"valid"[..])).await?;
        cache.take_stats();
        assert_eq!(
            cache.read_many(&[other, key, [9; 32], other]).await?,
            [Some(b"valid".to_vec()), None, None, Some(b"valid".to_vec())]
        );
        let s = cache.take_stats();
        assert_eq!(s.payload_bytes, 10);
        assert!(s.decode_ns + s.response_ns <= s.read_ns);
        assert_eq!((s.read_batches, s.reads, s.hits, s.errors), (1, 4, 2, 1));
        cache.shutdown().await
    }
}

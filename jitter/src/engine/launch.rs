//! One speculative read batch for a cold image. A hint only names keys
//! worth reading. The current revision still resolves every demand and
//! checks the object's imports before giving the bytes to the linker.
use super::{Bytes, Key, Store, Workers};
use std::sync::{Arc, Mutex, OnceLock, atomic::Ordering::Relaxed};

const LIMIT: usize = 16;
const MAX_OBJECT: usize = 64 * 1024;

struct Batch {
    requested: Vec<Key>,
    objects: Vec<(Key, Bytes)>,
}

pub(super) struct Window {
    pub compiler: String,
    pub backend: String,
    batch: OnceLock<Batch>,
    // None closes the window to clients that outlive the first run.
    observed: Mutex<Option<Vec<Key>>>,
}

impl Window {
    pub fn lookup(&self, key: Key) -> Option<Bytes> {
        let (_, bytes) = self.batch.get()?.objects.iter().find(|(k, _)| *k == key)?;
        Some(bytes.clone())
    }

    pub fn record(&self, key: Key, size: usize) {
        if size <= MAX_OBJECT
            && let Some(keys) = self.observed.lock().unwrap().as_mut()
            && keys.len() < LIMIT
            && !keys.contains(&key)
        {
            keys.push(key);
        }
    }
}

pub(super) struct Launch {
    key: Key,
    window: Arc<Window>,
    task: tokio::task::JoinHandle<()>,
}

impl Drop for Launch {
    fn drop(&mut self) {
        self.task.abort();
    }
}

impl Launch {
    pub fn start(workers: &Workers, key: Key) -> (Self, Arc<Window>) {
        let window = Arc::new(Window {
            compiler: workers.compiler.identity().into(),
            backend: workers.backend.identity().into(),
            batch: Default::default(),
            observed: Mutex::new(Some(Vec::new())),
        });
        let reader = window.clone();
        let store = workers.store.clone();
        let stats = workers.stats.clone();
        let task = workers.host.spawn(async move {
            let Ok(Some(bytes)) = store.get(key).await else {
                return;
            };
            let (keys, tail) = bytes.as_chunks::<32>();
            if !tail.is_empty() || keys.is_empty() || keys.len() > LIMIT {
                return;
            }
            stats.preload_reads.fetch_add(keys.len() as u64, Relaxed);
            let Ok(rows) = store.preload(keys, MAX_OBJECT).await else {
                return;
            };
            if rows.len() != keys.len() {
                return;
            }
            let objects = keys
                .iter()
                .copied()
                .zip(rows)
                .filter_map(|(key, row)| Some((key, row.filter(|v| v.len() <= MAX_OBJECT)?)))
                .collect();
            let _ = reader.batch.set(Batch {
                requested: keys.to_vec(),
                objects,
            });
        });
        (
            Self {
                key,
                window: window.clone(),
                task,
            },
            window,
        )
    }

    pub async fn cancel(&mut self) {
        self.task.abort();
        let _ = (&mut self.task).await;
    }

    pub async fn finish(mut self, store: &dyn Store) {
        self.cancel().await;
        let keys = self
            .window
            .observed
            .lock()
            .unwrap()
            .take()
            .unwrap_or_default();
        if !keys.is_empty() && self.window.batch.get().is_none_or(|b| b.requested != keys) {
            // Concurrent launches may overwrite a hint in any order.
            // A failed write only costs future speculative hits.
            let _ = store.put(self.key, keys.as_flattened().into()).await;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Config, Priority, Service, demo, store::Memory};
    use anyhow::Result;
    use std::{sync::atomic::AtomicBool, time::Duration};

    #[derive(Default)]
    struct Cache {
        inner: Memory,
        corrupt: AtomicBool,
    }

    #[async_trait::async_trait]
    impl Store for Cache {
        async fn get(&self, key: Key) -> Result<Option<Bytes>> {
            self.inner.get(key).await
        }
        async fn put(&self, key: Key, bytes: Bytes) -> Result<()> {
            self.inner.put(key, bytes).await
        }
        async fn preload(&self, keys: &[Key], _: usize) -> Result<Vec<Option<Bytes>>> {
            let mut rows = Vec::new();
            for &key in keys {
                rows.push(if self.corrupt.load(Relaxed) {
                    Some(Bytes::from(&b"broken"[..]))
                } else {
                    self.get(key).await?
                });
            }
            Ok(rows)
        }
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn hints_never_replace_current_function_identity_or_object_validation() -> Result<()> {
        let cache = Arc::new(Cache::default());
        let mut hint = None;
        for (body, corrupt, expected) in [
            (1, false, (0, 0, 1)),
            (1, false, (1, 1, 0)),
            (1, true, (1, 0, 0)),
            (2, false, (1, 0, 1)),
            (2, false, (0, 0, 0)),
        ] {
            if let Some(key) = hint.take() {
                cache.put(key, Bytes::from(&b"truncated"[..])).await?;
            }
            cache.corrupt.store(corrupt, Relaxed);
            let mut service = Service::start_on_host(
                Config::default(),
                cache.clone(),
                Arc::new(demo::compiler()),
                Arc::new(demo::Native),
            )?;
            service.preload([7; 32]);
            let launch = service.launch.as_ref().unwrap();
            tokio::time::timeout(Duration::from_secs(3), async {
                while !launch.task.is_finished() {
                    tokio::task::yield_now().await;
                }
            })
            .await?;
            let client = service.client();
            let f = demo::program(&format!("main = add {body}"))?
                .get("main")
                .unwrap();
            let obj = client.request(f, Priority::Demand).await?;
            assert_ne!(obj.as_ref(), b"broken");
            let stats = client.stats();
            assert_eq!(
                (
                    stats.preload_reads.load(Relaxed),
                    stats.preload_hits.load(Relaxed),
                    stats.compiles.load(Relaxed)
                ),
                expected
            );
            assert_eq!(stats.emits.load(Relaxed), expected.2);
            if expected.2 == 0 {
                assert_eq!(stats.native_hits.load(Relaxed), 1);
            }
            if body == 2 {
                hint = Some(launch.key);
            }
            service.finish_preload().await;
            assert!(client.window.upgrade().is_none());
            service.shutdown().await?;
        }
        Ok(())
    }

    #[test]
    fn history_is_bounded_unique_and_excludes_large_objects() {
        let window = Window {
            compiler: String::new(),
            backend: String::new(),
            batch: Default::default(),
            observed: Mutex::new(Some(Vec::new())),
        };
        window.record([255; 32], MAX_OBJECT + 1);
        for i in 0..=LIMIT {
            window.record([i as u8; 32], MAX_OBJECT);
            window.record([i as u8; 32], 1);
        }
        let keys = window.observed.into_inner().unwrap().unwrap();
        assert_eq!(keys, (0..LIMIT).map(|i| [i as u8; 32]).collect::<Vec<_>>());
    }
}

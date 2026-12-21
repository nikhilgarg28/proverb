//! Keep a bounded hot set of templates. Eviction never retargets live tests.
use super::factory::{Launch, Starting};
use super::{Factory, Image, Limits, Pool};
use crate::{Key, Revision, Snapshot, hash};
use anyhow::{Context, Result, ensure};
use std::{
    collections::VecDeque,
    sync::{Arc, Mutex},
};
use tokio::sync::OnceCell;

type Slot = Arc<OnceCell<Arc<Image>>>;

/// A process-local LRU for one pool, launch configuration and set of roots.
/// Pin an image with its Arc while running a batch. On saturation the caller
/// can release another batch or defer admission without blocking the runtime.
pub struct ImageCache {
    pool: Pool,
    capacity: usize,
    roots: Vec<String>,
    limits: Limits,
    entries: Mutex<VecDeque<(Key, Slot)>>,
    factory: ImageFactory,
}

/// Reuse a blank worker across services on the same runtime. The worker
/// executable and its environment must stay fixed over this lifetime.
/// Each call forks a fresh template before installing revision data.
#[derive(Default)]
pub struct ImageFactory {
    worker: tokio::sync::Mutex<Worker>,
}

#[derive(Default)]
enum Worker {
    #[default]
    Empty,
    Starting(Starting),
    Ready(Arc<Factory>),
}

impl ImageFactory {
    /// Optionally overlap blank worker initialization with compilation.
    /// Dispatch no guest work. A mismatched or dead worker is discarded at
    /// acquisition. Dropping the factory reaps an unused speculative worker.
    pub fn prestart(
        &self,
        executable: impl Into<std::path::PathBuf>,
        limits: &Limits,
        timed: bool,
    ) -> Result<bool> {
        limits.validate()?;
        let Ok(mut slot) = self.worker.try_lock() else {
            return Ok(false);
        };
        if !matches!(*slot, Worker::Empty) {
            return Ok(false);
        }
        let launch = Launch {
            executable: executable.into(),
            memory_bytes: limits.memory_bytes,
            timed,
        };
        *slot = Worker::Starting(Starting::spawn(launch)?);
        Ok(true)
    }

    pub(super) async fn acquire(
        &self,
        pool: &Pool,
        limits: &Limits,
    ) -> Result<(Arc<Factory>, bool)> {
        limits.validate()?;
        tokio::time::timeout(limits.prepare, async {
            let mut slot = self.worker.lock().await;
            let launch = Launch {
                executable: pool.executable.clone(),
                memory_bytes: limits.memory_bytes,
                timed: pool.client.timings.is_some(),
            };
            if let Worker::Ready(factory) = &*slot
                && factory.launch == launch
                && factory.live()
            {
                return Ok((factory.clone(), true));
            }
            let (starting, prestarted) = match std::mem::take(&mut *slot) {
                Worker::Starting(worker) if worker.matches(&launch) => (worker, true),
                _ => (Starting::spawn(launch)?, false),
            };
            let factory = Arc::new(starting.finish(prestarted).await?);
            *slot = Worker::Ready(factory.clone());
            Ok((factory, false))
        })
        .await
        .context("factory startup timed out")?
    }

    /// The flag reports reuse of the blank process only.
    pub async fn prepare(
        &self,
        pool: &Pool,
        program: impl Into<Snapshot>,
        roots: &[String],
        limits: &Limits,
    ) -> Result<(Arc<Image>, bool)> {
        let (factory, reused) = self.acquire(pool, limits).await?;
        let image = pool
            .prepare_with(program.into(), roots, limits, Some(factory))
            .await?;
        Ok((image, reused))
    }
}

impl ImageCache {
    pub fn new(pool: Pool, capacity: usize, roots: Vec<String>, limits: Limits) -> Result<Self> {
        ensure!(capacity > 0, "image cache must admit at least one template");
        limits.validate()?;
        Ok(Self {
            factory: Default::default(),
            pool,
            capacity,
            roots,
            limits,
            entries: Mutex::default(),
        })
    }

    /// Identifies program contents under this service's compiler, ABI and
    /// codegen identities. Link progress is deliberately absent from the key.
    pub fn key(&self, program: &impl Revision) -> Key {
        hash(&[&self.pool.client.build, &program.id()])
    }

    /// Start the shared blank worker during compiler startup. No user code
    /// or revision data enters the factory, even when roots are configured.
    pub async fn prewarm(&self) -> Result<()> {
        self.factory
            .acquire(&self.pool, &self.limits)
            .await
            .map(drop)
    }

    pub async fn get(&self, program: impl Into<Snapshot>) -> Result<Arc<Image>> {
        let program = program.into();
        let key = hash(&[&self.pool.client.build, &program.id()]);
        let mut retired = None;
        let slot = {
            let mut entries = self.entries.lock().unwrap();
            let hit = entries
                .iter()
                .position(|(id, _)| *id == key)
                .and_then(|i| entries.remove(i))
                .map(|(_, s)| s);
            let slot = match hit {
                Some(slot) if slot.get().is_some_and(|i| !i.is_live()) => {
                    retired = Some(slot);
                    Slot::default()
                }
                Some(slot) => slot,
                None => {
                    if entries.len() == self.capacity {
                        let i = entries
                            .iter()
                            .position(|(_, slot)| {
                                // A concurrent get pins its OnceCell, and an
                                // outstanding run pins its returned image.
                                Arc::strong_count(slot) == 1
                                    && slot.get().is_none_or(|img| Arc::strong_count(img) == 1)
                            })
                            .context("all image cache slots pinned")?;
                        retired = entries.remove(i).map(|(_, s)| s);
                    }
                    Slot::default()
                }
            };
            entries.push_back((key, slot.clone()));
            slot
        };
        // Process teardown and async preparation both happen outside the lock.
        drop(retired);
        let image = slot
            .get_or_try_init(|| async {
                self.factory
                    .prepare(&self.pool, program, &self.roots, &self.limits)
                    .await
                    .map(|(image, _)| image)
            })
            .await?;
        Ok(image.clone())
    }
}

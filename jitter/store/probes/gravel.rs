//! Standalone compatibility probe. See jitter/store/README.md for the build.
//! Synthetic payloads only. Production entries also need integrity framing.
use anyhow::Result;
use bytes::Bytes as Buffer;
use gravel::{DBOptions, ShardOptions, ShardedDB, Table, WriteBatch};
use jitter_store::{Bytes, IrSlot, Key, Store};

struct Artifacts(ShardedDB);
#[async_trait::async_trait]
impl Store for Artifacts {
    async fn get(&self, key: Key) -> Result<Option<Bytes>> {
        Ok(self
            .0
            .get_key(&Buffer::copy_from_slice(&key))
            .await?
            .map(|b| Bytes::from(b.as_ref())))
    }
    async fn put(&self, key: Key, data: Bytes) -> Result<()> {
        let mut batch = WriteBatch::new();
        batch.set(
            Buffer::copy_from_slice(&key),
            0,
            Buffer::from_owner(data),
            None,
        );
        self.0.update(batch).await?;
        Ok(())
    }
}

async fn exercise(store: &dyn Store, worker: usize, cold: bool) -> Result<()> {
    for index in (worker..256).step_by(4) {
        let input = index as u8;
        let slot = IrSlot::new("probe", "f", &[input], &[0; 32]);
        let payload = Bytes::from(vec![input; 4096]);
        if cold {
            assert!(store.get(slot.key()).await?.is_none());
            slot.publish(store, payload.clone()).await?;
        }
        assert_eq!(store.get(slot.key()).await?, Some(payload));
    }
    Ok(())
}

#[tokio::main(flavor = "current_thread")]
async fn main() -> Result<()> {
    let dir = tempfile::tempdir()?;
    for owners in [2, 1] {
        let storage = DBOptions::new(dir.path().into(), 3, 64 << 10, 8);
        let mut options = ShardOptions::new(storage, owners);
        options.shards = 8;
        let db = Artifacts(ShardedDB::open(options).await?);
        let result = std::thread::scope(|scope| {
            let store = &db;
            let workers = (0..4)
                .map(|worker| {
                    scope.spawn(move || {
                        tokio::runtime::Builder::new_current_thread()
                            .build()?
                            .block_on(exercise(store, worker, owners == 2))
                    })
                })
                .collect::<Vec<_>>();
            workers
                .into_iter()
                .try_for_each(|w| w.join().expect("probe worker panicked"))
        });
        db.0.close().await?;
        result?;
        println!("256 IR slots ok, owners={owners}");
    }
    Ok(())
}

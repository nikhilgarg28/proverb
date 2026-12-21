#![cfg(feature = "gravel")]
use anyhow::Result;
use jitter_store::{Bytes, Gravel, IrSlot, Store};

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

#[tokio::test]
async fn concurrent_ir_slots_survive_owner_count_change() -> Result<()> {
    let dir = tempfile::tempdir()?;
    for owners in [2, 1] {
        let db = Gravel::open(dir.path(), owners).await?;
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
        db.shutdown().await?;
        result?;
        let stats = db.take_stats();
        assert_eq!(stats.errors, 0);
        assert_eq!(stats.hits, 256);
        assert_eq!(stats.puts, if owners == 2 { 256 } else { 0 });
    }
    Ok(())
}

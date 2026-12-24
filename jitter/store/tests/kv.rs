//! Reusable backend conformance tests. Only open() depends on LMDB.
use anyhow::Result;
use jitter_store::{Batch, Bytes, Key, Kv, Lmdb, Store};
use std::{path::Path, process::Command, sync::Arc};

async fn open(dir: &Path) -> Result<impl Kv> {
    // SAFETY: these tests own the private temporary directory.
    unsafe { Lmdb::open(dir).await }
}
const HEAD: Key = [0; 32];
fn value(n: u8) -> Bytes {
    Arc::from([n])
}

async fn publish(kv: &impl Kv, id: u8, expected: Option<Bytes>) -> Result<bool> {
    kv.commit(Batch {
        guard: Some((HEAD, expected)),
        puts: vec![([id; 32], value(id)), (HEAD, value(id))],
    })
    .await
}

#[tokio::test]
async fn ordered_reads_guarded_publication_and_reopen() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    {
        let db = open(tmp.path()).await?;
        assert!(db.read_many(&[]).await?.is_empty());
        assert!(publish(&db, 1, None).await?);
        assert!(!publish(&db, 2, None).await?);
        assert!(!publish(&db, 2, Some(value(9))).await?);
        assert!(publish(&db, 3, Some(value(1))).await?);
        let pinned = db.get(HEAD).await?.unwrap();
        assert!(publish(&db, 4, Some(value(3))).await?);
        assert_eq!(pinned, value(3));
        let empty = Bytes::default();
        assert!(
            db.commit(Batch {
                guard: None,
                puts: vec![([5; 32], value(5)), ([5; 32], empty)]
            })
            .await?
        );
    }
    let db = open(tmp.path()).await?;
    assert_eq!(
        db.read_many(&[HEAD, [1; 32], [2; 32], HEAD, [5; 32]])
            .await?,
        [
            Some(value(4)),
            Some(value(1)),
            None,
            Some(value(4)),
            Some(Bytes::default())
        ]
    );
    Ok(())
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn read_batches_never_mix_generations() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let db = Arc::new(open(tmp.path()).await?);
    let writer = db.clone();
    let task = tokio::spawn(async move {
        for i in 1..=64 {
            assert!(
                writer
                    .commit(Batch {
                        guard: None,
                        puts: vec![(HEAD, value(i)), ([1; 32], value(i))]
                    })
                    .await?
            );
        }
        Ok::<_, anyhow::Error>(())
    });
    for _ in 0..256 {
        let values = db.read_many(&[HEAD, [1; 32]]).await?;
        assert_eq!(values[0], values[1]);
    }
    task.await??;
    assert_eq!(db.get(HEAD).await?, Some(value(64)));
    Ok(())
}

#[tokio::test]
async fn competing_processes_cannot_publish_stale_work() -> Result<()> {
    const CHILD: &str = "JITTER_KV_TEST_CHILD";
    if let Some(dir) = std::env::var_os(CHILD) {
        let id = std::env::var("JITTER_KV_TEST_ID")?.parse()?;
        let db = open(Path::new(&dir)).await?;
        let _ = publish(&db, id, None).await?;
        return Ok(());
    }
    let tmp = tempfile::tempdir()?;
    let mut children = vec![];
    for id in 1..=8 {
        children.push(
            Command::new(std::env::current_exe()?)
                .args(["--exact", "competing_processes_cannot_publish_stale_work"])
                .env(CHILD, tmp.path())
                .env("JITTER_KV_TEST_ID", id.to_string())
                .stdout(std::process::Stdio::null())
                .spawn()?,
        );
    }
    for mut child in children {
        assert!(child.wait()?.success())
    }
    let db = open(tmp.path()).await?;
    let head = db.get(HEAD).await?.unwrap();
    assert!((1..=8).contains(&head[0]));
    for i in 1..=8 {
        assert_eq!(db.get([i; 32]).await?, (head == value(i)).then(|| value(i)));
    }
    Ok(())
}

#[tokio::test]
async fn guards_compare_the_previous_value_and_distinguish_empty_from_absent() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let data = [1; 32];
    let empty = Bytes::default();
    {
        let db = open(tmp.path()).await?;
        db.put(HEAD, empty.clone()).await?;
        let mut batch = Batch {
            guard: Some((HEAD, None)),
            puts: vec![(HEAD, value(1)), (data, value(2)), (HEAD, value(3))],
        };
        assert!(!db.commit(batch.clone()).await?);
        assert_eq!(
            db.read_many(&[HEAD, data]).await?,
            [Some(empty.clone()), None]
        );
        batch.guard = Some((HEAD, Some(empty)));
        assert!(db.commit(batch.clone()).await?);
        assert!(!db.commit(batch).await?);
    }
    let db = open(tmp.path()).await?;
    assert_eq!(
        db.read_many(&[HEAD, data]).await?,
        [Some(value(3)), Some(value(2))]
    );
    Ok(())
}

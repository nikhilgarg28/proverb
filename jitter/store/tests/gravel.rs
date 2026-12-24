#![cfg(feature = "gravel")]

use jitter_store::{Bytes, Gravel, Store};
use std::time::Duration;

#[tokio::test]
async fn recover_after_process_exit_between_publications() -> anyhow::Result<()> {
    const ROOT: &str = "JITTER_TEST_GRAVEL_CHILD";
    let key = [42; 32];
    let value = Bytes::from(&b"complete"[..]);
    if let Some(path) = std::env::var_os(ROOT) {
        let cache = Gravel::open(path, 1 << 30, Duration::ZERO).await?;
        cache.put(key, value).await?;
        // Skip destructors and WAL shutdown, as on process interruption.
        std::process::exit(0);
    }
    let dir = tempfile::tempdir()?;
    let status = std::process::Command::new(std::env::current_exe()?)
        .env(ROOT, dir.path())
        .arg("--exact")
        .arg("recover_after_process_exit_between_publications")
        .status()?;
    assert!(status.success());
    let cache = Gravel::open(dir.path(), 1 << 30, Duration::ZERO).await?;
    assert_eq!(cache.get(key).await?, Some(value));
    assert!(cache.get([43; 32]).await?.is_none());
    cache.shutdown().await
}

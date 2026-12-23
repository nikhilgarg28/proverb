//! Serialize parent links for one snapshot. The template also serializes
//! these operations with fork, so no child inherits a partially linked body.
use super::{Operation, Pool, wire};
use crate::{Bytes, Snapshot};
use anyhow::{Context, Result, ensure};
use std::{
    collections::HashSet,
    os::unix::net::UnixStream as Socket,
    sync::{Arc, OnceLock},
    time::{Duration, Instant},
};
use tokio::{
    io::Interest,
    net::UnixStream,
    sync::{mpsc, oneshot},
    time::timeout,
};

#[derive(Debug, Default, Clone, serde::Serialize)]
pub struct Promotions {
    /// Successful private materializations reported by all children.
    pub faults: u64,
    /// Successful links in the template, in order, excluding explicit roots.
    pub linked: Vec<String>,
    /// Host time spent sending objects and awaiting parent links.
    pub elapsed_ns: u64,
}
enum Message {
    Ready(String, Bytes),
    Flush(oneshot::Sender<Promotions>),
    Barrier(oneshot::Sender<()>),
}
pub(super) struct Promoter {
    tx: mpsc::Sender<Message>,
    task: tokio::task::JoinHandle<()>,
    failure: Arc<OnceLock<String>>,
}
impl Drop for Promoter {
    fn drop(&mut self) {
        self.task.abort();
    }
}

impl Promoter {
    pub fn stopped(&self) -> bool {
        self.task.is_finished()
    }
    pub fn start(
        pool: Pool,
        program: Snapshot,
        control: Arc<UnixStream>,
        deadline: Duration,
    ) -> Self {
        let (tx, mut rx) = mpsc::channel(32);
        let failure = Arc::new(OnceLock::new());
        let error = failure.clone();
        let task = tokio::spawn(async move {
            let mut seen = HashSet::new();
            let mut stats = Promotions::default();
            while let Some(message) = rx.recv().await {
                match message {
                    Message::Ready(name, bytes) => {
                        stats.faults += 1;
                        if seen.contains(&name) {
                            continue;
                        }
                        let start = Instant::now();
                        let link = async {
                            let (sock, peer) = Socket::pair()?;
                            sock.set_nonblocking(true)?;
                            let mut io = UnixStream::from_std(sock)?;
                            wire::write(&mut io, &name).await?;
                            control
                                .async_io(Interest::WRITABLE, || {
                                    wire::pass(&*control, &peer, wire::PROMOTE)
                                })
                                .await?;
                            drop(peer);
                            let (_, loaded, _) = pool
                                .serve(&program, &mut io, Operation::Promote(&name, &bytes))
                                .await?;
                            ensure!(
                                loaded.len() == 1 && loaded[0] == name,
                                "unexpected promotion response"
                            );
                            Ok::<(), anyhow::Error>(())
                        };
                        if let Err(e) = timeout(deadline, link)
                            .await
                            .context("promotion timeout")
                            .and_then(|r| r)
                        {
                            let _ = error.set(format!("failed to promote {name}: {e:#}"));
                            break;
                        }
                        stats.elapsed_ns += start.elapsed().as_nanos() as u64;
                        seen.insert(name.clone());
                        stats.linked.push(name);
                    }
                    Message::Barrier(reply) => {
                        let _ = reply.send(());
                    }
                    Message::Flush(reply) => {
                        let _ = reply.send(stats.clone());
                    }
                }
            }
        });
        Self { tx, task, failure }
    }
    fn error(&self) -> anyhow::Error {
        anyhow::anyhow!(
            "{}",
            self.failure
                .get()
                .map(String::as_str)
                .unwrap_or("promotion worker stopped")
        )
    }
    pub async fn ready(&self, name: String, bytes: Bytes) -> Result<()> {
        self.tx
            .send(Message::Ready(name, bytes))
            .await
            .map_err(|_| self.error())
    }
    pub async fn barrier(&self) -> Result<()> {
        let (tx, rx) = oneshot::channel();
        self.tx
            .send(Message::Barrier(tx))
            .await
            .map_err(|_| self.error())?;
        rx.await.map_err(|_| self.error())
    }
    pub async fn stop(&mut self) -> Result<()> {
        self.task.abort();
        match (&mut self.task).await {
            Err(e) if !e.is_cancelled() => Err(e.into()),
            _ => Ok(()),
        }
    }
    pub async fn flush(&self) -> Result<Promotions> {
        let (tx, rx) = oneshot::channel();
        self.tx
            .send(Message::Flush(tx))
            .await
            .map_err(|_| self.error())?;
        rx.await.map_err(|_| self.error())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[tokio::test(flavor = "current_thread")]
    async fn retirement_releases_snapshot_before_return() {
        // This runtime cannot poll the cancelled task until stop yields.
        // Merely calling abort leaves a strong reference at the assertion.
        let revision = Arc::new(());
        let pin = revision.clone();
        let (tx, mut rx) = mpsc::channel(1);
        let task = tokio::spawn(async move {
            let _pin = pin;
            while let Some(Message::Barrier(reply)) = rx.recv().await {
                let _ = reply.send(());
            }
        });
        let mut promoter = Promoter {
            tx,
            task,
            failure: Default::default(),
        };
        promoter.barrier().await.unwrap();
        assert_eq!(Arc::strong_count(&revision), 2);
        promoter.stop().await.unwrap();
        assert!(Arc::try_unwrap(revision).is_ok());
    }
}

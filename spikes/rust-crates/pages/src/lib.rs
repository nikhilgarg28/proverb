//! An asynchronous crate as people write them: nothing here is for Proverb.
use std::{future::Future, io, pin::Pin, time::Duration};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};

/// A server that answers each line it gets with the line in capitals.
pub struct Server {
    port: u16,
    task: tokio::task::JoinHandle<()>,
}

impl Server {
    pub async fn start() -> io::Result<Server> {
        let at = TcpListener::bind("127.0.0.1:0").await?;
        let port = at.local_addr()?.port();
        let task = tokio::spawn(async move {
            while let Ok((mut s, _)) = at.accept().await {
                tokio::spawn(async move {
                    let mut line = String::new();
                    s.read_to_string(&mut line).await?;
                    tokio::time::sleep(Duration::from_millis(50)).await;
                    s.write_all(line.to_uppercase().as_bytes()).await
                });
            }
        });
        Ok(Server { port, task })
    }
    pub fn port(&self) -> u16 { self.port }
}

impl Drop for Server {
    fn drop(&mut self) { self.task.abort() }
}

#[derive(Debug, PartialEq)]
pub enum FetchError {
    Refused,
    TooSlow(u64),
    Broken,
}

pub struct Client {
    port: u16,
    patience: u64,
    last: String,
}

impl Client {
    pub fn new(port: u16, patience: u64) -> Client { Client { port, patience, last: String::new() } }

    /// Borrows both arguments while it waits.
    pub async fn fetch(&self, line: &str) -> Result<String, FetchError> {
        let work = async {
            let mut s = TcpStream::connect(("127.0.0.1", self.port)).await.map_err(|_| FetchError::Refused)?;
            s.write_all(line.as_bytes()).await.map_err(|_| FetchError::Broken)?;
            s.shutdown().await.map_err(|_| FetchError::Broken)?;
            let mut out = String::new();
            s.read_to_string(&mut out).await.map_err(|_| FetchError::Broken)?;
            Ok(out)
        };
        tokio::time::timeout(Duration::from_millis(self.patience), work).await.unwrap_or(Err(FetchError::TooSlow(self.patience)))
    }

    /// What it returns borrows from the client.
    pub async fn remember(&mut self, line: &str) -> &str {
        self.last = self.fetch(line).await.unwrap_or_default();
        &self.last
    }

    /// A number behind a reference, which the bridge copies.
    pub async fn older(&self, than: &u64) -> bool { tokio::task::yield_now().await; self.patience > *than }

    /// Not an `async fn`, but as good as one.
    pub fn length(&self, line: &str) -> impl Future<Output = usize> {
        let n = line.len();
        async move { tokio::task::yield_now().await; n }
    }

    pub fn boxed<'a>(&'a self, line: &'a str) -> Pin<Box<dyn Future<Output = bool> + Send + 'a>> {
        Box::pin(async move { self.fetch(line).await.is_ok() })
    }

    /// A future with a name.
    pub fn later(&self, n: u32) -> tokio::task::JoinHandle<u32> {
        tokio::spawn(async move { tokio::time::sleep(Duration::from_millis(5)).await; n + 1 })
    }
}

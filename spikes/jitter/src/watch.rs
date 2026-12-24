//! Simple polling adapter. All caching and scheduling live in the service.
use anyhow::{Context, Result};
use jitter::{Client, Program, Timings, demo};
use std::time::Duration;

pub async fn warm(
    client: &Client,
    program: &Program,
    previous: Option<&Program>,
    names: &[String],
) -> Result<usize> {
    let targets = if names.is_empty() {
        program.functions().cloned().collect()
    } else {
        names
            .iter()
            .map(|name| program.get(name))
            .collect::<Result<Vec<_>>>()?
    };
    client
        .warm(
            targets
                .into_iter()
                .filter(|f| previous.is_none_or(|old| old.differs_from(f))),
        )
        .await
}

pub async fn watch(
    path: &str,
    client: &Client,
    names: &[String],
    log: Option<&Timings>,
) -> Result<()> {
    let mut last = None;
    let mut previous = None;
    let mut read_error = false;
    loop {
        match tokio::fs::read_to_string(path)
            .await
            .with_context(|| format!("reading {path}"))
        {
            Ok(source) => {
                if read_error || last.as_ref() != Some(&source) {
                    let result = async {
                        let program = demo::program(&source)?;
                        let n = warm(client, &program, previous.as_ref(), names).await?;
                        previous = Some(program);
                        Ok::<_, anyhow::Error>(n)
                    }
                    .await;
                    match result {
                        Ok(n) => println!("warmed {n}   {:?}", client.stats()),
                        Err(e) => eprintln!("watch {e:#}"),
                    }
                    if let Some(t) = log {
                        super::show("watch", &t.take());
                    }
                    last = Some(source);
                }
                read_error = false;
            }
            Err(e) => {
                if !read_error {
                    eprintln!("watch {e:#}");
                }
                read_error = true;
            }
        }
        tokio::time::sleep(Duration::from_millis(200)).await;
    }
}

//! Two isolated calls against one immutable image. No compiler checkout,
//! daemon, on-disk cache or separately installed worker is required.
use anyhow::Result;
use jitter::{
    Client, demo,
    isolate::{Limits, Pool, worker_main},
    store::Memory,
};
use std::sync::Arc;

fn main() -> Result<()> {
    if std::env::args_os().nth(1).as_deref() == Some("--image-worker".as_ref()) {
        // SAFETY: reserved for Pool below. The just-execed worker is single
        // threaded and receives the trusted host socket on stdin.
        return unsafe { worker_main() };
    }
    tokio::runtime::Runtime::new()?.block_on(host())
}

async fn host() -> Result<()> {
    let client = Client::new(Arc::new(Memory::default()), Arc::new(demo::Native))?;
    let pool = Pool::new(client, "/proc/self/exe", 2)?;
    let program = demo::program(demo::EXAMPLE)?;
    let image = pool.prepare(program, &[], Limits::default()).await?;
    for input in [20, 0] {
        let run = image.run("main", input).await?;
        println!("main({input}) = {}", run.value);
    }
    Ok(())
}

//! Two isolated calls against one immutable image. No compiler checkout,
//! daemon, on-disk cache or separately installed worker is required.
use anyhow::Result;
use jitter::{
    Config, Service, demo,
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
    let program = demo::program(demo::EXAMPLE)?;
    let service = Service::start(
        Config::default(),
        Arc::new(Memory::default()),
        Arc::new(demo::compiler()),
        Arc::new(demo::Llvm),
    )?;
    let result = async {
        let pool = Pool::new(service.client(), "/proc/self/exe", 2)?;
        let image = pool.prepare(program, &[], Limits::default()).await?;
        for input in [20, 0] {
            let run = image.run("main", input).await?;
            println!("main({input}) = {}", run.value);
            image.flush_promotions().await?;
        }
        Ok(())
    }
    .await;
    service.shutdown().await?;
    result
}

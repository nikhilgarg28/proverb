//! Two isolated calls against one immutable image. No compiler checkout,
//! daemon, on-disk cache or separately installed worker is required.
use anyhow::Result;
use jitter::{
    Client, demo,
    isolate::{ImageFactory, worker_main},
    store::Memory,
};
use std::{sync::Arc, time::Duration};

fn main() -> Result<()> {
    if std::env::args_os().nth(1).as_deref() == Some("--image-worker".as_ref()) {
        // SAFETY: Nothing has run in this process yet, and the factory below
        // that started it is at the other end of stdin.
        return unsafe { worker_main() };
    }
    let runtime = tokio::runtime::Runtime::new()?;
    let store = Arc::new(Memory::default());
    let client = Client::new(runtime.handle().clone(), store, Arc::new(demo::Native))?;
    let factory = ImageFactory::new(std::env::current_exe()?, 512 << 20);
    let (image, _) = factory.prepare(&client, demo::program(demo::EXAMPLE)?, &[])?;
    for input in [20, 0] {
        let run = image.run("main", input, Duration::from_secs(1))?;
        println!("main({input}) = {}", run.value);
    }
    Ok(())
}

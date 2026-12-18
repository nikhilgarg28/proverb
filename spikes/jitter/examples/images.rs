//! Run after building the matching release executable. Reports only template
//! processes, excluding the compiler host and any short-lived test children.
use anyhow::{Context, Result, ensure};
use jitter::{
    Config, Service, demo,
    isolate::{ImageCache, Limits, Pool},
    store::Memory,
};
use std::{fmt::Write, sync::Arc};

#[tokio::main(worker_threads = 2)]
async fn main() -> Result<()> {
    let binary = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "target/release/jitter".into());
    let service = Service::start(
        Config::default(),
        Arc::new(Memory::default()),
        Arc::new(demo::compiler()),
        Arc::new(demo::Llvm),
    )?;
    let pool = Pool::new(service.client(), binary, 4)?;
    let cache = ImageCache::new(pool, 8, vec![], Limits::default())?;
    let mut shared = String::from("main = call f1\n");
    for i in 1..63 {
        writeln!(shared, "f{i} = add 1 | call f{}", i + 1)?;
    }
    let mut live = vec![];
    let mut measurements = vec![];
    for version in 1..=8 {
        let program = demo::program(&format!("{shared}f63 = add {version}"))?;
        let image = cache.get(program).await?;
        ensure!(image.run("main", 0).await?.value == 62 + version);
        ensure!(image.flush_promotions().await?.linked.len() == 64);
        live.push(image);
        if matches!(version, 1 | 2 | 4 | 8) {
            let mut pss = 0;
            let mut private = 0;
            for template in &live {
                let data =
                    std::fs::read_to_string(format!("/proc/{}/smaps_rollup", template.pid()))?;
                for line in data.lines() {
                    let mut fields = line.split_whitespace();
                    let bucket = match fields.next() {
                        Some("Pss:") => &mut pss,
                        Some("Private_Clean:" | "Private_Dirty:") => &mut private,
                        _ => continue,
                    };
                    *bucket += fields.next().context("missing KiB")?.parse::<u64>()?;
                }
            }
            measurements.push(serde_json::json!({"templates":version,"sum_pss_kib":pss,"sum_private_kib":private}));
        }
    }
    for (index, image) in live.iter().enumerate() {
        let run = image.run("main", 0).await?;
        ensure!(run.value == 63 + index as u64 && run.materialized.is_empty());
    }
    println!(
        "{}",
        serde_json::to_string_pretty(&serde_json::json!({
            "functions_per_template":64,
            "common_functions":63,
            "stats":measurements,
            "native_emissions":service.client().stats().emits.load(std::sync::atomic::Ordering::Relaxed),
        }))?
    );
    service.shutdown().await
}

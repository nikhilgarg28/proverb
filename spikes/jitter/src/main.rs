mod suite;
mod watch;
use anyhow::{Context, Result, ensure};
use jitter::{
    Config, Priority, Service, Timing, Timings, demo,
    store::{Cached, Disk, Lmdb, Memory, Store},
};
use std::sync::Arc;
#[tokio::main(flavor = "multi_thread", worker_threads = 2)]
async fn run_cli() -> Result<()> {
    let mut args = std::env::args().skip(1);
    let mut path = None;
    let mut suite = suite::Suite::default();
    let mut isolated = false;
    let mut watch = false;
    let mut warm_only = false;
    let mut cache = None;
    let mut backend = None;
    let mut config = Config::default();
    let mut inputs = vec![];
    let mut prefetch = vec![];
    let mut timings = false;
    let mut json = None;
    let mut runs = 1usize;
    while let Some(a) = args.next() {
        match a.as_str() {
            "--help" | "-h" => {
                println!(
                    "jitter [--program FILE] [--cache TRUSTED_DIR] [--shards N] [--prefetch NAME] [--runs N] [--timings] [--timings-json FILE] [U64 ...]
  --cache-backend lmdb|files  default lmdb with --cache, use a private local directory
  --warm-only | --watch     compile selected --prefetch symbols or all, without execution
  --jobs N                  isolated tests with N slots (each input calls main)
  --test NAME=U64           add a named isolated test (repeatable)
  --no-promote              keep child links private (default promotes every fault)
  --prelink NAME | --prelink-all   share selected bodies across tests
  --timeout-ms N --memory-mib N    per-test wall time and process address space"
                );
                return Ok(());
            }
            "--program" => path = Some(args.next().context("missing program")?),
            "--warm-only" => warm_only = true,
            "--watch" => watch = true,
            "--no-promote" => {
                suite.no_promote = true;
                isolated = true;
            }
            "--jobs" => suite.jobs = Some(args.next().context("missing jobs")?.parse()?),
            "--test" => suite
                .cases
                .push(suite::parse_case(&args.next().context("missing test")?)?),
            "--prelink" => suite.roots.push(args.next().context("missing symbol")?),
            "--prelink-all" => suite.all = true,
            "--timeout-ms" => {
                isolated = true;
                suite.limits.test = std::time::Duration::from_millis(
                    args.next().context("missing timeout")?.parse()?,
                );
            }
            "--memory-mib" => {
                isolated = true;
                suite.limits.memory_bytes = args
                    .next()
                    .context("missing memory")?
                    .parse::<u64>()?
                    .checked_mul(1024 * 1024)
                    .context("memory overflow")?;
            }
            "--cache" => {
                cache = Some(args.next().context("missing cache path")?);
            }
            "--cache-backend" => backend = Some(args.next().context("missing cache backend")?),
            "--shards" => config.shards = args.next().context("missing count")?.parse()?,
            "--prefetch" => prefetch.push(args.next().context("missing name")?),
            "--timings" => timings = true,
            "--timings-json" => json = Some(args.next().context("missing timing file")?),
            "--runs" => runs = args.next().context("missing count")?.parse()?,
            _ => inputs.push(a.parse::<u64>().context("expected a u64 input or --help")?),
        }
    }
    isolated |=
        suite.jobs.is_some() || !suite.cases.is_empty() || suite.all || !suite.roots.is_empty();
    ensure!(!(watch && warm_only), "choose --watch or --warm-only");
    ensure!(
        !watch || (path.is_some() && json.is_none()),
        "--watch needs --program FILE and supports --timings for live output"
    );
    if watch || warm_only {
        ensure!(
            cache.is_some(),
            "supply --cache DIR to share warmed objects across processes"
        );
        ensure!(
            !isolated && inputs.is_empty() && runs == 1,
            "warming runs without test or execution arguments"
        );
    }
    if inputs.is_empty() && suite.cases.is_empty() {
        inputs = vec![20, 21];
    }
    ensure!(runs > 0, "expected at least one run");
    let store: Arc<dyn Store> = match (cache, backend.as_deref()) {
        (None, None) => Arc::new(Memory::default()),
        (None, Some(_)) => anyhow::bail!("--cache-backend requires --cache DIR"),
        (Some(path), Some("files")) => Arc::new(Disk::open(path).await?),
        // SAFETY: CLI requires a private trusted local cache managed only by LMDB.
        (Some(path), None | Some("lmdb")) => {
            Arc::new(Cached::new(Arc::new(unsafe { Lmdb::open(path).await? })))
        }
        _ => anyhow::bail!("expected --cache-backend lmdb or files"),
    };
    let service = Service::start(
        config,
        store,
        Arc::new(demo::compiler()),
        Arc::new(demo::Llvm),
    )?;
    let enabled = timings || json.is_some();
    let log = enabled.then(Timings::default);
    let prefetch_log = enabled.then(Timings::default);
    let instrument = |log: &Option<Timings>| match log {
        Some(t) => service.client().with_timings(t.clone()),
        None => service.client(),
    };
    let client = instrument(&log);
    let background = instrument(&prefetch_log);
    let mut report = Report {
        save: json.is_some(),
        ..Report::default()
    };
    let result = async {
        if watch {
            return watch::watch(
                path.as_deref().unwrap(),
                &background,
                &prefetch,
                prefetch_log.as_ref(),
            )
            .await;
        }
        let source = match path {
            Some(p) => std::fs::read_to_string(p)?,
            None => demo::EXAMPLE.to_string(),
        };
        let program = demo::program(&source)?;
        if warm_only {
            let n = watch::warm(&background, &program, None, &prefetch).await?;
            println!("warmed {n}   {:?}", client.stats());
            return Ok(());
        }
        let mut tasks = tokio::task::JoinSet::new();
        for name in prefetch {
            let client = background.clone();
            let f = program.get(&name)?;
            tasks.spawn(async move { client.request(f, Priority::Prefetch).await });
        }
        if isolated {
            suite
                .cases
                .extend(inputs.into_iter().map(|arg| ("main".into(), arg)));
            suite
                .run(
                    client.clone(),
                    program,
                    runs,
                    log.as_ref(),
                    timings,
                    &mut report,
                )
                .await?;
        } else {
            for i in 1..=runs {
                // Trusted demo compiler/backend and user-selected private cache.
                let execution = unsafe { client.execute(program.clone(), inputs.clone()).await };
                if let Some(t) = &log {
                    let events = t.take();
                    if timings {
                        show(&format!("run {i}"), &events);
                    }
                    if json.is_some() {
                        report.runs.push(Run {
                            run: i,
                            promotions: None,
                            events,
                            cases: vec![],
                        });
                    }
                }
                let execution = execution?;
                println!(
                    "run {i}   inputs {inputs:?}   outputs {:?}   loaded {:?}",
                    execution.results, execution.materialized
                );
            }
        }
        while let Some(t) = tasks.join_next().await {
            t??;
        }
        println!("{:?}", client.stats());
        Ok(())
    }
    .await;
    service.shutdown().await?;
    if let Some(t) = prefetch_log {
        report.prefetch = t.take();
        if timings && !report.prefetch.is_empty() {
            show("prefetch", &report.prefetch);
        }
    }
    if let Some(path) = json {
        std::fs::write(&path, serde_json::to_vec_pretty(&report)?)
            .with_context(|| format!("writing timings to {path}"))?;
    }
    result
}

#[derive(Default, serde::Serialize)]
struct Report {
    #[serde(skip)]
    save: bool,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    prelink: Vec<Timing>,
    runs: Vec<Run>,
    prefetch: Vec<Timing>,
}
#[derive(serde::Serialize)]
struct Run {
    run: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    promotions: Option<jitter::isolate::Promotions>,
    events: Vec<Timing>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    cases: Vec<suite::Case>,
}

fn show(label: &str, events: &[Timing]) {
    let mut rows: Vec<_> = events.iter().collect();
    if rows.is_empty() {
        return;
    }
    rows.sort_by_key(|r| std::cmp::Reverse(r.total_ns));
    let us = |ns: u64| ns as f64 / 1000.0;
    let sum = rows.iter().map(|r| us(r.total_ns)).sum::<f64>();
    let p95 = us(rows[rows.len() / 20].total_ns);
    eprintln!(
        "{label} (µs)   requests {}   sum {sum:.1}   p95 {p95:.1}   max {:.1}",
        rows.len(),
        us(rows[0].total_ns)
    );
    eprintln!(
        "   total    queue    cache     join compiler   sched  codegen      orc  source    function"
    );
    for r in rows {
        let s = &r.stages;
        let cache = s.native_lookup_ns + s.ir_lookup_ns + s.cache_write_ns;
        let source = r.source.map(|src| format!("{src:?}")).unwrap_or_default();
        let orc = r
            .orc_ns
            .map(|n| format!("{:.1}", us(n)))
            .unwrap_or_else(|| "-".into());
        eprintln!(
            "{:8.1} {:8.1} {:8.1} {:8.1} {:8.1} {:7.1} {:8.1} {orc:>8}  {source:9} {}",
            us(r.total_ns),
            us(s.queue_ns),
            us(cache),
            us(s.shared_wait_ns),
            us(s.compiler_ns),
            us(s.codegen_queue_ns),
            us(s.codegen_ns),
            r.function
        );
        if let Some(err) = &r.error {
            eprintln!("  failed: {err}");
        }
    }
}

fn main() -> Result<()> {
    if std::env::args().nth(1).as_deref() == Some("--image-worker") {
        // Entered via exec with a private control socket, before Tokio starts.
        return unsafe { jitter::isolate::worker_main() };
    }
    run_cli()
}

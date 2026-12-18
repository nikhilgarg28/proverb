use anyhow::Result;
use jitter::{
    Config, Origin, Service, Source, Timings, demo,
    isolate::{ImageCache, Limits, Pool},
    store::Memory,
};
use std::{
    sync::{Arc, atomic::Ordering::Relaxed},
    time::Duration,
};
fn service() -> Result<Service> {
    Service::start(
        Config::default(),
        Arc::new(Memory::default()),
        Arc::new(demo::compiler()),
        Arc::new(demo::Llvm),
    )
}
fn pool(s: &Service, jobs: usize) -> Result<Pool> {
    Pool::new(
        s.client().with_timings(Timings::default()),
        env!("CARGO_BIN_EXE_jitter"),
        jobs,
    )
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn hundreds_share_one_prelinked_image_and_leave_cold_paths_lazy() -> Result<()> {
    let s = service()?;
    let pool = pool(&s, 4)?.with_promotion(false);
    let roots = ["main", "work", "inc", "twice"].map(String::from);
    let image = pool
        .prepare(demo::program(demo::EXAMPLE)?, &roots, Limits::default())
        .await?;
    assert_eq!(image.linked, roots);
    assert!(image.timings.iter().all(|t| t.origin == Origin::Prelink));
    let mut tasks = tokio::task::JoinSet::new();
    for n in 1..=300 {
        let image = image.clone();
        tasks.spawn(async move { (n, image.run("main", n).await) });
    }
    while let Some(task) = tasks.join_next().await {
        let (n, result) = task?;
        let run = result?;
        assert_eq!(run.value, 2 * n + 2);
        assert!(run.materialized.is_empty());
        assert!(run.timings.is_empty());
    }
    assert_eq!(s.client().stats().emits.load(Relaxed), 4);
    assert_eq!(s.client().stats().native_hits.load(Relaxed), 0);
    for source in [Source::Compiler, Source::Native] {
        let run = image.run("main", 0).await?;
        assert_eq!(run.value, 7);
        assert_eq!(run.materialized, ["zero"]);
        assert_eq!(run.timings[0].source, Some(source));
        assert_eq!(run.timings[0].origin, Origin::Lazy);
    }
    assert_eq!(s.client().stats().emits.load(Relaxed), 5);
    drop(image);
    s.shutdown().await
}

#[tokio::test]
async fn lazy_failures_are_terminal_for_one_case_only() -> Result<()> {
    let s = service()?;
    let pool = pool(&s, 2)?;
    let p = demo::program(
        "main = call bad | call after\nbad = junk\nafter = add 1\nmissing = call absent",
    )?;
    assert!(
        pool.prepare(p.clone(), &["bad".into()], Limits::default())
            .await
            .is_err()
    );
    let image = pool.prepare(p, &[], Limits::default()).await?;
    let e = image.run("main", 1).await.unwrap_err();
    assert!(e.to_string().contains("invalid demo instruction"), "{e:#}");
    // No resolution of 'after' past the failed call.
    assert_eq!(s.client().stats().emits.load(Relaxed), 1);
    let e = image.run("missing", 1).await.unwrap_err();
    assert!(e.to_string().contains("absent"), "{e:#}");
    // An earlier successful materialization survives a later failure.
    assert_eq!(image.flush_promotions().await?.linked, ["main"]);
    assert_eq!(image.run("after", 8).await?.value, 9);
    s.shutdown().await
}

#[tokio::test]
async fn warming_edits_keeps_running_images_pinned() -> Result<()> {
    let s = service()?;
    let pool = pool(&s, 2)?;
    let a = demo::program("main = call leaf\nleaf = add 1")?;
    let b = demo::program("main = call leaf\nleaf = add 2")?;
    let old = pool
        .prepare(a.clone(), &["main".into()], Limits::default())
        .await?;
    s.client().warm([b.get("leaf")?]).await?;
    let new = pool.prepare(b, &["main".into()], Limits::default()).await?;
    let (x, y) = tokio::join!(old.run("main", 10), new.run("main", 10));
    assert_eq!(x?.value, 11);
    let y = y?;
    assert_eq!(y.value, 12);
    assert_eq!(y.timings[0].source, Some(Source::Native));
    assert_eq!(s.client().stats().emits.load(Relaxed), 3);
    s.shutdown().await
}

// Second backend exercises real mutable native state, a trap and a hang.
// This fixture uses the host C compiler and does not depend on the demo IR.
struct Native;
impl jitter::Codegen for Native {
    fn identity(&self) -> &str {
        "native-test-v1"
    }
    fn emit(&self, _: &jitter::Function, _: &[u8]) -> Result<Vec<u8>> {
        let tmp = tempfile::tempdir()?;
        let c = tmp.path().join("fixture.c");
        let obj = tmp.path().join("fixture.o");
        std::fs::write(
            &c,
            r#"
            static volatile unsigned long count;
            unsigned long jitter_body_main(unsigned long x) {
                if (x==0) for (;;) {}
                if (x==1) __builtin_trap();
                return x + ++count;
            }"#,
        )?;
        let status = std::process::Command::new("cc")
            .args(["-c", "-fPIC", "-o"])
            .arg(&obj)
            .arg(c)
            .status()?;
        anyhow::ensure!(status.success(), "cc failed");
        Ok(std::fs::read(obj)?)
    }
}

async fn wait_children(parent: u32, n: usize) -> Result<()> {
    tokio::time::timeout(Duration::from_secs(4), async {
        loop {
            let children = std::fs::read_dir("/proc")
                .unwrap()
                .flatten()
                .filter(|p| p.file_name().to_string_lossy().parse::<u32>().is_ok())
                .filter_map(|p| std::fs::read_to_string(p.path().join("status")).ok())
                .filter(|s| {
                    s.lines().any(|l| {
                        l.strip_prefix("PPid:")
                            .is_some_and(|id| id.trim() == parent.to_string())
                    })
                })
                .count();
            if children == n {
                break;
            }
            tokio::time::sleep(Duration::from_millis(5)).await;
        }
    })
    .await?;
    Ok(())
}
#[tokio::test]
async fn state_is_private_and_traps_timeouts_and_cancellation_release_capacity() -> Result<()> {
    let s = Service::start(
        Config::default(),
        Arc::new(Memory::default()),
        Arc::new(demo::compiler()),
        Arc::new(Native),
    )?;
    let pool = pool(&s, 1)?;
    let prepare = || {
        pool.prepare(
            demo::program("main = add 1").unwrap(),
            &[],
            Limits::default(),
        )
    };
    let image = pool
        .prepare(
            demo::program("main = add 1")?,
            &["main".into()],
            Limits::default(),
        )
        .await?;
    let next = prepare().await?;
    for _ in 0..3 {
        assert_eq!(image.run("main", 10).await?.value, 11);
    }
    assert!(image.run("main", 1).await.is_err());
    let e = image
        .run_with_timeout("main", 0, Duration::from_millis(80))
        .await
        .unwrap_err();
    assert!(e.to_string().contains("timed out"), "{e}");
    wait_children(image.pid(), 0).await?;
    let copy = image.clone();
    let spinning = tokio::spawn(async move { copy.run("main", 0).await });
    wait_children(image.pid(), 1).await?;
    // The *other image* shares the same single slot.
    assert!(
        tokio::time::timeout(Duration::from_millis(50), next.run("main", 2))
            .await
            .is_err()
    );
    wait_children(next.pid(), 0).await?;
    spinning.abort();
    assert!(spinning.await.unwrap_err().is_cancelled());
    wait_children(image.pid(), 0).await?;
    assert_eq!(image.run("main", 23).await?.value, 24);
    assert_eq!(next.run("main", 23).await?.value, 24);
    s.shutdown().await
}

#[test]
fn idle_warm_persists_only_requested_symbols_for_another_process() -> Result<()> {
    use std::process::Command;
    let dir = tempfile::tempdir()?;
    let src = dir.path().join("tests.jit");
    let cache = dir.path().join("cache");
    let report = dir.path().join("report.json");
    // Named test manifests don't need a synthetic main function.
    std::fs::write(&src, "answer = add 40\nother = junk")?;
    let run = |args: &[&str]| -> Result<String> {
        let out = Command::new(env!("CARGO_BIN_EXE_jitter"))
            .arg("--program")
            .arg(&src)
            .arg("--cache")
            .arg(&cache)
            .arg("--timings-json")
            .arg(&report)
            .args(args)
            .output()?;
        assert!(out.status.success(), "{out:?}");
        Ok(String::from_utf8(out.stdout)?)
    };
    let stdout = run(&["--warm-only", "--prefetch", "answer"])?;
    assert!(stdout.contains("warmed 1") && stdout.contains("emits: 1"));
    let stdout = run(&[
        "--jobs",
        "2",
        "--prelink",
        "answer",
        "--test",
        "answer=2",
        "--test",
        "answer=3",
    ])?;
    assert!(stdout.contains("answer(2) = 42") && stdout.contains("answer(3) = 43"));
    assert!(stdout.contains("native_hits: 1") && stdout.contains("emits: 0"));
    let doc: serde_json::Value = serde_json::from_slice(&std::fs::read(report)?)?;
    assert_eq!(doc["prelink"][0]["source"], "native");
    assert_eq!(doc["runs"][0]["cases"].as_array().unwrap().len(), 2);
    Ok(())
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn concurrent_faults_enrich_one_template_once_and_leave_untaken_edges_lazy() -> Result<()> {
    let s = service()?;
    let log = Timings::default();
    let pool = Pool::new(
        s.client().with_timings(log.clone()),
        env!("CARGO_BIN_EXE_jitter"),
        4,
    )?;
    let image = pool
        .prepare(demo::program(demo::EXAMPLE)?, &[], Limits::default())
        .await?;
    let mut tasks = tokio::task::JoinSet::new();
    for n in 1..=300 {
        let image = image.clone();
        tasks.spawn(async move { (n, image.run("main", n).await) });
    }
    let mut private = 0;
    while let Some(job) = tasks.join_next().await {
        let (n, run) = job?;
        let run = run?;
        assert_eq!(run.value, 2 * n + 2);
        private += run.materialized.len() as u64;
    }
    let mut promoted = image.flush_promotions().await?;
    promoted.linked.sort();
    assert_eq!(promoted.linked, ["inc", "main", "twice", "work"]);
    assert_eq!(promoted.faults, private);
    let rows = log.take();
    assert_eq!(
        rows.iter()
            .filter(|r| r.origin == Origin::Promotion)
            .count(),
        4
    );
    assert_eq!(
        rows.iter().filter(|r| r.origin == Origin::Lazy).count() as u64,
        private
    );
    assert_eq!(s.client().stats().emits.load(Relaxed), 4);
    assert!(image.run("main", 5).await?.materialized.is_empty());
    assert_eq!(image.run("main", 0).await?.materialized, ["zero"]);
    assert_eq!(image.flush_promotions().await?.linked.len(), 5);
    assert!(image.run("main", 0).await?.materialized.is_empty());
    s.shutdown().await
}

#[tokio::test]
async fn multiple_images_reuse_reverted_snapshots_without_crossing_revisions() -> Result<()> {
    let s = service()?;
    let cache = ImageCache::new(pool(&s, 2)?, 2, vec![], Limits::default())?;
    let a = demo::program("main = call f\nf = add 1")?;
    let b = demo::program("main = call f\nf = add 2")?;
    let c = demo::program("main = call f\nf = add 3")?;
    assert_ne!(cache.key(&a), cache.key(&b));
    let (first, same) = tokio::join!(cache.get(a.clone()), cache.get(a.clone()));
    let (first, same) = (first?, same?);
    assert!(Arc::ptr_eq(&first, &same));
    drop(same);
    let second = cache.get(b.clone()).await?;
    assert_ne!(first.pid(), second.pid());
    assert!(cache.get(c.clone()).await.is_err());
    let (x, y) = tokio::join!(first.run("main", 10), second.run("main", 10));
    assert_eq!((x?.value, y?.value), (11, 12));
    first.flush_promotions().await?;
    second.flush_promotions().await?;
    let old_pid = first.pid();
    drop(first);
    drop(second);
    let restored = cache.get(a).await?;
    assert_eq!(restored.pid(), old_pid);
    let case = restored.run("main", 10).await?;
    assert!(case.materialized.is_empty());
    assert_eq!(case.value, 11);
    assert_eq!(s.client().stats().emits.load(Relaxed), 3);
    let third = cache.get(c).await?;
    assert_eq!(third.run("main", 10).await?.value, 13);
    assert_eq!(restored.run("main", 10).await?.value, 11);
    s.shutdown().await
}

#[tokio::test]
async fn promotion_without_timing_or_artifact_retention_reuses_the_exact_object() -> Result<()> {
    let s = Service::start(
        Config::default(),
        Arc::new(Memory::new(0)),
        Arc::new(demo::compiler()),
        Arc::new(demo::Llvm),
    )?;
    let pool = Pool::new(s.client(), env!("CARGO_BIN_EXE_jitter"), 1)?;
    let image = pool
        .prepare(demo::program("main = add 1")?, &[], Limits::default())
        .await?;
    assert_eq!(image.run("main", 1).await?.materialized, ["main"]);
    assert_eq!(image.flush_promotions().await?.linked, ["main"]);
    let run = image.run("main", 2).await?;
    assert_eq!(run.value, 3);
    assert!(run.materialized.is_empty());
    assert_eq!(s.client().stats().emits.load(Relaxed), 1);
    s.shutdown().await
}

#[tokio::test]
async fn missing_untaken_import_fails_link_even_with_a_cached_caller() -> Result<()> {
    let service = service()?;
    let pool = pool(&service, 2)?;
    // Fixed signatures permit caller reuse across revisions. The presence
    // of a cached caller or callee does not grant admission in another image.
    let program = |include_other| {
        let mut sources = std::collections::BTreeMap::from([
            (
                "main".to_string(),
                jitter::Bytes::from(&b"ifzero other inc"[..]),
            ),
            ("inc".to_string(), jitter::Bytes::from(&b"add 1"[..])),
        ]);
        if include_other {
            sources.insert("other".into(), jitter::Bytes::from(&b"add 2"[..]));
        }
        jitter::Program::new(sources, [0; 32])
    };
    let good = pool.prepare(program(true)?, &[], Limits::default()).await?;
    assert_eq!(good.run("main", 0).await?.value, 2);
    good.flush_promotions().await?;
    let bad = pool
        .prepare(program(false)?, &[], Limits::default())
        .await?;
    let error = bad.run("main", 5).await.unwrap_err();
    assert!(error.to_string().contains("jitter_call_other"), "{error:#}");
    assert!(bad.flush_promotions().await?.linked.is_empty());
    assert!(service.client().stats().native_hits.load(Relaxed) > 0);
    assert_eq!(good.run("main", 5).await?.value, 6);
    service.shutdown().await
}

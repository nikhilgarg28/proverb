use anyhow::{Result, ensure};
use async_trait::async_trait;
use jitter::{
    Config, Function, Key, Revision, Service, Snapshot, demo,
    isolate::{ImageCache, ImageFactory, Limits, Pool},
    store::Memory,
};
use std::{
    sync::{
        Arc,
        atomic::{AtomicUsize, Ordering::Relaxed},
    },
    time::Duration,
};

fn setup(roots: Vec<String>) -> Result<(Service, ImageCache)> {
    let service = Service::start(
        Config::default(),
        Arc::new(Memory::default()),
        Arc::new(demo::compiler()),
        Arc::new(demo::Llvm),
    )?;
    let pool = Pool::new(service.client(), env!("CARGO_BIN_EXE_jitter"), 4)?;
    Ok((service, ImageCache::new(pool, 4, roots, Limits::default())?))
}

// No list of all functions. The compiler can answer individual queries at
// different revisions and check imports without touching an uncalled body.
struct View {
    version: u8,
    requests: Arc<AtomicUsize>,
    batches: Arc<AtomicUsize>,
}
#[async_trait]
impl Revision for View {
    fn id(&self) -> Key {
        [self.version; 32]
    }

    async fn resolve(&self, name: &str) -> Result<Option<Function>> {
        self.requests.fetch_add(1, Relaxed);
        tokio::task::yield_now().await;
        let body = match name {
            "test_case" => "ifzero cold leaf".to_owned(),
            "leaf" => format!("add {}", self.version),
            "cold" => anyhow::bail!("unexpected cold function request"),
            _ => return Ok(None),
        };
        Ok(Some(Function::new(
            name,
            body.into_bytes().into(),
            [0; 32],
        )?))
    }

    async fn declared(&self, names: &[&str]) -> Result<Vec<bool>> {
        self.batches.fetch_add(1, Relaxed);
        ensure!(
            names.len() == 2 && names.contains(&"cold") && names.contains(&"leaf"),
            "expected both imports"
        );
        Ok(vec![true; 2])
    }
}

fn parent(pid: u32) -> Result<u32> {
    let status = std::fs::read_to_string(format!("/proc/{pid}/status"))?;
    Ok(status
        .lines()
        .find_map(|s| s.strip_prefix("PPid:"))
        .unwrap()
        .trim()
        .parse()?)
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn one_blank_factory_serves_independently_pinned_compiler_views() -> Result<()> {
    let (s, cache) = setup(vec![])?;
    let (one, two) = tokio::join!(cache.prewarm(), cache.prewarm());
    one?;
    two?;
    let requests = Arc::new(AtomicUsize::default());
    let batches = Arc::new(AtomicUsize::default());
    let view = |version| View {
        version,
        requests: requests.clone(),
        batches: batches.clone(),
    };
    let (a, b) = tokio::join!(cache.get(view(1)), cache.get(view(2)));
    let (a, b) = (a?, b?);
    assert_ne!(a.pid(), b.pid());
    let factory = parent(a.pid())?;
    assert_eq!(factory, parent(b.pid())?);
    assert_eq!(parent(factory)?, std::process::id());
    assert_eq!(requests.load(Relaxed), 0);
    // Both snapshots and the shared ancestor outlive the cache itself.
    drop(cache);
    let (x, y) = tokio::join!(a.run("test_case", 7), b.run("test_case", 7));
    assert_eq!((x?.value, y?.value), (8, 9));
    for image in [&a, &b] {
        assert_eq!(
            image.flush_promotions().await?.linked,
            ["test_case", "leaf"]
        );
        assert!(image.run("test_case", 10).await?.materialized.is_empty());
    }
    assert_eq!(batches.load(Relaxed), 2);
    assert_eq!(s.client().stats().emits.load(Relaxed), 3);
    s.shutdown().await
}

#[tokio::test]
async fn failed_prelink_never_poisons_the_blank_factory() -> Result<()> {
    let (s, cache) = setup(vec!["test_case".into()])?;
    let bad = demo::program("test_case = call absent")?;
    let good = demo::program("test_case = add 7")?;
    assert!(cache.get(bad).await.is_err());
    let image = cache.get(good).await?;
    assert_eq!(image.linked, ["test_case"]);
    let run = image.run("test_case", 2).await?;
    assert_eq!(run.value, 9);
    assert!(run.materialized.is_empty());
    s.shutdown().await
}

struct BadResolver;
#[async_trait]
impl Revision for BadResolver {
    fn id(&self) -> Key {
        [9; 32]
    }
    async fn resolve(&self, name: &str) -> Result<Option<Function>> {
        if name == "stuck" {
            std::future::pending::<()>().await;
        }
        Ok(Some(Function::new(
            "wrong",
            b"add 9".as_slice().into(),
            [0; 32],
        )?))
    }
}

#[tokio::test]
async fn bad_resolver_and_stalled_queries_are_contained() -> Result<()> {
    let (s, cache) = setup(vec![])?;
    let snapshot = Snapshot::from(BadResolver);
    assert!(snapshot.get("bad name").await.is_err());
    let bad = cache.get(snapshot).await?;
    let err = bad.run("test_case", 1).await.unwrap_err();
    assert!(err.to_string().contains("wrong"));
    let err = bad
        .run_with_timeout("stuck", 1, Duration::from_millis(15))
        .await
        .unwrap_err();
    assert!(err.to_string().contains("timed out"));
    assert_eq!(s.client().stats().emits.load(Relaxed), 0);
    let good = cache.get(demo::program("main = mul 3")?).await?;
    assert_eq!(good.run("main", 4).await?.value, 12);
    s.shutdown().await
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn speculative_factory_requires_the_same_settings_and_no_guest_requests() -> Result<()> {
    let (service, _cache) = setup(vec![])?;
    let executable = env!("CARGO_BIN_EXE_jitter");
    let pool = Pool::new(service.client(), executable, 2)?;
    let limits = Limits::default();
    for (timed, bytes, expected) in [
        (false, limits.memory_bytes, true),
        (true, limits.memory_bytes, false),
        (false, limits.memory_bytes * 2, false),
    ] {
        let factory = ImageFactory::default();
        let settings = Limits {
            memory_bytes: bytes,
            ..Limits::default()
        };
        assert!(factory.prestart(executable, &settings, timed)?);
        assert!(!factory.prestart(executable, &settings, timed)?);
        let requests = Arc::new(AtomicUsize::default());
        let view = View {
            version: 1,
            requests: requests.clone(),
            batches: Arc::default(),
        };
        let (image, reused, work) = factory.prepare_revision(&pool, view, &limits, None).await?;
        assert!(!reused);
        assert_eq!(work.prestarted, expected);
        assert_eq!(requests.load(Relaxed), 0);
        assert_eq!(image.run("test_case", 7).await?.value, 8);
    }
    service.shutdown().await
}

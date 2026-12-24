//! Runs of whole images, in processes of the `jitter-worker` executable.
use anyhow::{Result, ensure};
use async_trait::async_trait;
use jitter::{
    Bytes, Compiler, Config, Function, Initializer, Origin, Priority, Program, Revision, Service,
    Snapshot, Source, Timings, Zeroed, demo,
    isolate::{ImageFactory, Limits, Pool, TestAbort, TestTimeout},
    store::Memory,
};
use std::{
    collections::BTreeMap,
    path::Path,
    process::Command,
    sync::{
        Arc,
        atomic::{AtomicU64, AtomicUsize, Ordering::Relaxed},
    },
    time::Duration,
};

const WORKER: &str = env!("CARGO_BIN_EXE_jitter-worker");

fn count(counter: &AtomicU64) -> u64 {
    counter.load(Relaxed)
}

fn service() -> Result<Service> {
    Service::start(
        Config::default(),
        Arc::new(Memory::default()),
        Arc::new(demo::compiler()),
        Arc::new(demo::Native),
    )
}

/// Functions written in C, for what the demo language cannot say. The
/// source of each is what defines `jitter_body_NAME`.
struct C;

#[async_trait]
impl Compiler for C {
    fn identity(&self) -> &str {
        "c-source"
    }
    async fn compile(&self, function: Function, _: Priority) -> Result<Bytes> {
        Ok(function.source().into())
    }
}

impl jitter::Codegen for C {
    fn identity(&self) -> &str {
        "cc"
    }
    fn emit(&self, _: &Function, source: &[u8]) -> Result<Vec<u8>> {
        let dir = tempfile::tempdir()?;
        let (source_path, object) = (dir.path().join("f.c"), dir.path().join("f.o"));
        std::fs::write(&source_path, source)?;
        let status = Command::new("cc")
            .args(["-c", "-O1", "-fPIC", "-fno-stack-protector", "-o"])
            .args([&object, &source_path])
            .status()?;
        ensure!(status.success(), "cc failed");
        Ok(std::fs::read(object)?)
    }
}

fn c_service() -> Result<Service> {
    let store = Arc::new(Memory::default());
    Service::start(Config::default(), store, Arc::new(C), Arc::new(C))
}

/// C functions with the storage that they use.
struct Fixture {
    functions: Program,
    zeroed: Vec<Zeroed>,
    initialized: BTreeMap<String, Initializer>,
}

impl Fixture {
    fn new(functions: &[(&str, &str)]) -> Result<Self> {
        let sources = (functions.iter())
            .map(|(name, source)| (name.to_string(), source.as_bytes().into()))
            .collect();
        Ok(Self {
            functions: Program::new(sources, [0; 32])?,
            zeroed: vec![],
            initialized: BTreeMap::new(),
        })
    }
}

#[async_trait]
impl Revision for Fixture {
    async fn resolve(&self, name: &str) -> Result<Option<Function>> {
        self.functions.resolve(name).await
    }
    fn retained(&self, name: &str) -> Option<Function> {
        self.functions.retained(name)
    }
    fn zeroed(&self) -> &[Zeroed] {
        &self.zeroed
    }
    fn initialized(&self) -> &BTreeMap<String, Initializer> {
        &self.initialized
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn runs_share_linked_bodies_and_link_only_what_is_called() -> Result<()> {
    let s = service()?;
    let log = Timings::default();
    let pool = Pool::new(s.client().with_timings(log.clone()), WORKER, 4)?;
    let image = (pool.prepare(demo::program(demo::EXAMPLE)?, &[], Limits::default())).await?;
    let mut runs = tokio::task::JoinSet::new();
    for n in 1..=300 {
        let image = image.clone();
        runs.spawn(async move { (n, image.run("main", n).await) });
    }
    while let Some(run) = runs.join_next().await {
        let (n, run) = run?;
        assert_eq!(run?.value, 2 * n + 2);
    }
    assert_eq!(count(&image.links.linked), 4);
    assert_eq!(count(&s.client().stats().emits), 4);
    let first = image.run("main", 0).await?;
    assert_eq!(
        (first.value, &first.materialized[..]),
        (7, &["zero".to_string()][..])
    );
    assert!(image.run("main", 0).await?.materialized.is_empty());

    // a run that came just too late has a row without an object
    let rows = log.take();
    assert!(rows.iter().filter(|row| row.object_ns.is_some()).count() >= 5);
    for row in rows {
        assert_eq!((row.origin, row.error), (Origin::Lazy, None));
        let linked = row.object_ns.map(|ns| ns + row.link_ns.unwrap());
        assert!(linked.is_none_or(|ns| ns == row.total_ns));
    }
    s.shutdown().await
}

#[tokio::test]
async fn roots_are_linked_before_any_run() -> Result<()> {
    let s = service()?;
    let pool = Pool::new(s.client().with_timings(Timings::default()), WORKER, 2)?;
    let roots = ["main", "work", "inc", "twice"].map(String::from);
    let program = demo::program(demo::EXAMPLE)?;
    let image = pool.prepare(program, &roots, Limits::default()).await?;
    assert!((image.timings.iter()).all(|t| t.origin == Origin::Prelink));
    assert!(image.timings.iter().map(|t| &t.function).eq(&roots));
    let run = image.run("main", 20).await?;
    assert_eq!(run.value, 42);
    assert!(run.materialized.is_empty() && run.timings.is_empty());
    s.shutdown().await
}

#[tokio::test]
async fn recursion_needs_no_order() -> Result<()> {
    let s = service()?;
    let pool = Pool::new(s.client(), WORKER, 1)?;
    let program = demo::program(
        "main = ifzero done step\nstep = add 18446744073709551615 | call main\ndone = add 42",
    )?;
    let image = pool.prepare(program, &[], Limits::default()).await?;
    let run = image.run("main", 100).await?;
    assert_eq!(run.value, 42);
    assert_eq!(run.materialized, ["main", "step", "done"]);
    s.shutdown().await
}

#[tokio::test]
async fn a_failure_ends_only_the_run_that_meets_it() -> Result<()> {
    let s = service()?;
    let pool = Pool::new(s.client(), WORKER, 2)?;
    let p = demo::program(
        "main = call bad | call after\nbad = junk\nafter = add 1\nmissing = call absent",
    )?;
    let roots = ["bad".to_string()];
    let prelinked = pool.prepare(p.clone(), &roots, Limits::default());
    assert!(prelinked.await.is_err());
    let image = pool.prepare(p, &[], Limits::default()).await?;
    let e = image.run("main", 1).await.unwrap_err();
    assert!(e.to_string().contains("invalid demo instruction"), "{e:#}");
    // nothing asks for `after` behind the call that failed
    assert_eq!(count(&image.links.linked), 1);
    let e = image.run("missing", 1).await.unwrap_err();
    assert!(e.to_string().contains("absent"), "{e:#}");
    assert_eq!(image.run("after", 8).await?.value, 9);
    s.shutdown().await
}

#[tokio::test]
async fn a_name_that_does_not_exist_is_an_error_where_it_is_not_called() -> Result<()> {
    let s = service()?;
    let pool = Pool::new(s.client(), WORKER, 2)?;
    let factory = ImageFactory::default();
    // Both programs have the same `main`, as far as its inputs say.
    let program = |other: bool| {
        let functions = [
            ("main", "ifzero other inc"),
            ("inc", "add 1"),
            ("other", "add 2"),
        ];
        let sources = (functions.into_iter().take(2 + usize::from(other)))
            .map(|(name, source)| (name.to_string(), source.as_bytes().into()))
            .collect();
        Program::new(sources, [0; 32])
    };
    let limits = Limits::default();
    let (good, _) = factory.prepare(&pool, program(true)?, &[], &limits).await?;
    assert_eq!(good.run("main", 0).await?.value, 2);
    let (bad, _) = factory
        .prepare(&pool, program(false)?, &[], &limits)
        .await?;
    let e = bad.run("main", 5).await.unwrap_err();
    assert!(e.to_string().contains("jitter_call_other"), "{e:#}");
    assert_eq!(good.run("main", 5).await?.value, 6);
    s.shutdown().await
}

#[tokio::test]
async fn images_of_one_factory_share_bodies_but_not_versions() -> Result<()> {
    let s = service()?;
    let pool = Pool::new(s.client(), WORKER, 2)?;
    let factory = ImageFactory::default();
    assert!(!factory.is_warm());
    let limits = Limits::default();
    let first = demo::program("main = call middle\nmiddle = call leaf\nleaf = add 1")?;
    let edited = demo::program("main = call middle\nmiddle = call leaf\nleaf = add 2")?;

    let (old, worker) = factory.prepare(&pool, first.clone(), &[], &limits).await?;
    assert!(!worker.reused && worker.start.is_some() && factory.is_warm());
    assert_eq!(old.run("main", 10).await?.value, 11);
    let (new, worker) = factory.prepare(&pool, edited, &[], &limits).await?;
    assert!(worker.reused && worker.start.is_none());
    assert_eq!(old.pid(), new.pid());
    let (x, y) = tokio::join!(old.run("main", 10), new.run("main", 10));
    let (x, y) = (x?, y?);
    assert_eq!((x.value, y.value), (11, 12));
    // the entry and what the edit reaches, with one request between them
    assert_eq!(y.materialized, ["main", "leaf"]);
    assert_eq!(
        (count(&new.links.linked), count(&new.links.taken_over)),
        (1, 2)
    );

    let (again, _) = factory.prepare(&pool, first, &[], &limits).await?;
    assert_eq!(again.run("main", 10).await?.value, 11);
    assert_eq!(
        (count(&again.links.linked), count(&again.links.taken_over)),
        (0, 3)
    );
    assert_eq!(count(&s.client().stats().emits), 4);
    s.shutdown().await
}

#[tokio::test]
async fn warmed_functions_are_not_compiled_again() -> Result<()> {
    let s = service()?;
    let pool = Pool::new(s.client().with_timings(Timings::default()), WORKER, 2)?;
    let program = demo::program("main = call leaf\nleaf = add 2")?;
    assert_eq!(s.client().warm([program.get("leaf")?]).await?, 1);
    let image = pool
        .prepare(program, &["main".into()], Limits::default())
        .await?;
    let run = image.run("main", 10).await?;
    assert_eq!(run.value, 12);
    assert_eq!(run.timings[0].source, Some(Source::Native));
    assert_eq!(count(&s.client().stats().emits), 2);
    s.shutdown().await
}

/// How many processes a worker has forked that still run.
fn children(parent: u32) -> Result<usize> {
    let of_parent = |status: String| {
        let mut lines = status.lines().filter_map(|l| l.strip_prefix("PPid:"));
        lines.any(|id| id.trim() == parent.to_string())
    };
    Ok(std::fs::read_dir("/proc")?
        .flatten()
        .filter_map(|p| std::fs::read_to_string(p.path().join("status")).ok())
        .filter(|status| of_parent(status.clone()))
        .count())
}

async fn wait_children(parent: u32, n: usize) -> Result<()> {
    tokio::time::timeout(Duration::from_secs(4), async {
        while children(parent)? != n {
            tokio::time::sleep(Duration::from_millis(5)).await;
        }
        Ok(())
    })
    .await?
}

#[tokio::test]
async fn state_is_private_and_every_end_of_a_run_frees_its_place() -> Result<()> {
    let s = c_service()?;
    let pool = Pool::new(s.client(), WORKER, 1)?;
    let program = || -> Result<_> {
        let mut fixture = Fixture::new(&[(
            "main",
            "extern volatile unsigned long jitter_data_count;
            extern void jitter_abort(unsigned long) __attribute__((noreturn));
            unsigned long jitter_body_main(unsigned long x) {
                if (x == 0) for (;;) {}
                if (x == 1) __builtin_trap();
                if (x == 2) jitter_abort(77);
                return x + ++jitter_data_count;
            }",
        )])?;
        fixture.zeroed.push(Zeroed {
            name: "count".into(),
            bytes: 8,
            align: 8,
        });
        Ok(fixture)
    };
    let image = (pool.prepare(program()?, &["main".into()], Limits::default())).await?;
    let next = pool.prepare(program()?, &[], Limits::default()).await?;
    for _ in 0..3 {
        assert_eq!(image.run("main", 10).await?.value, 11);
    }
    let e = image.run("main", 1).await.unwrap_err();
    assert!(e.to_string().contains("worker stopped"), "{e:#}");
    let e = image.run("main", 2).await.unwrap_err();
    assert_eq!(e.downcast::<TestAbort>()?.0, 77);
    let short = Duration::from_millis(80);
    let e = image.run_with_timeout("main", 0, short).await.unwrap_err();
    assert!(e.is::<TestTimeout>(), "{e:#}");
    wait_children(image.pid(), 0).await?;

    let copy = image.clone();
    let spinning = tokio::spawn(async move { copy.run("main", 0).await });
    wait_children(image.pid(), 1).await?;
    // both images share the one place of their pool
    assert!(
        tokio::time::timeout(short, next.run("main", 9))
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

#[tokio::test]
async fn a_call_that_waits_for_its_body_keeps_every_argument() -> Result<()> {
    let s = c_service()?;
    let pool = Pool::new(s.client(), WORKER, 1)?;
    let parameters = "long a, long b, long c, long d, long e, long f, double p, double q, \
         double r, double s, double t, double u, double v, double w, long g, double x";
    let program = Fixture::new(&[
        (
            "main",
            &format!(
                "double jitter_call_mix({parameters});
                unsigned long jitter_body_main(unsigned long x) {{
                    return jitter_call_mix(x, 2, 3, 4, 5, 6, .5, 1.5, 2.5, 3.5, 4.5, 5.5, 6.5, 7.5,
                        7, 8.5) == x + 1234567.0;
                }}"
            ),
        ),
        (
            "mix",
            &format!(
                "double jitter_body_mix({parameters}) {{
                    int kept = b == 2 && c == 3 && d == 4 && e == 5 && f == 6 && g == 7
                        && p == .5 && q == 1.5 && r == 2.5 && s == 3.5 && t == 4.5 && u == 5.5
                        && v == 6.5 && w == 7.5 && x == 8.5;
                    return kept ? a + 1234567.0 : 0;
                }}"
            ),
        ),
    ])?;
    let image = pool.prepare(program, &[], Limits::default()).await?;
    let run = image.run("main", 1).await?;
    assert_eq!((run.value, run.materialized.len()), (1, 2));
    s.shutdown().await
}

#[tokio::test]
async fn runtime_functions_are_there_without_being_declared() -> Result<()> {
    let s = c_service()?;
    let pool = Pool::new(s.client(), WORKER, 1)?;
    let program = Fixture::new(&[(
        "main",
        "typedef unsigned __int128 u128; typedef __int128 i128;
        extern void *memcpy(void *, const void *, unsigned long);
        extern void *memmove(void *, const void *, unsigned long);
        extern void *memset(void *, int, unsigned long);
        unsigned long jitter_body_main(unsigned long n) {
            volatile u128 a = ((u128)n << 90) + 12345, b = ((u128)n << 40) + 7;
            volatile i128 c = -(i128)a, d = b;
            if (a / b * b + a % b != a || c / d * d + c % d != c || c % d > 0) return 1;
            char x[4096], y[4096];
            memset(x, (int)n, n);
            memcpy(y, x, n);
            memmove(y + 1, y, n - 1);
            return y[n - 1] == (char)n ? 42 : 2;
        }",
    )])?;
    let image = pool.prepare(program, &[], Limits::default()).await?;
    assert_eq!(image.run("main", 4000).await?.value, 42);
    s.shutdown().await
}

#[tokio::test]
async fn tables_are_placed_once_and_hold_functions_that_are_not_linked_yet() -> Result<()> {
    let s = c_service()?;
    let pool = Pool::new(s.client(), WORKER, 1)?;
    let factory = ImageFactory::default();
    let loads = Arc::new(AtomicUsize::new(0));
    let program = |number: u8| -> Result<_> {
        let mut fixture = Fixture::new(&[
            (
                "main",
                "typedef unsigned long (*f)(unsigned long);
                extern const f jitter_data_table[2];
                extern const unsigned char jitter_data_far[];
                static const unsigned long own[3] = {100, 200, 300};
                unsigned long jitter_body_main(unsigned long x) {
                    if ((unsigned long)jitter_data_far % 8192) return 0;
                    return jitter_data_table[x](own[x]) + jitter_data_far[5];
                }",
            ),
            (
                "one",
                "unsigned long jitter_body_one(unsigned long x) { return x + 1; }",
            ),
            (
                "two",
                "unsigned long jitter_body_two(unsigned long x) { return x + 2; }",
            ),
        ])?;
        let functions = vec![(0, "one".into()), (8, "two".into())];
        let table = Initializer::new(8, vec![0; 16], functions);
        fixture.initialized.insert("table".into(), table);
        let loads = loads.clone();
        let far = Initializer::deferred(6, 8192, move || {
            loads.fetch_add(1, Relaxed);
            Ok(vec![0, 0, 0, 0, 0, number])
        });
        fixture.initialized.insert("far".into(), far);
        Ok(fixture)
    };
    let limits = Limits::default();
    let (image, _) = factory.prepare(&pool, program(10)?, &[], &limits).await?;
    assert_eq!(loads.load(Relaxed), 0);
    let run = image.run("main", 1).await?;
    assert_eq!(
        (run.value, run.materialized),
        (212, vec!["main".into(), "two".into()])
    );
    assert_eq!(image.run("main", 0).await?.value, 111);
    assert_eq!(loads.load(Relaxed), 1);

    let (same, _) = factory.prepare(&pool, program(10)?, &[], &limits).await?;
    assert_eq!(same.run("main", 1).await?.value, 212);
    assert_eq!(count(&same.links.linked), 0);
    // the body that reads the table has its address in it
    let (other, _) = factory.prepare(&pool, program(20)?, &[], &limits).await?;
    assert_eq!(other.run("main", 1).await?.value, 222);
    assert_eq!(
        (count(&other.links.linked), count(&other.links.taken_over)),
        (1, 1)
    );
    assert_eq!(image.run("main", 1).await?.value, 212);
    s.shutdown().await
}

#[tokio::test]
async fn code_has_no_state_of_its_own() -> Result<()> {
    let s = c_service()?;
    let pool = Pool::new(s.client(), WORKER, 1)?;
    for (source, expected) in [
        (
            "static unsigned long n; unsigned long jitter_body_main(unsigned long x) { return n += x; }",
            "is not constant",
        ),
        (
            "static _Thread_local int n; unsigned long jitter_body_main(unsigned long x) { return n += x; }",
            "is not constant",
        ),
        (
            "unsigned long other; unsigned long jitter_body_main(unsigned long x) { return x; }",
            "is not constant",
        ),
        (
            "void other(void) {} unsigned long jitter_body_main(unsigned long x) { return x; }",
            "unexpected export",
        ),
        (
            "int getpid(void); unsigned long jitter_body_main(unsigned long x) { return getpid(); }",
            "unexpected import getpid",
        ),
        ("static void f(void) {}", "missing implementation"),
    ] {
        let program = Fixture::new(&[("main", source)])?;
        let image = pool.prepare(program, &[], Limits::default()).await?;
        let e = format!("{:#}", image.run("main", 1).await.unwrap_err());
        assert!(e.contains(expected), "{source}: {e}");
    }
    s.shutdown().await
}

#[tokio::test]
async fn an_early_worker_serves_only_the_settings_it_was_started_with() -> Result<()> {
    let s = service()?;
    let pool = Pool::new(s.client(), WORKER, 2)?;
    let limits = Limits::default();
    for (memory_bytes, expected) in [
        (limits.memory_bytes, true),
        (limits.memory_bytes * 2, false),
    ] {
        let factory = ImageFactory::default();
        let early = Limits {
            memory_bytes,
            ..Limits::default()
        };
        assert!(factory.prestart(WORKER, &early)?);
        assert!(!factory.prestart(WORKER, &early)?);
        assert!(!factory.is_warm());
        let program = demo::program("main = add 1")?;
        let (image, worker) = factory.prepare(&pool, program, &[], &limits).await?;
        assert!(!worker.reused);
        assert_eq!(worker.prestarted, expected);
        assert_eq!(image.run("main", 7).await?.value, 8);
    }
    s.shutdown().await
}

#[tokio::test]
async fn a_worker_that_died_is_replaced() -> Result<()> {
    let s = service()?;
    let pool = Pool::new(s.client(), WORKER, 2)?;
    let factory = ImageFactory::default();
    let program = demo::program("main = add 1")?;
    let limits = Limits::default();
    let (image, _) = factory
        .prepare(&pool, program.clone(), &[], &limits)
        .await?;
    assert_eq!(image.run("main", 1).await?.value, 2);
    let pid = image.pid();
    assert!(
        Command::new("kill")
            .args(["-9", &pid.to_string()])
            .status()?
            .success()
    );
    while image.is_live() {
        tokio::time::sleep(Duration::from_millis(1)).await;
    }
    assert!(image.run("main", 1).await.is_err());
    let (image, worker) = factory.prepare(&pool, program, &[], &limits).await?;
    assert!(!worker.reused && image.pid() != pid);
    assert_eq!(image.run("main", 1).await?.value, 2);
    drop((image, factory));
    assert!(!Path::new(&format!("/proc/{pid}")).exists());
    s.shutdown().await
}

struct BadResolver;

#[async_trait]
impl Revision for BadResolver {
    async fn resolve(&self, name: &str) -> Result<Option<Function>> {
        if name == "stuck" {
            std::future::pending::<()>().await;
        }
        Function::new("wrong", b"add 9".as_slice().into(), [0; 32]).map(Some)
    }
}

#[tokio::test]
async fn a_program_that_answers_wrongly_or_never_is_contained() -> Result<()> {
    let s = service()?;
    let pool = Pool::new(s.client(), WORKER, 2)?;
    let snapshot = Snapshot::from(BadResolver);
    assert!(snapshot.get("bad name").await.is_err());
    let bad = pool.prepare(snapshot, &[], Limits::default()).await?;
    let e = bad.run("main", 1).await.unwrap_err();
    assert!(e.to_string().contains("wrong"), "{e:#}");
    let short = Duration::from_millis(15);
    let e = bad.run_with_timeout("stuck", 1, short).await.unwrap_err();
    assert!(e.is::<TestTimeout>(), "{e:#}");
    assert_eq!(count(&s.client().stats().emits), 0);
    s.shutdown().await
}

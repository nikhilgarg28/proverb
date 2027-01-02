//! Runs of whole images, in processes of the `jitter-worker` executable.
use anyhow::{Context, Result, bail, ensure};
use jitter::{
    Client, Function, Initializer, Origin, Program, Revision, Snapshot, Source, Timings, Zeroed,
    demo,
    isolate::{Changes, ImageFactory, Linked, TestAbort, TestTimeout, Whole, offers},
    store::Memory,
};
use std::{
    collections::BTreeMap,
    io::{BufRead, BufReader},
    process::{Command, Stdio},
    sync::{
        Arc, LazyLock,
        atomic::{AtomicU64, AtomicUsize, Ordering::Relaxed},
    },
    thread,
    time::{Duration, Instant},
};
use tokio::runtime::Runtime;

/// Enough for whatever a test does that is not to run out of time.
const BUDGET: Duration = Duration::from_secs(30);

/// For the stores.
static RUNTIME: LazyLock<Runtime> = LazyLock::new(|| Runtime::new().unwrap());

fn factory() -> ImageFactory {
    ImageFactory::new(env!("CARGO_BIN_EXE_jitter-worker"), 512 << 20)
}

fn count(counter: &AtomicU64) -> u64 {
    counter.load(Relaxed)
}

fn client_of(store: Arc<Memory>, codegen: impl jitter::Codegen + 'static) -> Result<Client> {
    Client::new(RUNTIME.handle().clone(), store, Arc::new(codegen))
}

fn client() -> Result<Client> {
    client_of(Arc::default(), demo::Native)
}

/// Functions written in C, for what the demo language cannot say. The
/// source of each is what defines `jitter_body_NAME`.
struct C;

impl jitter::Codegen for C {
    fn identity(&self) -> &str {
        "cc"
    }
    fn emit(&self, function: &Function) -> Result<Vec<u8>> {
        let dir = tempfile::tempdir()?;
        let (source_path, object) = (dir.path().join("f.c"), dir.path().join("f.o"));
        std::fs::write(&source_path, function.source())?;
        let mut compiler = Command::new("cc");
        // Linux's object format, with Apple's calls. It has no way to say where
        // Apple's check of large frames is.
        #[cfg(target_os = "macos")]
        compiler
            .args(["-target", "arm64-apple-macosx14-elf"])
            .args(["-fno-stack-check", "-fno-common"]);
        let status = compiler
            .args(["-c", "-O1", "-fPIC", "-fno-stack-protector", "-o"])
            .args([&object, &source_path])
            .status()?;
        ensure!(status.success(), "cc failed");
        Ok(std::fs::read(object)?)
    }
}

fn c_client() -> Result<Client> {
    client_of(Arc::default(), C)
}

/// C functions with the storage that they use.
struct Fixture {
    functions: Program,
    zeroed: Vec<Zeroed>,
    initialized: BTreeMap<String, Arc<Initializer>>,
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

impl Revision for Fixture {
    fn resolve(&self, name: &str) -> Result<Option<Function>> {
        self.functions.resolve(name)
    }
    fn retained(&self, name: &str) -> Option<Function> {
        self.functions.retained(name)
    }
    fn zeroed(&self) -> &[Zeroed] {
        &self.zeroed
    }
    fn initialized(&self) -> &BTreeMap<String, Arc<Initializer>> {
        &self.initialized
    }
}

#[test]
fn runs_share_linked_bodies_and_link_only_what_is_called() -> Result<()> {
    let client = client()?;
    let log = Timings::default();
    let timed = client.with_timings(log.clone());
    let (image, _) = factory().prepare(&timed, demo::program(demo::EXAMPLE)?, &[])?;
    thread::scope(|scope| {
        for first in 1..=8 {
            let image = &image;
            scope.spawn(move || {
                for n in (first..=300).step_by(8) {
                    assert_eq!(image.run("main", n, BUDGET).unwrap().value, 2 * n + 2);
                }
            });
        }
    });
    assert_eq!(count(&image.links.linked), 4);
    assert_eq!(count(&client.stats().emitted), 4);
    let first = image.run("main", 0, BUDGET)?;
    assert_eq!(
        (first.value, &first.materialized[..]),
        (7, &["zero".to_string()][..])
    );
    assert!(image.run("main", 0, BUDGET)?.materialized.is_empty());

    // a run that came just too late has a row without an object
    let rows = log.take();
    assert!(rows.iter().filter(|row| row.object_ns.is_some()).count() >= 5);
    for row in rows {
        assert_eq!((row.origin, row.error), (Origin::Lazy, None));
        let linked = row.object_ns.map(|ns| ns + row.link_ns.unwrap());
        assert!(linked.is_none_or(|ns| ns == row.total_ns));
    }
    Ok(())
}

#[test]
fn roots_are_linked_before_any_run() -> Result<()> {
    let client = client()?;
    let client = client.with_timings(Timings::default());
    let roots = ["main", "work", "inc", "twice"].map(String::from);
    let program = demo::program(demo::EXAMPLE)?;
    let (image, _) = factory().prepare(&client, program, &roots)?;
    assert!((image.timings.iter()).all(|t| t.origin == Origin::Prelink));
    assert!(image.timings.iter().map(|t| &t.function).eq(&roots));
    let run = image.run("main", 20, BUDGET)?;
    assert_eq!(run.value, 42);
    assert!(run.materialized.is_empty() && run.timings.is_empty());
    Ok(())
}

#[test]
fn recursion_needs_no_order() -> Result<()> {
    let client = client()?;
    let factory = factory();
    let program = demo::program(
        "main = ifzero done step\nstep = add 18446744073709551615 | call main\ndone = add 42",
    )?;
    let (image, _) = factory.prepare(&client, program, &[])?;
    let run = image.run("main", 100, BUDGET)?;
    assert_eq!(run.value, 42);
    assert_eq!(run.materialized, ["main", "step", "done"]);
    Ok(())
}

#[test]
fn a_failure_ends_only_the_run_that_meets_it() -> Result<()> {
    let client = client()?;
    let factory = factory();
    let p = demo::program(
        "main = call bad | call after\nbad = junk\nafter = add 1\nmissing = call absent",
    )?;
    let roots = ["bad".to_string()];
    let prelinked = factory.prepare(&client, p.clone(), &roots);
    assert!(prelinked.is_err());
    let (image, _) = factory.prepare(&client, p, &[])?;
    let e = image.run("main", 1, BUDGET).unwrap_err();
    assert!(e.to_string().contains("invalid demo instruction"), "{e:#}");
    // nothing asks for `after` behind the call that failed
    assert_eq!(count(&image.links.linked), 1);
    let e = image.run("missing", 1, BUDGET).unwrap_err();
    assert!(e.to_string().contains("absent"), "{e:#}");
    assert_eq!(image.run("after", 8, BUDGET)?.value, 9);
    Ok(())
}

#[test]
fn a_name_that_does_not_exist_is_an_error_where_it_is_not_called() -> Result<()> {
    let client = client()?;
    let factory = factory();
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
    let (good, _) = factory.prepare(&client, program(true)?, &[])?;
    assert_eq!(good.run("main", 0, BUDGET)?.value, 2);
    let (bad, _) = factory.prepare(&client, program(false)?, &[])?;
    let e = bad.run("main", 5, BUDGET).unwrap_err();
    assert!(e.to_string().contains("jitter_call_other"), "{e:#}");
    assert_eq!(good.run("main", 5, BUDGET)?.value, 6);
    Ok(())
}

#[test]
fn images_of_one_factory_share_bodies_but_not_versions() -> Result<()> {
    let client = client()?;
    let factory = factory();
    let first = demo::program("main = call middle\nmiddle = call leaf\nleaf = add 1")?;
    let edited = demo::program("main = call middle\nmiddle = call leaf\nleaf = add 2")?;

    let (old, worker) = factory.prepare(&client, first.clone(), &[])?;
    assert!(!worker.reused && worker.start.is_some());
    assert_eq!(old.run("main", 10, BUDGET)?.value, 11);
    let (new, worker) = factory.prepare(&client, edited, &[])?;
    assert!(worker.reused && worker.start.is_none());
    assert_eq!(old.pid(), new.pid());
    let (x, y) = (old.run("main", 10, BUDGET)?, new.run("main", 10, BUDGET)?);
    assert_eq!((x.value, y.value), (11, 12));
    // the entry and what the edit reaches, with one request between them
    assert_eq!(y.materialized, ["main", "leaf"]);
    assert_eq!(
        (count(&new.links.linked), count(&new.links.taken_over)),
        (1, 2)
    );

    let (again, _) = factory.prepare(&client, first, &[])?;
    assert_eq!(again.run("main", 10, BUDGET)?.value, 11);
    assert_eq!(
        (count(&again.links.linked), count(&again.links.taken_over)),
        (0, 3)
    );
    assert_eq!(count(&client.stats().emitted), 4);
    Ok(())
}

#[test]
fn a_later_compiler_takes_the_objects_of_an_earlier_one() -> Result<()> {
    let store = Arc::new(Memory::default());
    let program = demo::program("main = call leaf\nleaf = add 2")?;
    for source in [Source::Emitted, Source::Stored] {
        let client = client_of(store.clone(), demo::Native)?;
        let timed = client.with_timings(Timings::default());
        let (image, _) = factory().prepare(&timed, program.clone(), &[])?;
        let run = image.run("main", 10, BUDGET)?;
        assert_eq!(run.value, 12);
        assert_eq!(run.timings.len(), 2);
        assert!((run.timings.iter()).all(|row| row.source == Some(source)));
        client.saved();
    }
    Ok(())
}

/// The processes that a worker has forked and that still run.
#[cfg(target_os = "macos")]
fn children(parent: u32) -> Result<Vec<u32>> {
    let found = Command::new("pgrep")
        .args(["-P", &parent.to_string()])
        .output()?;
    let found = String::from_utf8(found.stdout)?;
    Ok(found.lines().map(str::parse).collect::<Result<_, _>>()?)
}

/// The processes that a worker has forked and that still run.
#[cfg(target_os = "linux")]
fn children(parent: u32) -> Result<Vec<u32>> {
    let of_parent = |process: std::fs::DirEntry| {
        let status = std::fs::read_to_string(process.path().join("status")).ok()?;
        let mut lines = status.lines().filter_map(|l| l.strip_prefix("PPid:"));
        let ours = lines.any(|id| id.trim() == parent.to_string());
        ours.then(|| process.file_name().to_str()?.parse().ok())?
    };
    Ok(std::fs::read_dir("/proc")?
        .flatten()
        .filter_map(of_parent)
        .collect())
}

fn exists(process: u32) -> bool {
    // SAFETY: Only asks whether there is such a process.
    unsafe { libc::kill(process as i32, 0) == 0 }
}

fn wait_children(parent: u32, n: usize) -> Result<()> {
    let started = Instant::now();
    while children(parent)?.len() != n {
        ensure!(started.elapsed() < Duration::from_secs(4), "not {n} runs");
        thread::sleep(Duration::from_millis(5));
    }
    Ok(())
}

#[test]
fn state_is_private_and_no_end_of_a_run_leaves_its_process() -> Result<()> {
    let client = c_client()?;
    let factory = factory();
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
    let (image, _) = factory.prepare(&client, program()?, &["main".into()])?;
    let (next, _) = factory.prepare(&client, program()?, &[])?;
    for _ in 0..3 {
        assert_eq!(image.run("main", 10, BUDGET)?.value, 11);
    }
    let e = image.run("main", 1, BUDGET).unwrap_err();
    assert!(e.to_string().contains("worker stopped"), "{e:#}");
    let e = image.run("main", 2, BUDGET).unwrap_err();
    assert_eq!(e.downcast::<TestAbort>()?.0, 77);
    let short = Duration::from_millis(80);
    let e = image.run("main", 0, short).unwrap_err();
    assert!(e.is::<TestTimeout>(), "{e:#}");
    wait_children(image.pid(), 0)?;

    // a run that goes on does not hold up others
    let long = Duration::from_millis(400);
    thread::scope(|scope| -> Result<()> {
        let spinning = scope.spawn(|| image.run("main", 0, long));
        wait_children(image.pid(), 1)?;
        assert_eq!(next.run("main", 9, BUDGET)?.value, 10);
        assert!(!spinning.is_finished());
        assert!(spinning.join().unwrap().unwrap_err().is::<TestTimeout>());
        Ok(())
    })?;
    wait_children(image.pid(), 0)?;
    assert_eq!(image.run("main", 23, BUDGET)?.value, 24);
    assert_eq!(next.run("main", 23, BUDGET)?.value, 24);
    Ok(())
}

#[test]
fn a_call_that_waits_for_its_body_keeps_every_argument() -> Result<()> {
    let client = c_client()?;
    let factory = factory();
    // More than there are registers for on any CPU. `z` needs all of its
    // register, and the result goes where a hidden argument says.
    let parameters = "long a, long b, long c, long d, long e, long f, double p, double q, \
         double r, double s, double t, double u, double v, pair z, long g, long h, long i, \
         double x";
    let types = "typedef double pair __attribute__((vector_size(16)));
         typedef struct { double sum; long more[7]; } large;";
    let program = Fixture::new(&[
        (
            "main",
            &format!(
                "{types}
                large jitter_call_mix({parameters});
                unsigned long jitter_body_main(unsigned long x) {{
                    pair z = {{ 7.5, 9.5 }};
                    large result = jitter_call_mix(x, 2, 3, 4, 5, 6, .5, 1.5, 2.5, 3.5, 4.5, 5.5,
                        6.5, z, 7, 8, 9, 8.5);
                    return result.sum == x + 1234567.0 && result.more[6] == 8;
                }}"
            ),
        ),
        (
            "mix",
            &format!(
                "{types}
                large jitter_body_mix({parameters}) {{
                    int kept = b == 2 && c == 3 && d == 4 && e == 5 && f == 6 && g == 7 && h == 8
                        && i == 9 && p == .5 && q == 1.5 && r == 2.5 && s == 3.5 && t == 4.5
                        && u == 5.5 && v == 6.5 && z[0] == 7.5 && z[1] == 9.5 && x == 8.5;
                    large result = {{ kept ? a + 1234567.0 : 0, {{ [6] = h }} }};
                    return result;
                }}"
            ),
        ),
    ])?;
    let (image, _) = factory.prepare(&client, program, &[])?;
    let run = image.run("main", 1, BUDGET)?;
    assert_eq!((run.value, run.materialized.len()), (1, 2));
    Ok(())
}

/// `count` functions that add their number to what they get.
fn adders(count: usize) -> Vec<(String, String)> {
    let adder = |i| (format!("f{i}"), adds(&format!("f{i}"), i as u32));
    (0..count).map(adder).collect()
}

/// C that calls each of them once, from `first` on, and adds up the results.
fn sum_of_adders(first: usize, count: usize) -> String {
    let calls = (0..count).map(|i| format!("sum += jitter_call_f{}(n);", (first + i) % count));
    calls.collect()
}

fn declared(count: usize) -> String {
    let declare = |i| format!("unsigned long jitter_call_f{i}(unsigned long);");
    (0..count).map(declare).collect()
}

/// The threads of a run get to functions that others of them are waiting for,
/// or just got.
#[test]
fn threads_of_a_run_share_what_it_asks_for() -> Result<()> {
    const COUNT: usize = 40;
    const THREADS: usize = 4;
    let client = c_client()?;
    let mut functions = adders(COUNT);
    let mut main = format!(
        "{} void *jitter_thread_start(void (*)(void **, void **), void *);
        void *jitter_thread_join(void *);",
        declared(COUNT)
    );
    for thread in 0..THREADS {
        main += &format!("void jitter_call_work{thread}(void **, void **);");
        let work = format!(
            "{} void jitter_body_work{thread}(void **result, void **argument) {{
                unsigned long n = (unsigned long)*argument, sum = 0;
                for (int i = 0; i < 100; i++) {{ {} }}
                *result = (void *)sum;
            }}",
            declared(COUNT),
            sum_of_adders(thread * 7, COUNT)
        );
        functions.push((format!("work{thread}"), work));
    }
    let each = |f: fn(usize) -> String| (0..THREADS).map(f).collect::<String>();
    main += &format!(
        "unsigned long jitter_body_main(unsigned long n) {{
            void *threads[{THREADS}];
            unsigned long sum = jitter_call_f0(n);
            {} {}
            return sum;
        }}",
        each(|i| format!("threads[{i}] = jitter_thread_start(jitter_call_work{i}, (void *)n);")),
        each(|i| format!("sum += (unsigned long)jitter_thread_join(threads[{i}]);")),
    );
    functions.push(("main".into(), main));
    let functions: Vec<_> = functions.iter().map(|(n, s)| (&n[..], &s[..])).collect();
    let expected = |n| {
        let once = COUNT as u64 * n + (COUNT * (COUNT - 1) / 2) as u64;
        n + THREADS as u64 * 100 * once
    };
    let factory = factory();
    // The second image finds all bodies, but its first run still asks for them.
    for _ in 0..2 {
        let (image, _) = factory.prepare(&client, Fixture::new(&functions)?, &[])?;
        for n in [3, 4] {
            assert_eq!(image.run("main", n, BUDGET)?.value, expected(n));
        }
    }
    assert_eq!(count(&client.stats().emitted), functions.len() as u64);
    Ok(())
}

/// Runs that started before a function was linked for another one of them.
#[test]
fn runs_that_go_on_get_what_others_asked_for() -> Result<()> {
    const COUNT: usize = 60;
    let client = c_client()?;
    let main = format!(
        "{} unsigned long jitter_body_main(unsigned long n) {{
            unsigned long sum = 0;
            {}
            return sum;
        }}",
        declared(COUNT),
        // Longer than linking takes, so that the runs meet again and again.
        sum_of_adders(0, COUNT).replace(';', "; for (volatile int i = 0; i < 20000; i++) {}")
    );
    let mut functions = adders(COUNT);
    functions.push(("main".into(), main));
    let functions: Vec<_> = functions.iter().map(|(n, s)| (&n[..], &s[..])).collect();
    let (image, _) = factory().prepare(&client, Fixture::new(&functions)?, &[])?;
    let linked = thread::scope(|scope| {
        let runs: Vec<_> = (0..8u64)
            .map(|n| {
                let image = &image;
                scope.spawn(move || {
                    let run = image.run("main", n, BUDGET).unwrap();
                    assert_eq!(
                        run.value,
                        COUNT as u64 * n + (COUNT * (COUNT - 1) / 2) as u64
                    );
                    run.materialized.len()
                })
            })
            .collect();
        runs.into_iter()
            .map(|run| run.join().unwrap())
            .sum::<usize>()
    });
    assert_eq!(linked, functions.len());
    Ok(())
}

/// Each new body is next to the one that ran just before it, so a CPU may have
/// fetched what was there earlier.
#[test]
fn new_code_next_to_code_that_ran_is_what_runs() -> Result<()> {
    const COUNT: u64 = 400;
    let calls: Vec<_> = (0..COUNT).map(|i| format!("call f{i}")).collect();
    let mut text = format!("main = {}\n", calls.join(" | "));
    for i in 0..COUNT {
        text += &format!("f{i} = add {i}\n");
    }
    let (image, _) = factory().prepare(&client()?, demo::program(&text)?, &[])?;
    for n in [1, 7] {
        assert_eq!(
            image.run("main", n, BUDGET)?.value,
            n + COUNT * (COUNT - 1) / 2
        );
    }
    Ok(())
}

/// A `bl` of 64-bit ARM reaches 128 MiB.
#[test]
fn a_call_can_go_farther_than_one_instruction_reaches() -> Result<()> {
    let client = c_client()?;
    let source = "extern const unsigned char jitter_data_wide[];
        unsigned long jitter_call_near(unsigned long);
        void *memset(void *, int, unsigned long);
        unsigned long jitter_body_main(unsigned long n) {
            volatile unsigned long size = 8;
            unsigned long all;
            memset(&all, 1, size);
            return jitter_call_near(n) + jitter_data_wide[n] + (all & 1);
        }";
    let near = adds("near", 1);
    let mut program = Fixture::new(&[("main", source), ("near", &near)])?;
    let mut wide = vec![0; 130 << 20];
    wide[5] = 30;
    let wide = Initializer::new(8, wide, vec![]);
    program.initialized.insert("wide".into(), wide.into());
    let (image, _) = factory().prepare(&client, program, &[])?;
    assert_eq!(image.run("main", 5, BUDGET)?.value, 37);
    Ok(())
}

#[test]
fn runtime_functions_are_there_without_being_declared() -> Result<()> {
    let client = c_client()?;
    let factory = factory();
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
    let (image, _) = factory.prepare(&client, program, &[])?;
    assert_eq!(image.run("main", 4000, BUDGET)?.value, 42);
    Ok(())
}

#[test]
fn tables_are_placed_once_and_hold_functions_that_are_not_linked_yet() -> Result<()> {
    let client = c_client()?;
    let factory = factory();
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
        fixture.initialized.insert("table".into(), table.into());
        let loads = loads.clone();
        let far = Initializer::deferred(6, 8192, move || {
            loads.fetch_add(1, Relaxed);
            Ok(vec![0, 0, 0, 0, 0, number])
        });
        fixture.initialized.insert("far".into(), far.into());
        Ok(fixture)
    };
    let (image, _) = factory.prepare(&client, program(10)?, &[])?;
    assert_eq!(loads.load(Relaxed), 0);
    let run = image.run("main", 1, BUDGET)?;
    assert_eq!(
        (run.value, run.materialized),
        (212, vec!["main".into(), "two".into()])
    );
    assert_eq!(image.run("main", 0, BUDGET)?.value, 111);
    assert_eq!(loads.load(Relaxed), 1);

    let (same, _) = factory.prepare(&client, program(10)?, &[])?;
    assert_eq!(same.run("main", 1, BUDGET)?.value, 212);
    assert_eq!(count(&same.links.linked), 0);
    // The body that reads the table has its address in it. The functions of
    // the table are what they were.
    let (other, _) = factory.prepare(&client, program(20)?, &[])?;
    assert_eq!(other.run("main", 1, BUDGET)?.value, 222);
    assert_eq!(
        (count(&other.links.linked), count(&other.links.taken_over)),
        (1, 2)
    );
    assert_eq!(image.run("main", 1, BUDGET)?.value, 212);
    Ok(())
}

/// `main` goes from `left` to `right`, which points back, and adds what it
/// finds on the way.
fn circle(number: u8) -> Result<Fixture> {
    let mut fixture = Fixture::new(&[
        (
            "main",
            "typedef unsigned long u;
            struct node { const struct node *next; u (*f)(u); u number; };
            extern const struct node jitter_data_left;
            u jitter_body_main(u x) {
                const struct node *left = &jitter_data_left, *right = left->next;
                if (right->next != left) return 0;
                return left->f(left->number) + right->f(right->number);
            }",
        ),
        ("one", &adds("one", 1)),
        ("two", &adds("two", 2)),
    ])?;
    for (name, next, function, number) in [
        ("left", "right", "one", 10),
        ("right", "left", "two", number),
    ] {
        let mut bytes = vec![0; 24];
        bytes[16] = number;
        let mut node = Initializer::new(8, bytes, vec![(8, function.into())]);
        node.data = vec![(0, next.into())];
        fixture.initialized.insert(name.into(), node.into());
    }
    Ok(fixture)
}

#[test]
fn tables_can_point_to_each_other() -> Result<()> {
    let client = c_client()?;
    let factory = factory();
    let run = |number, linked| -> Result<()> {
        let (image, _) = factory.prepare(&client, circle(number)?, &[])?;
        let value = image.run("main", 0, BUDGET)?.value;
        assert_eq!(value, 13 + u64::from(number));
        assert_eq!(count(&image.links.linked), linked);
        Ok(())
    };
    run(20, 3)?;
    run(20, 0)?;
    // The table that `main` reads is what it was, but has to point to the
    // other one where that is now.
    run(30, 1)?;
    run(20, 0)?;
    run(30, 0)?;

    // a whole program follows a change behind the table that it reads
    let mut linked = Linked::new(&factory, &client, circle(40)?, "main", 1)?;
    assert_eq!(exit_code(&linked.whole()?, 0), 53);
    let changes = Changes {
        data: ["right".to_string()].into(),
        ..Changes::default()
    };
    linked.update(&client, circle(50)?, &changes, 1)?;
    assert_eq!(exit_code(&linked.whole()?, 0), 63);

    let mut undeclared = circle(20)?;
    undeclared.initialized.remove("right");
    assert!(factory.prepare(&client, undeclared, &[]).is_err());
    Ok(())
}

#[test]
fn code_has_no_state_of_its_own() -> Result<()> {
    let client = c_client()?;
    let factory = factory();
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
        let (image, _) = factory.prepare(&client, program, &[])?;
        let e = format!("{:#}", image.run("main", 1, BUDGET).unwrap_err());
        assert!(e.contains(expected), "{source}: {e}");
    }
    Ok(())
}

#[test]
fn an_early_worker_serves_the_first_image() -> Result<()> {
    let client = client()?;
    let factory = factory();
    assert!(factory.prestart()? && !factory.prestart()?);
    let program = demo::program("main = add 1")?;
    let (image, worker) = factory.prepare(&client, program, &[])?;
    assert!(!worker.reused && worker.prestarted);
    assert_eq!(image.run("main", 7, BUDGET)?.value, 8);
    assert!(!factory.prestart()?);
    Ok(())
}

/// What a process has open as this descriptor.
fn open_file(pid: u32, fd: u32) -> Result<String> {
    if cfg!(target_os = "linux") {
        let to = std::fs::read_link(format!("/proc/{pid}/fd/{fd}"))?;
        return Ok(to.display().to_string());
    }
    let (pid, fd) = (pid.to_string(), fd.to_string());
    let found = Command::new("/usr/sbin/lsof")
        .args(["-a", "-p", &pid, "-d", &fd, "-Fn"])
        .output()?;
    let found = String::from_utf8(found.stdout)?;
    let name = found.lines().find_map(|line| line.strip_prefix('n'));
    Ok(name.unwrap_or_default().to_string())
}

#[test]
fn a_run_writes_its_errors_where_its_host_does_and_the_worker_keeps_no_stream() -> Result<()> {
    // `fstat`, without the C library
    let source = "unsigned long jitter_body_inode(unsigned long fd) {
        unsigned long stat[18], result;
    #ifdef __APPLE__
        register unsigned long x0 __asm__(\"x0\") = fd, x16 __asm__(\"x16\") = 339;
        register unsigned long *x1 __asm__(\"x1\") = stat;
        __asm__ volatile(\"svc #0x80\" : \"+r\"(x0) : \"r\"(x1), \"r\"(x16) : \"memory\", \"cc\");
        result = x0;
    #elif defined(__aarch64__)
        register unsigned long x0 __asm__(\"x0\") = fd, x8 __asm__(\"x8\") = 80;
        register unsigned long *x1 __asm__(\"x1\") = stat;
        __asm__ volatile(\"svc #0\" : \"+r\"(x0) : \"r\"(x1), \"r\"(x8) : \"memory\");
        result = x0;
    #else
        __asm__ volatile(\"syscall\" : \"=a\"(result)
            : \"0\"(5ul), \"D\"(fd), \"S\"(stat) : \"rcx\", \"r11\", \"memory\");
    #endif
        return result ? 0 : stat[1];
    }";
    let program = Fixture::new(&[("inode", source)])?;
    let (image, _) = factory().prepare(&c_client()?, program, &[])?;
    let host = rustix::fs::fstat(std::io::stderr())?.st_ino;
    assert_eq!(image.run("inode", 2, BUDGET)?.value, host);
    for stream in 0..3 {
        assert_eq!(open_file(image.pid(), stream)?, "/dev/null");
    }
    Ok(())
}

#[test]
fn a_worker_that_died_is_replaced() -> Result<()> {
    let client = client()?;
    let factory = factory();
    let program = demo::program("main = add 1")?;
    let (image, _) = factory.prepare(&client, program.clone(), &[])?;
    assert_eq!(image.run("main", 1, BUDGET)?.value, 2);
    let pid = image.pid();
    // SAFETY: Ends the worker, a process of this test.
    assert_eq!(unsafe { libc::kill(pid as i32, libc::SIGKILL) }, 0);
    while image.is_live() {
        thread::sleep(Duration::from_millis(1));
    }
    assert!(image.run("main", 1, BUDGET).is_err());
    let (image, worker) = factory.prepare(&client, program, &[])?;
    assert!(!worker.reused && image.pid() != pid);
    assert_eq!(image.run("main", 1, BUDGET)?.value, 2);
    drop((image, factory));
    assert!(!exists(pid));
    Ok(())
}

const ENDLESS: &str = "unsigned long jitter_body_main(unsigned long x) { for (;;) {} }";

#[test]
fn a_run_ends_with_its_worker() -> Result<()> {
    let program = Fixture::new(&[("main", ENDLESS)])?;
    let (image, _) = factory().prepare(&c_client()?, program, &["main".into()])?;
    thread::scope(|scope| {
        let started = Instant::now();
        let run = scope.spawn(|| image.run("main", 0, BUDGET));
        wait_children(image.pid(), 1)?;
        // SAFETY: Ends the worker, a process of this test.
        assert_eq!(unsafe { libc::kill(image.pid() as i32, libc::SIGKILL) }, 0);
        let e = run.join().unwrap().unwrap_err();
        assert!(!e.is::<TestTimeout>(), "{e:#}");
        ensure!(started.elapsed() < BUDGET / 2, "it went on");
        Ok(())
    })
}

/// This test starts itself as a compiler that runs something without an end.
#[test]
fn no_process_outlives_a_compiler_that_is_killed() -> Result<()> {
    const COMPILER: &str = "JITTER_TEST_COMPILER";
    const NAME: &str = "no_process_outlives_a_compiler_that_is_killed";
    if std::env::var_os(COMPILER).is_some() {
        let program = Fixture::new(&[("main", ENDLESS)])?;
        let (image, _) = factory().prepare(&c_client()?, program, &["main".into()])?;
        println!("\nworker {}", image.pid());
        image.run("main", 0, BUDGET)?;
    }
    let mut compiler = Command::new(std::env::current_exe()?)
        .args(["--exact", NAME, "--nocapture"])
        .env(COMPILER, "")
        .stdout(Stdio::piped())
        .spawn()?;
    let lines = BufReader::new(compiler.stdout.take().unwrap()).lines();
    let worker = lines
        .map_while(Result::ok)
        .find_map(|line| line.strip_prefix("worker ")?.parse().ok());
    let worker = worker.context("no worker")?;
    wait_children(worker, 1)?;
    let run = children(worker)?[0];
    assert!(exists(worker) && exists(run));
    compiler.kill()?;
    compiler.wait()?;
    let started = Instant::now();
    while exists(worker) || exists(run) {
        if started.elapsed() > BUDGET / 2 {
            // SAFETY: Ends the two processes that should have ended.
            unsafe {
                libc::kill(worker as i32, libc::SIGKILL);
                libc::kill(run as i32, libc::SIGKILL);
            }
            bail!("a process outlived the compiler");
        }
        thread::sleep(Duration::from_millis(5));
    }
    Ok(())
}

struct BadResolver;

impl Revision for BadResolver {
    fn resolve(&self, name: &str) -> Result<Option<Function>> {
        if name == "slow" {
            thread::sleep(Duration::from_millis(400));
            return Function::new(name, b"add 9".as_slice().into(), [0; 32]).map(Some);
        }
        Function::new("wrong", b"add 9".as_slice().into(), [0; 32]).map(Some)
    }
}

#[test]
fn a_program_that_answers_wrongly_or_late_is_contained() -> Result<()> {
    let client = client()?;
    let factory = factory();
    let snapshot = Snapshot::from(BadResolver);
    assert!(snapshot.get("bad name").is_err());
    let (bad, _) = factory.prepare(&client, snapshot, &[])?;
    let e = bad.run("main", 1, BUDGET).unwrap_err();
    assert!(e.to_string().contains("wrong"), "{e:#}");
    let short = Duration::from_millis(200);
    let e = bad.run("slow", 1, short).unwrap_err();
    assert!(e.is::<TestTimeout>(), "{e:#}");
    // but what it waited for is there for the next
    assert_eq!(bad.run("slow", 1, short)?.value, 10);
    Ok(())
}

extern "C" fn end_with(code: u64) -> ! {
    // SAFETY: Ends this process at once.
    unsafe { libc::_exit(code as i32) }
}

/// Enter a program in a process of its own, and return its exit code.
fn exit_code(whole: &Whole, n: u64) -> i32 {
    // SAFETY: The new process only maps memory and calls into it.
    let child = unsafe { libc::fork() };
    if child == 0 {
        // SAFETY: A test maps nothing at these addresses, and the function
        // has this type.
        let result = unsafe { whole.enter(end_with) }.map(
            |main| unsafe { std::mem::transmute::<*const (), extern "C" fn(u64) -> u64>(main) }(n),
        );
        end_with(result.unwrap_or(255));
    }
    let mut status = 0;
    // SAFETY: Waits for the process started above.
    assert_eq!(unsafe { libc::waitpid(child, &mut status, 0) }, child);
    assert!(libc::WIFEXITED(status), "{status:x}");
    libc::WEXITSTATUS(status)
}

const WHOLE_MAIN: &str = "typedef unsigned long u;
    void *memset(void *, int, u);
    extern u (*jitter_data_table[2])(u);
    extern char jitter_data_state[64];
    void jitter_abort(u) __attribute__((noreturn));
    u jitter_call_main(u);
    u jitter_body_main(u n) {
        if (n > 40) jitter_abort(n);
        if (n > 0) return jitter_call_main(n - 1);
        volatile u size = 64;
        memset(jitter_data_state, 1, size);
        return jitter_data_table[jitter_data_state[63]](30);
    }";

/// A program whose `main` calls the second function of a table.
fn whole_program(second: &str, others: &[(&str, &str)]) -> Result<Fixture> {
    let first = "unsigned long jitter_body_first(unsigned long n) { return 0; }";
    let mut functions = vec![("main", WHOLE_MAIN), ("first", first)];
    functions.extend(others);
    let mut fixture = Fixture::new(&functions)?;
    fixture.zeroed.push(Zeroed {
        name: "state".into(),
        bytes: 64,
        align: 16,
    });
    let functions = vec![(0, "first".into()), (8, second.into())];
    let table = Initializer::new(8, vec![0; 16], functions);
    fixture.initialized.insert("table".into(), table.into());
    Ok(fixture)
}

fn adds(name: &str, more: u32) -> String {
    format!("unsigned long jitter_body_{name}(unsigned long n) {{ return n + {more}; }}")
}

const CALLS_LAST: &str = "unsigned long jitter_call_last(unsigned long);
    unsigned long jitter_body_second(unsigned long n) { return jitter_call_last(n) + 1; }";

#[test]
fn a_whole_program_runs_without_its_compiler() -> Result<()> {
    let factory = factory();
    let client = c_client()?;
    let mut linked = vec![];
    for (more, threads) in [(1, 4), (2, 1)] {
        let last = adds("last", more);
        let others = [("second", CALLS_LAST), ("last", &last), ("unused", "no C")];
        let program = whole_program("second", &others)?;
        let program = Linked::new(&factory, &client, program, "main", threads)?;
        linked.push((more, program.whole()?));
        client.saved();
    }
    assert!(Linked::new(&factory, &client, whole_program("missing", &[])?, "main", 2).is_err());
    // All but `last` are the bodies of the first program.
    assert_eq!(count(&client.stats().emitted), 5);
    drop((factory, client));
    for (more, whole) in &linked {
        for (n, expected) in [(0, 31 + more), (3, 31 + more), (41, 41)] {
            assert_eq!(exit_code(whole, n), expected as i32);
        }
    }
    Ok(())
}

#[test]
fn a_whole_program_has_storage_of_no_bytes() -> Result<()> {
    let main = "typedef unsigned long u;
        extern const u *const jitter_data_table[2]; extern const u jitter_data_none[];
        u jitter_body_main(u n) {
            return (jitter_data_table[0] == jitter_data_none) + *jitter_data_table[1] + n;
        }";
    let mut program = Fixture::new(&[("main", main)])?;
    let mut table = Initializer::new(8, vec![0; 16], vec![]);
    table.data = vec![(0, "none".into()), (8, "some".into())];
    for (name, storage) in [
        ("none", Initializer::new(8, vec![], vec![])),
        (
            "some",
            Initializer::new(8, vec![40, 0, 0, 0, 0, 0, 0, 0], vec![]),
        ),
        ("table", table),
    ] {
        program.initialized.insert(name.into(), storage.into());
    }
    let linked = Linked::new(&factory(), &c_client()?, program, "main", 1)?;
    assert_eq!(exit_code(&linked.whole()?, 1), 42);
    Ok(())
}

#[test]
fn a_whole_program_calls_the_c_library() -> Result<()> {
    const MAIN: &str = "typedef unsigned long u;
        void *malloc(u); void *aligned_alloc(u, u); void free(void *);
        int jitter_outside_abs(int);
        u jitter_outside_strlen(const char *);
        u jitter_body_main(u n) {
            char *a = malloc(8), *b = aligned_alloc(64, 64);
            a[0] = a[1] = b[0] = 'x'; a[2] = 0;
            u r = jitter_outside_abs(-(int)n) + jitter_outside_strlen(a) + (u)b % 64;
            free(a); free(b);
            return r;
        }";
    assert!(offers("abs") && !offers("no_such_function") && !offers(""));
    let (factory, client) = (factory(), c_client()?);
    let linked = Linked::new(
        &factory,
        &client,
        Fixture::new(&[("main", MAIN)])?,
        "main",
        1,
    )?;
    assert_eq!(exit_code(&linked.whole()?, 30), 32);
    let missing = "unsigned long jitter_outside_no_such_function(unsigned long);
        unsigned long jitter_body_main(unsigned long n) { return jitter_outside_no_such_function(n); }";
    let program = Fixture::new(&[("main", missing)])?;
    assert!(Linked::new(&factory, &client, program, "main", 1).is_err());
    // An earlier program of the space may have called what this process lacks.
    let mut whole = linked.whole()?;
    whole.outside.push("no_such_function".into());
    assert_eq!(exit_code(&whole, 30), 32);
    whole.library = Some("/no/such/library".into());
    assert_eq!(exit_code(&whole, 30), 255);
    // A test process only allocates.
    let (image, _) = factory.prepare(&client, Fixture::new(&[("main", MAIN)])?, &[])?;
    assert!(image.run("main", 1, BUDGET).is_err());
    let allocates = MAIN
        .replace("int jitter_outside_abs(int);", "")
        .replace("u jitter_outside_strlen(const char *);", "")
        .replace("jitter_outside_abs", "")
        .replace("jitter_outside_strlen(a)", "a[2] + 2");
    let (image, _) = factory.prepare(&client, Fixture::new(&[("main", &allocates)])?, &[])?;
    assert_eq!(image.run("main", 0, BUDGET)?.value, 2);
    Ok(())
}

#[test]
fn a_whole_program_goes_on_with_what_changed() -> Result<()> {
    let factory = factory();
    let client = c_client()?;
    let changes = |functions: &[&str], data: &[&str]| {
        let all = |names: &[&str]| names.iter().map(|name| name.to_string()).collect();
        Changes {
            functions: all(functions),
            data: all(data),
        }
    };
    let [one, two, five] = [1, 2, 5].map(|more| adds("last", more));
    let first = [("second", CALLS_LAST), ("last", &one)];
    let program = whole_program("second", &first)?;
    let mut linked = Linked::new(&factory, &client, program, "main", 1)?;
    let before = linked.whole()?;
    let work = |linked: &Linked| {
        let links = &linked.links;
        let work = (count(&links.linked), count(&links.taken_over));
        links.linked.store(0, Relaxed);
        links.taken_over.store(0, Relaxed);
        work
    };
    assert_eq!(work(&linked), (4, 0));

    // a body, and one that nothing calls
    let next = [("second", CALLS_LAST), ("last", &two), ("unused", "no C")];
    let program = whole_program("second", &next)?;
    linked.update(&client, program, &changes(&["last", "unused"], &[]), 1)?;
    assert_eq!(work(&linked), (1, 0));
    assert_eq!(exit_code(&linked.whole()?, 0), 33);

    // the table has another function, and two are gone
    let next = [("third", adds("third", 9)), ("last", five)];
    let next = next.each_ref().map(|(name, source)| (*name, &source[..]));
    let program = || whole_program("third", &next);
    let gone = changes(&["second", "last"], &["table"]);
    linked.update(&client, program()?, &gone, 4)?;
    // `main` has the address of the table in it
    assert_eq!(work(&linked), (3, 0));
    assert_eq!(exit_code(&linked.whole()?, 0), 39);

    // back to the first program, which is still there
    let program = whole_program("second", &first)?;
    let back = changes(&["second", "last", "third"], &["table"]);
    linked.update(&client, program, &back, 1)?;
    assert_eq!(work(&linked), (0, 3));
    assert_eq!(exit_code(&linked.whole()?, 0), 32);

    // a function that is out of reach can fail an update, but not a new start
    let broken = [("second", "no C"), ("third", &adds("third", 9)[..])];
    let program = || whole_program("third", &broken);
    let changed = changes(&["second", "last"], &["table"]);
    assert!(linked.update(&client, program()?, &changed, 1).is_err());
    let linked = Linked::new(&factory, &client, program()?, "main", 1)?;
    assert!(linked.lasts(&factory));
    assert_eq!(work(&linked), (0, 3));
    assert_eq!(exit_code(&linked.whole()?, 0), 39);
    assert_eq!(exit_code(&before, 0), 32);
    Ok(())
}

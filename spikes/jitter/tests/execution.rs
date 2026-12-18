use jitter::{
    Client, Config, Execution, Priority, Program, Service, demo,
    store::{Disk, Memory, Store},
};
use std::{
    process::Command,
    sync::{Arc, atomic::Ordering::Relaxed},
};

fn start(store: Arc<dyn Store>) -> Service {
    Service::start(
        Config::default(),
        store,
        Arc::new(demo::compiler()),
        Arc::new(demo::Llvm),
    )
    .unwrap()
}

async fn run(c: &Client, p: &Program, inputs: &[u64]) -> anyhow::Result<Execution> {
    // Only trusted local demo programs and private test stores.
    unsafe { c.execute(p.clone(), inputs.to_vec()).await }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn untaken_edge_stays_cold_and_repeated_calls_bypass_service() {
    let s = start(Arc::new(Memory::default()));
    let c = s.client();
    let p = demo::program(demo::EXAMPLE).unwrap();
    let r = run(&c, &p, &[20, 21, 30]).await.unwrap();
    assert_eq!(r.results, [42, 44, 62]);
    assert_eq!(r.materialized, ["main", "work", "twice", "inc"]);
    assert_eq!(c.stats().compiles.load(Relaxed), 4);
    assert_eq!(c.stats().native_hits.load(Relaxed), 0);
    let r = run(&c, &p, &[0, 10]).await.unwrap();
    assert_eq!(r.results, [7, 22]);
    assert_eq!(r.materialized, ["main", "zero", "work", "twice", "inc"]);
    assert_eq!(c.stats().native_hits.load(Relaxed), 4);
    assert_eq!(c.stats().emits.load(Relaxed), 5);
    s.shutdown().await.unwrap();
}

#[tokio::test]
async fn simultaneous_snapshots_have_distinct_callees_and_share_caller() {
    let s = start(Arc::new(Memory::default()));
    let c = s.client();
    let p = demo::program("main = call f | add 1\nf = mul 2").unwrap();
    let q = demo::program("main = call f | add 1\nf = mul 3").unwrap();
    let (first, second) = tokio::join!(run(&c, &p, &[20, 12]), run(&c, &q, &[20, 12]));
    assert_eq!(first.unwrap().results, [41, 25]);
    assert_eq!(second.unwrap().results, [61, 37]);
    assert_eq!(run(&c, &p, &[20]).await.unwrap().results, [41]);
    assert_eq!(c.stats().emits.load(Relaxed), 3);
    assert_eq!(c.stats().compiles.load(Relaxed), 3);
    s.shutdown().await.unwrap();
}

#[tokio::test]
async fn recursive_calls_link_without_compiler_dependency_cycles() {
    let s = start(Arc::new(Memory::default()));
    let p = demo::program(
        "main = ifzero done step\nstep = add 18446744073709551615 | call main\ndone = add 42",
    )
    .unwrap();
    let r = run(&s.client(), &p, &[100, 0]).await.unwrap();
    assert_eq!(r.results, [42, 42]);
    assert_eq!(r.materialized, ["main", "step", "done"]);
    s.shutdown().await.unwrap();
}

#[tokio::test]
async fn failed_lazy_materialization_discards_result_and_next_session_works() {
    let s = start(Arc::new(Memory::default()));
    let bad = demo::program("main = ifzero bad good | add 9\nbad = junk\ngood = mul 3").unwrap();
    let c = s.client();
    assert_eq!(run(&c, &bad, &[1]).await.unwrap().results, [12]);
    let err = run(&c, &bad, &[0]).await.unwrap_err();
    assert!(
        err.to_string().contains("invalid demo instruction"),
        "{err}"
    );
    let missing = demo::program("main = call absent").unwrap();
    assert!(
        run(&c, &missing, &[1])
            .await
            .unwrap_err()
            .to_string()
            .contains("jitter_call_absent")
    );
    let good = demo::program("main = add 12").unwrap();
    assert_eq!(run(&c, &good, &[30]).await.unwrap().results, [42]);
    s.shutdown().await.unwrap();
}

#[tokio::test]
async fn prefetch_warms_object_without_loading_it_into_guest() {
    let s = start(Arc::new(Memory::default()));
    let c = s.client();
    let p = demo::program(demo::EXAMPLE).unwrap();
    c.request(p.get("zero").unwrap(), Priority::Prefetch)
        .await
        .unwrap();
    assert_eq!(
        run(&c, &p, &[20]).await.unwrap().materialized,
        ["main", "work", "twice", "inc"]
    );
    assert_eq!(run(&c, &p, &[0]).await.unwrap().results, [7]);
    assert_eq!(c.stats().native_hits.load(Relaxed), 2);
    s.shutdown().await.unwrap();
}

#[test]
fn disk_cache_survives_exit_and_repairs_corruption() {
    let dir = tempfile::tempdir().unwrap();
    let run_cli = || {
        let output = Command::new(env!("CARGO_BIN_EXE_jitter"))
            .arg("--cache")
            .arg(dir.path())
            .args(["--cache-backend", "files"])
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        String::from_utf8(output.stdout).unwrap()
    };
    assert!(run_cli().contains("compiles: 4, emits: 4"));
    assert!(run_cli().contains("native_hits: 4, ir_hits: 0, compiles: 0, emits: 0"));
    let mut objects = 0;
    for entry in std::fs::read_dir(dir.path()).unwrap() {
        let path = entry.unwrap().path();
        let bytes = std::fs::read(&path).unwrap();
        if bytes[32..].starts_with(b"\x7fELF") {
            objects += 1;
            std::fs::write(path, b"broken").unwrap();
        }
    }
    assert_eq!(objects, 4);
    let repair = run_cli();
    assert!(
        repair.contains("ir_hits: 4, compiles: 0, emits: 4"),
        "{repair}"
    );
    assert!(repair.contains("store_errors: 4"));
    assert!(run_cli().contains("native_hits: 4"));
}

#[tokio::test]
async fn disk_records_bind_key_as_well_as_content() {
    let tmp = tempfile::tempdir().unwrap();
    let d = Disk::open(tmp.path()).await.unwrap();
    let a = [1; 32];
    let b = [2; 32];
    d.put(a, Arc::from(&b"a"[..])).await.unwrap();
    let path = |key| {
        tmp.path()
            .join(blake3::Hash::from_bytes(key).to_hex().as_str())
    };
    std::fs::copy(path(a), path(b)).unwrap();
    assert!(d.get(b).await.is_err());
}

#[tokio::test]
async fn memory_budget_evicts_oldest_and_preserves_outstanding_references() {
    let m = Memory::new(256);
    let (a, b, c) = ([1; 32], [2; 32], [3; 32]);
    m.put(a, Arc::from([10])).await.unwrap();
    let held = m.get(a).await.unwrap().unwrap();
    m.put(b, Arc::from([20])).await.unwrap();
    m.put(c, Arc::from([30])).await.unwrap();
    assert!(m.get(a).await.unwrap().is_none());
    assert_eq!(&*held, &[10]);
    m.put(b, Arc::from([40; 256])).await.unwrap();
    assert!(m.get(c).await.unwrap().is_none());
    assert_eq!(m.get(b).await.unwrap().unwrap().len(), 256);
}

#[test]
fn large_lazy_manifest_tears_down_and_one_leaf_edit_rebuilds_just_one_object() {
    // A fresh process for each revision also exercises ORC and allocator teardown.
    use std::fmt::Write;
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("chain.jit");
    let cache = dir.path().join("artifacts");
    let mut chain = "main = call f1\n".to_string();
    for i in 1..99 {
        writeln!(chain, "f{i} = add 1 | call f{}", i + 1).unwrap();
    }
    for i in 0..900 {
        writeln!(chain, "cold{i} = add {i}").unwrap();
    }
    for (leaf, hits, emitted) in [(1, 0, 100), (1, 100, 0), (2, 99, 1), (1, 100, 0)] {
        std::fs::write(&path, format!("{chain}f99 = add {leaf}\n")).unwrap();
        let out = Command::new(env!("CARGO_BIN_EXE_jitter"))
            .arg("--program")
            .arg(&path)
            .arg("--cache")
            .arg(&cache)
            .args(["--shards", "4", "0", "1"])
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{:?}: {}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
        let text = String::from_utf8(out.stdout).unwrap();
        assert!(!text.contains("cold"));
        assert!(text.contains(&format!("outputs [{}, {}]", 98 + leaf, 99 + leaf)));
        assert!(
            text.contains(&format!(
                "native_hits: {hits}, ir_hits: 0, compiles: {emitted}, emits: {emitted}"
            )),
            "{text}"
        );
    }
}

#[tokio::test]
async fn first_use_times_through_orc_ready_once_per_body_per_session() {
    use jitter::{Origin, Source, Timings};
    let s = start(Arc::new(Memory::default()));
    let log = Timings::default();
    let c = s.client().with_timings(log.clone());
    let p = demo::program(demo::EXAMPLE).unwrap();
    for source in [Source::Compiler, Source::Native] {
        let run = run(&c, &p, &[20, 21]).await.unwrap();
        assert_eq!(run.results, [42, 44]);
        let rows = log.take();
        assert_eq!(
            rows.iter().map(|r| &r.function).collect::<Vec<_>>(),
            run.materialized.iter().collect::<Vec<_>>()
        );
        assert_eq!(rows.len(), 4);
        for r in rows {
            assert!(r.error.is_none());
            assert_eq!(r.origin, Origin::Lazy);
            assert_eq!(r.source, Some(source));
            assert_eq!(r.object_ns.unwrap() + r.orc_ns.unwrap(), r.total_ns);
            assert!(r.orc_ns.unwrap() > 0);
            if source == Source::Native {
                assert_eq!(
                    r.stages.compiler_ns + r.stages.codegen_ns + r.stages.ir_lookup_ns,
                    0
                );
            } else {
                assert!(r.stages.compiler_ns > 0 && r.stages.codegen_ns > 0);
            }
        }
    }
    assert!(log.take().is_empty());
    s.shutdown().await.unwrap();
}

#[test]
fn timings_json_separates_prefetch_and_preserves_failed_requests() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("program.jit");
    let report = dir.path().join("timing.json");
    for (body, linked) in [
        ("add 1", Some(true)),
        ("call absent", Some(false)),
        ("junk", None),
    ] {
        std::fs::write(&source, format!("main = {body}\nunused = add 1")).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_jitter"))
            .arg("--program")
            .arg(&source)
            .arg("--timings-json")
            .arg(&report)
            .args(["--timings", "--prefetch", "unused", "--runs", "2"])
            .output()
            .unwrap();
        let ok = linked == Some(true);
        assert_eq!(output.status.success(), ok);
        assert!(String::from_utf8_lossy(&output.stderr).contains("p95"));
        let doc: serde_json::Value =
            serde_json::from_slice(&std::fs::read(&report).unwrap()).unwrap();
        assert_eq!(
            doc["runs"].as_array().unwrap().len(),
            if ok { 2 } else { 1 }
        );
        let row = &doc["runs"][0]["events"][0];
        assert_eq!(row["function"], "main");
        assert_eq!(row["error"].is_null(), ok);
        assert_eq!(row["object_ns"].is_number(), linked.is_some());
        assert_eq!(row["orc_ns"].is_number(), linked.is_some());
        if ok {
            let pre = &doc["prefetch"][0];
            assert_eq!(pre["function"], "unused");
            assert_eq!(pre["origin"], "prefetch");
            assert!(pre["orc_ns"].is_null());
        }
    }
}

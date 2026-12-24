use crate::{
    Bytes, ChannelCompiler, Codegen, Compiler, Config, Function,
    Priority::{Demand, Prefetch},
    Service, demo,
    store::Memory,
};
use anyhow::Result;
use async_trait::async_trait;
use std::{
    sync::{Arc, atomic::Ordering::Relaxed},
    time::Duration,
};
use tokio::time::timeout;

fn one() -> Function {
    demo::program("main = add 1").unwrap().get("main").unwrap()
}

#[tokio::test]
async fn coalesce_and_cancel_one_waiter_without_cancelling_shared_work() {
    shared_demand(false).await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn hosted_shards_coalesce_drain_and_close() {
    shared_demand(true).await;
}

#[tokio::test]
async fn hosted_shards_require_independent_runtime_progress() {
    assert!(
        Service::start_on_host(
            Config::default(),
            Arc::new(Memory::default()),
            Arc::new(demo::compiler()),
            Arc::new(demo::Native),
        )
        .is_err()
    );
}

async fn shared_demand(hosted: bool) {
    let (compiler, mut queue) = ChannelCompiler::channel("controlled".into(), 4);
    let start = if hosted {
        Service::start_on_host
    } else {
        Service::start
    };
    let s = start(
        Config::default(),
        Arc::new(Memory::default()),
        Arc::new(compiler),
        Arc::new(demo::Native),
    )
    .unwrap();
    let c = s.client();
    let mut tasks = vec![];
    for _ in 0..32 {
        let c = c.clone();
        tasks.push(tokio::spawn(async move { c.request(one(), Demand).await }));
    }
    let request = queue.recv().await.unwrap();
    timeout(Duration::from_secs(3), async {
        while c.stats().joined.load(Relaxed) < 31 {
            tokio::task::yield_now().await;
        }
    })
    .await
    .unwrap();
    tasks.pop().unwrap().abort();
    let ir = demo::compiler()
        .compile(request.function, Demand)
        .await
        .unwrap();
    request.reply.send(Ok(ir)).unwrap();
    for t in tasks {
        assert!(t.await.unwrap().unwrap().starts_with(b"\x7fELF"));
    }
    assert_eq!(c.stats().compiles.load(Relaxed), 1);
    assert_eq!(c.stats().emits.load(Relaxed), 1);
    s.shutdown().await.unwrap();
    assert!(c.request(one(), Demand).await.is_err());
}

#[tokio::test]
async fn demand_during_a_packed_lookup_promotes_the_single_compiler_request() -> Result<()> {
    use tokio::sync::Notify;
    struct Paused {
        ir: crate::Key,
        reading: Notify,
        release: Notify,
    }
    #[async_trait]
    impl crate::store::Store for Paused {
        async fn get(&self, key: crate::Key) -> Result<Option<Bytes>> {
            if key == self.ir {
                self.reading.notify_one();
                self.release.notified().await;
            }
            Ok(None)
        }
        async fn put(&self, _: crate::Key, _: Bytes) -> Result<()> {
            Ok(())
        }
    }
    let (compiler, mut queue) = ChannelCompiler::channel("controlled".into(), 1);
    let store = Arc::new(Paused {
        ir: one().ir_slot(compiler.identity()).key(),
        reading: Notify::new(),
        release: Notify::new(),
    });
    let service = Service::start(
        Config {
            shards: 1,
            concurrent_per_shard: 1,
            ..Default::default()
        },
        store.clone(),
        Arc::new(compiler),
        Arc::new(demo::Native),
    )?;
    let c = service.client();
    let demand = async {
        store.reading.notified().await;
        c.request(one(), Demand).await
    };
    let dispatch = async {
        while c.stats().joined.load(Relaxed) == 0 {
            tokio::task::yield_now().await;
        }
        store.release.notify_one();
        let job = queue.recv().await.unwrap();
        assert_eq!(job.priority, Demand);
        let ir = demo::compiler().compile(job.function, job.priority).await;
        job.reply.send(ir).unwrap();
    };
    let (a, b, ()) = timeout(Duration::from_secs(3), async {
        tokio::join!(c.request(one(), Prefetch), demand, dispatch)
    })
    .await?;
    assert_eq!(a?, b?);
    assert_eq!(c.stats().compiles.load(Relaxed), 1);
    assert_eq!(c.stats().emits.load(Relaxed), 1);
    service.shutdown().await
}

#[tokio::test]
async fn demand_joins_a_full_shard_and_shares_prefetch_failure() {
    let cfg = Config {
        shards: 1,
        concurrent_per_shard: 1,
        ..Default::default()
    };
    let (compiler, mut queue) = ChannelCompiler::channel("controlled".into(), 4);
    let service = Service::start(
        cfg,
        Arc::new(Memory::default()),
        Arc::new(compiler),
        Arc::new(demo::Native),
    )
    .unwrap();
    let c = service.client();
    let prefetch = c.request(one(), Prefetch);
    let demand = async {
        let job = queue.recv().await.unwrap();
        assert_eq!(job.priority, Prefetch);
        let release = async {
            while c.stats().joined.load(Relaxed) == 0 {
                tokio::task::yield_now().await;
            }
            job.reply
                .send(Err(anyhow::anyhow!("shared failure")))
                .unwrap();
        };
        tokio::join!(c.request(one(), Demand), release).0
    };
    timeout(Duration::from_secs(3), async {
        let (first, second) = tokio::join!(prefetch, demand);
        for result in [first, second] {
            assert!(result.unwrap_err().to_string().contains("shared failure"));
        }
    })
    .await
    .unwrap();
    assert_eq!(c.stats().compiles.load(Relaxed), 1);
    service.shutdown().await.unwrap();
}

#[tokio::test]
async fn demand_beats_already_queued_prefetch() {
    let cfg = Config {
        shards: 1,
        concurrent_per_shard: 1,
        ..Default::default()
    };
    let (compiler, mut queue) = ChannelCompiler::channel("controlled".into(), 4);
    let s = Service::start(
        cfg,
        Arc::new(Memory::default()),
        Arc::new(compiler),
        Arc::new(demo::Native),
    )
    .unwrap();
    let c = s.client();
    let p = demo::program(demo::EXAMPLE).unwrap();
    let first = async {
        let _ = c.request(p.get("main").unwrap(), Prefetch).await;
    };
    let enqueued = async {
        let blocker = queue.recv().await.unwrap();
        let low = c.request(p.get("twice").unwrap(), Prefetch);
        let high = c.request(p.get("zero").unwrap(), Demand);
        tokio::pin!(low, high);
        // Poll each future to pending so the two messages are definitely queued.
        tokio::select! { biased; _=&mut low=>panic!(), _=&mut high=>panic!(), _=async{}=>{} }
        drop(blocker);
        let urgent = queue.recv().await.unwrap();
        assert_eq!(urgent.function.name(), "zero");
        assert_eq!(urgent.priority, Demand);
        drop(urgent);
        let background = queue.recv().await.unwrap();
        assert_eq!(background.function.name(), "twice");
        drop(background);
        assert!(low.await.is_err() && high.await.is_err());
    };
    timeout(Duration::from_secs(3), async {
        tokio::join!(first, enqueued);
    })
    .await
    .unwrap();
    s.shutdown().await.unwrap();
}

#[tokio::test]
async fn timed_out_job_is_retryable() {
    let cfg = Config {
        timeout: Duration::from_millis(400),
        ..Default::default()
    };
    let (compiler, mut queue) = ChannelCompiler::channel("controlled".into(), 4);
    let s = Service::start(
        cfg,
        Arc::new(Memory::default()),
        Arc::new(compiler),
        Arc::new(demo::Native),
    )
    .unwrap();
    let c = s.client();
    let receiver = async {
        let req = queue.recv().await.unwrap();
        let retry = queue.recv().await.unwrap();
        assert!(req.reply.is_closed());
        let bytes = demo::compiler()
            .compile(retry.function, Demand)
            .await
            .unwrap();
        retry.reply.send(Ok(bytes)).unwrap();
    };
    let send = async {
        assert!(
            c.request(one(), Demand)
                .await
                .unwrap_err()
                .to_string()
                .contains("timed out")
        );
        c.request(one(), Demand).await.unwrap();
    };
    timeout(Duration::from_secs(3), async {
        tokio::join!(receiver, send);
    })
    .await
    .unwrap();
    s.shutdown().await.unwrap();
}
struct Backend(&'static str);
impl Codegen for Backend {
    fn identity(&self) -> &str {
        self.0
    }
    fn emit(&self, f: &Function, ir: &[u8]) -> Result<Vec<u8>> {
        demo::Native.emit(f, ir)
    }
}
struct Version(&'static str);
#[async_trait]
impl Compiler for Version {
    fn identity(&self) -> &str {
        self.0
    }
    async fn compile(&self, f: Function, p: crate::Priority) -> Result<Bytes> {
        demo::compiler().compile(f, p).await
    }
}

#[tokio::test]
async fn backend_change_keeps_ir_compiler_change_invalidates_both() {
    let store = Arc::new(Memory::default());
    for (frontend, backend, expected) in [
        ("f1", "b1", (1, 1, 0, 0)),
        ("f1", "b2", (0, 1, 1, 0)),
        ("f2", "b2", (1, 1, 0, 0)),
        ("f1", "b1", (0, 0, 0, 1)),
    ] {
        let s = Service::start(
            Config::default(),
            store.clone(),
            Arc::new(Version(frontend)),
            Arc::new(Backend(backend)),
        )
        .unwrap();
        let c = s.client();
        c.request(one(), Demand).await.unwrap();
        let stats = c.stats();
        assert_eq!(
            (
                stats.compiles.load(Relaxed),
                stats.emits.load(Relaxed),
                stats.ir_hits.load(Relaxed),
                stats.native_hits.load(Relaxed)
            ),
            expected
        );
        s.shutdown().await.unwrap();
    }
}

#[tokio::test]
async fn failed_request_does_not_poison_subsequent_lookups() {
    let (compiler, mut rx) = ChannelCompiler::channel("controlled".into(), 4);
    let s = Service::start(
        Config::default(),
        Arc::new(Memory::default()),
        Arc::new(compiler),
        Arc::new(demo::Native),
    )
    .unwrap();
    let c = s.client();
    let compiler = async {
        drop(rx.recv().await.unwrap());
        let req = rx.recv().await.unwrap();
        req.reply
            .send(demo::compiler().compile(req.function, Demand).await)
            .unwrap();
    };
    let client = async {
        assert!(
            c.request(one(), Demand)
                .await
                .unwrap_err()
                .to_string()
                .contains("dropped response")
        );
        c.request(one(), Demand).await.unwrap();
    };
    tokio::join!(compiler, client);
    s.shutdown().await.unwrap();
}

#[tokio::test]
async fn changed_declaration_environment_is_a_cache_miss() {
    let s = Service::start(
        Config::default(),
        Arc::new(Memory::default()),
        Arc::new(demo::compiler()),
        Arc::new(demo::Native),
    )
    .unwrap();
    let c = s.client();
    c.request(one(), Demand).await.unwrap();
    let program = demo::program("main = add 1\nnew_symbol = mul 2").unwrap();
    c.request(program.get("main").unwrap(), Demand)
        .await
        .unwrap();
    assert_eq!(c.stats().compiles.load(Relaxed), 2);
    s.shutdown().await.unwrap();
}

#[tokio::test]
async fn demand_joining_prefetch_only_records_its_own_wait() {
    use crate::{Origin, Source, Timings};
    let (compiler, mut queue) = ChannelCompiler::channel("controlled".into(), 4);
    let s = Service::start(
        Config::default(),
        Arc::new(Memory::default()),
        Arc::new(compiler),
        Arc::new(demo::Native),
    )
    .unwrap();
    let log = Timings::default();
    let c = s.client().with_timings(log.clone());
    let prefetch = c.request(one(), Prefetch);
    let waiter = async {
        let job = queue.recv().await.unwrap();
        let release = async {
            while c.stats().joined.load(Relaxed) == 0 {
                tokio::task::yield_now().await;
            }
            job.reply
                .send(demo::compiler().compile(job.function, Prefetch).await)
                .unwrap();
        };
        let (res, ()) = tokio::join!(c.request(one(), Demand), release);
        res.unwrap()
    };
    timeout(Duration::from_secs(3), async {
        let (a, b) = tokio::join!(prefetch, waiter);
        assert_eq!(a.unwrap(), b);
    })
    .await
    .unwrap();
    let mut events = log.take();
    assert_eq!(events.len(), 2);
    events.sort_by_key(|e| e.origin == Origin::Demand);
    assert_eq!(events[0].source, Some(Source::Compiler));
    let follower = &events[1];
    assert_eq!(follower.source, Some(Source::Joined));
    assert_eq!(follower.origin, Origin::Demand);
    assert_eq!(follower.stages.compiler_ns + follower.stages.codegen_ns, 0);
    assert!(follower.stages.shared_wait_ns > 0);
    assert_eq!(
        follower.object_ns,
        Some(follower.stages.queue_ns + follower.stages.shared_wait_ns)
    );
    assert!(follower.link_ns.is_none());
    s.shutdown().await.unwrap();
}

#[tokio::test]
async fn an_eager_writer_can_seed_ir_without_a_service() -> Result<()> {
    let store = Arc::new(Memory::default());
    let f = one();
    let ir = demo::compiler().compile(f.clone(), Demand).await?;
    crate::IrSlot::new("eager/v1", f.name(), f.source(), &f.environment())
        .publish(store.as_ref(), ir)
        .await?;
    let (compiler, queue) = ChannelCompiler::channel("eager/v1".to_string(), 1);
    drop(queue); // any request to the compiler fails
    let service = Service::start(
        Config::default(),
        store,
        Arc::new(compiler),
        Arc::new(demo::Native),
    )?;
    let client = service.client();
    let first = client.request(f.clone(), Demand).await?;
    assert_eq!(first, client.request(f, Demand).await?);
    let stats = client.stats();
    assert_eq!(stats.compiles.load(Relaxed), 0);
    assert_eq!(stats.ir_hits.load(Relaxed), 1);
    assert_eq!(stats.native_hits.load(Relaxed), 1);
    service.shutdown().await
}

#[tokio::test]
async fn only_invalid_cached_ir_is_recompiled() -> Result<()> {
    use crate::store::Store;
    struct Backend;
    impl Codegen for Backend {
        fn identity(&self) -> &str {
            "ir-repair-test"
        }
        fn emit(&self, f: &Function, ir: &[u8]) -> Result<Vec<u8>> {
            match ir {
                b"invalid" => Err(anyhow::anyhow!("bad schema").context(crate::InvalidIr)),
                b"unavailable" => anyhow::bail!("backend unavailable"),
                _ => demo::Native.emit(f, ir),
            }
        }
    }
    let store = Arc::new(Memory::default());
    let compiler = Arc::new(demo::compiler());
    let f = one();
    let slot = f.ir_slot(compiler.identity());
    let service = Service::start(
        Config::default(),
        store.clone(),
        compiler.clone(),
        Arc::new(Backend),
    )?;
    let client = service.client();
    slot.publish(store.as_ref(), Bytes::from(&b"unavailable"[..]))
        .await?;
    assert!(client.request(f.clone(), Demand).await.is_err());
    assert_eq!(client.stats().compiles.load(Relaxed), 0);

    slot.publish(store.as_ref(), Bytes::from(&b"invalid"[..]))
        .await?;
    let obj = client.request(f.clone(), Demand).await?;
    let expected = compiler.compile(f.clone(), Demand).await?;
    assert_eq!(store.get(slot.key()).await?, Some(expected));
    assert_eq!(client.request(f, Demand).await?, obj);
    let stats = client.stats();
    assert_eq!(stats.compiles.load(Relaxed), 1);
    assert_eq!(stats.store_errors.load(Relaxed), 1);
    assert_eq!(stats.native_hits.load(Relaxed), 1);
    service.shutdown().await
}

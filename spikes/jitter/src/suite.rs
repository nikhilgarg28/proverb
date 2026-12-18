//! CLI adapter for the language-independent image API.
use anyhow::{Context, Result, ensure};
use jitter::{
    Client, Program, Timing, Timings,
    isolate::{Limits, Pool, TestRun},
};
use std::{sync::Arc, time::Instant};
use tokio::task::JoinSet;

#[derive(Default)]
pub struct Suite {
    pub no_promote: bool,
    pub jobs: Option<usize>,
    pub cases: Vec<(String, u64)>,
    pub roots: Vec<String>,
    pub all: bool,
    pub limits: Limits,
}
#[derive(serde::Serialize)]
pub struct Case {
    entry: String,
    input: u64,
    result: Result<TestRun, String>,
}

impl Suite {
    pub async fn run(
        self,
        client: Client,
        program: Program,
        runs: usize,
        log: Option<&Timings>,
        show: bool,
        report: &mut super::Report,
    ) -> Result<()> {
        let jobs = self.jobs.unwrap_or(1);
        let pool =
            Pool::new(client, std::env::current_exe()?, jobs)?.with_promotion(!self.no_promote);
        let roots = if self.all {
            program.functions().map(|f| f.name().to_owned()).collect()
        } else {
            self.roots
        };
        let start = Instant::now();
        let image = pool.prepare(program, &roots, self.limits).await;
        if let Some(log) = log {
            report.prelink = log.take();
            if show {
                super::show("prelink", &report.prelink);
            }
        }
        let image = image?;
        println!(
            "image {}   shared bodies {}   prepared in {:?}",
            image.pid(),
            image.linked.len(),
            start.elapsed()
        );
        let mut failures = 0;
        for run in 1..=runs {
            let start = Instant::now();
            let mut tasks = JoinSet::new();
            for (index, (entry, arg)) in self.cases.iter().cloned().enumerate() {
                let image = Arc::clone(&image);
                tasks.spawn(async move {
                    let result = image.run(&entry, arg).await.map_err(|e| format!("{e:#}"));
                    (
                        index,
                        Case {
                            entry,
                            input: arg,
                            result,
                        },
                    )
                });
            }
            let mut cases = Vec::with_capacity(self.cases.len());
            while let Some(item) = tasks.join_next().await {
                cases.push(item?);
            }
            let promotions = image.flush_promotions().await?;
            let elapsed = start.elapsed();
            if !self.no_promote {
                println!(
                    "image cumulative   faults {}   promoted {}   parent link time {} µs",
                    promotions.faults,
                    promotions.linked.len(),
                    promotions.elapsed_ns / 1000
                );
            }
            cases.sort_unstable_by_key(|(index, _)| *index);
            let cases: Vec<_> = cases.into_iter().map(|(_, case)| case).collect();
            for case in &cases {
                let Case {
                    entry,
                    input,
                    result,
                } = case;
                match result {
                    Ok(r) => {
                        println!(
                            "{entry}({input}) = {}   private {:?}",
                            r.value, r.materialized
                        );
                        if show {
                            eprintln!(
                                "test {entry}({input})   queue {} µs   elapsed {} µs",
                                r.queue_ns / 1000,
                                r.elapsed_ns / 1000
                            );
                        }
                    }
                    Err(e) => {
                        failures += 1;
                        eprintln!("{entry}({input}) failed: {e}");
                    }
                }
            }
            println!(
                "run {run}   {} tests   {jobs} slots   {elapsed:?}",
                cases.len()
            );
            if let Some(t) = log {
                let events: Vec<Timing> = t.take();
                if show {
                    let (parent, guest): (Vec<_>, Vec<_>) = events
                        .iter()
                        .cloned()
                        .partition(|e| e.origin == jitter::Origin::Promotion);
                    super::show(&format!("run {run}"), &guest);
                    super::show(&format!("run {run} promotions"), &parent);
                }
                if report.save {
                    report.runs.push(super::Run {
                        run,
                        events,
                        cases,
                        promotions: (!self.no_promote).then_some(promotions),
                    });
                }
            }
        }
        ensure!(failures == 0, "{failures} failed tests");
        Ok(())
    }
}

pub fn parse_case(s: &str) -> Result<(String, u64)> {
    let (name, arg) = s.split_once('=').context("expected NAME=U64")?;
    Ok((name.into(), arg.parse()?))
}

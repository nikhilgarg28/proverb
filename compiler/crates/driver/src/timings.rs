use serde_json::{Value, json};
use std::time::Instant;

/// Linux sessions share CLOCK_MONOTONIC with the benchmark client. Do
/// not use wall-clock timestamps to stitch together separate processes.
pub fn monotonic_ns() -> Option<u64> {
    #[cfg(target_os = "linux")]
    {
        use rustix::time::{ClockId, clock_gettime};
        let now = clock_gettime(ClockId::Monotonic);
        Some(now.tv_sec as u64 * 1_000_000_000 + now.tv_nsec as u64)
    }
    #[cfg(not(target_os = "linux"))]
    None
}

pub struct Timings {
    started: Instant,
    pub wall: Option<Vec<(&'static str, u64)>>,
    pub stages: Vec<Value>,
}
impl Timings {
    pub fn new() -> Self {
        Self {
            started: Instant::now(),
            wall: None,
            stages: vec![],
        }
    }
    /// Cumulative offsets on the session coordinator clock. Unlike stage
    /// timers and worker totals these boundaries partition wall time.
    pub fn mark(&mut self, phase: &'static str) {
        if let Some(wall) = &mut self.wall {
            wall.push((phase, self.started.elapsed().as_nanos() as u64));
        }
    }
    /// Use the coordinator clock for both lanes. Keep the worker's full
    /// interval for attribution, but charge only its exposed tail to wall time.
    pub fn sibling(&self) -> Self {
        Self {
            started: self.started,
            wall: self.wall.as_ref().map(|_| Vec::new()),
            stages: vec![],
        }
    }

    pub fn join_sibling(&mut self, worker: Self) {
        if let (Some(wall), Some(events)) = (&mut self.wall, worker.wall) {
            let checked = wall.last().unwrap().1;
            let mut marks = events.into_iter();
            let (_, start) = marks.next().unwrap();
            let mut end = start;
            for (phase, at) in marks {
                end = at;
                wall.push((phase, at.max(checked)));
            }
            self.stages.push(json!({
                "stage":"sibling-load", "ms":0.0, "start_ns":start,
                "end_ns":end, "overlap_ns":end.min(checked).saturating_sub(start),
            }));
        }
        self.stages.extend(worker.stages);
    }

    pub fn measure<T>(&mut self, stage: &str, f: impl FnOnce() -> T) -> T {
        let started = Instant::now();
        let value = f();
        self.add(stage, started.elapsed().as_secs_f64() * 1000.0);
        value
    }
    pub fn add(&mut self, stage: &str, ms: f64) {
        self.stages.push(json!({"stage":stage, "ms":ms}));
    }
    pub fn work(&mut self, stage: &str, ms: f64) {
        self.stages
            .push(json!({"stage":stage, "ms":0.0, "work_ms":ms}));
    }
    pub fn proof_plans(&mut self, search: &proverb_elab::from_typed::ProofSearch) {
        let (hits, misses) = search.take_counts();
        if hits + misses > 0 {
            self.reuse("linear-plan", hits, misses);
        }
    }

    pub fn reuse(&mut self, stage: &str, reused: usize, recomputed: usize) {
        self.stages
            .push(json!({"stage":stage, "ms":0.0, "reused":reused, "recomputed":recomputed}));
    }
    pub fn report(
        &self,
        options: &crate::build_options::Options,
        success: bool,
        artifact: Option<&std::path::Path>,
    ) -> Value {
        json!({"schema":1, "success":success, "command":format!("{:?}",options.mode).to_lowercase(),
            "backend":options.backend.name(),"profile":options.profile(),"emit":(options.mode != crate::build_options::Mode::Check).then(||options.emit.name()),"threads":options.threads,
            "host":format!("{}-{}",std::env::consts::ARCH,std::env::consts::OS), "compiler":env!("CARGO_PKG_VERSION"),
            "artifact":artifact.map(|p|p.display().to_string()),"total_ms":self.started.elapsed().as_secs_f64()*1000.0,
            "stages":self.stages})
    }
    pub fn print(report: &Value) {
        eprintln!(
            "compiler timings ({} / {}):",
            report["backend"].as_str().unwrap(),
            report["profile"].as_str().unwrap()
        );
        for stage in report["stages"].as_array().unwrap() {
            let name = stage["stage"].as_str().unwrap();
            if let Some(reused) = stage["reused"].as_u64() {
                eprintln!(
                    "  {name:<26} {reused} reused, {} recomputed",
                    stage["recomputed"]
                );
            } else if let Some(resolved) = stage["resolved"].as_u64() {
                eprintln!(
                    "  {name:<26} {resolved} of {} resolved, {} bytes packed, {} bytes decoded, {} of {} plain initializers ready, {} of {} tables ready, {} function relocations",
                    stage["eligible"],
                    stage["packed_bytes"],
                    stage["decoded_bytes"],
                    stage["plain_ready"],
                    stage["plain_selected"],
                    stage["tables_ready"],
                    stage["tables_selected"],
                    stage["function_relocations"]
                );
            } else if let (Some(decoded), Some(rows)) =
                (stage["decoded"].as_u64(), stage["rows"].as_u64())
            {
                eprintln!("  {name:<26} {decoded} of {rows} mapped rows decoded");
            } else if let Some(work) = stage["work_ms"].as_f64() {
                eprintln!("  {name:<26} {work:>10.3} ms worker time");
            } else {
                eprintln!("  {name:<26} {:>10.3} ms", stage["ms"].as_f64().unwrap());
            }
        }
        eprintln!(
            "  {:<26} {:>10.3} ms",
            "total",
            report["total_ms"].as_f64().unwrap()
        );
    }
}

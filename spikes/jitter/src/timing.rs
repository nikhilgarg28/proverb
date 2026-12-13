//! Opt-in timings. Each request has its own clock, including coalesced waiters.
use crate::{Function, Priority};
use serde::{Deserialize, Serialize};
use std::{
    sync::{Arc, Mutex},
    time::{Duration, Instant},
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Origin {
    /// The application reached a cold ORC call stub.
    Lazy,
    /// A body linked in a shared image before any tests start.
    Prelink,
    /// A successful child fault led to linking in the parent.
    Promotion,
    /// An explicit object request without linking.
    Demand,
    Prefetch,
}
impl From<Priority> for Origin {
    fn from(priority: Priority) -> Self {
        match priority {
            Priority::Demand => Self::Demand,
            Priority::Prefetch => Self::Prefetch,
        }
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Source {
    Native,
    Erased,
    Compiler,
    Joined,
}

#[derive(Debug, Default, Clone, Serialize, Deserialize)]
pub struct Stages {
    /// Time from request until the shard takes the message.
    pub queue_ns: u64,
    pub native_lookup_ns: u64,
    pub ir_lookup_ns: u64,
    pub compiler_ns: u64,
    pub codegen_queue_ns: u64,
    pub codegen_ns: u64,
    pub cache_write_ns: u64,
    /// Only populated for a follower awaiting an existing job.
    pub shared_wait_ns: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Timing {
    pub function: String,
    pub origin: Origin,
    pub source: Option<Source>,
    /// Time to successful object delivery, including queueing and handoff.
    pub object_ns: Option<u64>,
    /// From receipt of an object through the ORC Ready notification.
    pub orc_ns: Option<u64>,
    /// Request to completion, or time to failure for a failed request.
    pub total_ns: u64,
    pub stages: Stages,
    pub error: Option<String>,
}

/// Give each execution its own log or share one across a group. Drain regularly.
#[derive(Debug, Default, Clone)]
pub struct Timings(Arc<Mutex<Vec<Timing>>>);
impl Timings {
    pub(crate) fn append(&self, rows: &[Timing]) {
        self.0
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .extend_from_slice(rows);
    }
    pub fn take(&self) -> Vec<Timing> {
        std::mem::take(&mut *self.0.lock().unwrap_or_else(|e| e.into_inner()))
    }
    pub(crate) fn start(&self, f: &Function, origin: Origin) -> Arc<Probe> {
        let start = Instant::now();
        let row = Timing {
            function: f.name().into(),
            origin,
            source: None,
            object_ns: None,
            orc_ns: None,
            total_ns: 0,
            stages: Stages::default(),
            error: None,
        };
        Arc::new(Probe {
            start,
            row: Mutex::new(row),
            log: self.clone(),
        })
    }
}
pub(crate) struct Probe {
    start: Instant,
    row: Mutex<Timing>,
    log: Timings,
}
pub(crate) type Trace = Option<Arc<Probe>>;
fn ns(d: Duration) -> u64 {
    d.as_nanos().min(u64::MAX as u128) as u64
}

impl Probe {
    fn update(&self, f: impl FnOnce(&mut Timing)) {
        f(&mut self.row.lock().unwrap_or_else(|e| e.into_inner()));
    }
    pub(crate) fn import(&self, host: Timing) {
        self.update(|row| {
            row.stages = host.stages;
            row.source = host.source;
        });
    }
    pub(crate) fn dequeue(&self) {
        let elapsed = ns(self.start.elapsed());
        self.update(|row| row.stages.queue_ns = elapsed);
    }
    pub(crate) fn source(&self, value: Source) {
        self.update(|r| r.source = Some(value));
    }
    pub(crate) fn object(&self) {
        let elapsed = ns(self.start.elapsed());
        self.update(|row| {
            row.object_ns = Some(elapsed);
            if row.source == Some(Source::Joined) && row.stages.shared_wait_ns == 0 {
                row.stages.shared_wait_ns = elapsed.saturating_sub(row.stages.queue_ns);
            }
        });
    }
    pub(crate) fn finish(&self, error: Option<String>) {
        let elapsed = ns(self.start.elapsed());
        let mut row = self.row.lock().unwrap_or_else(|e| e.into_inner()).clone();
        row.total_ns = elapsed;
        if row.origin == Origin::Lazy {
            row.orc_ns = row.object_ns.map(|n| elapsed.saturating_sub(n));
        }
        if row.source == Some(Source::Joined) && row.object_ns.is_none() {
            row.stages.shared_wait_ns = elapsed.saturating_sub(row.stages.queue_ns);
        }
        row.error = error;
        self.log
            .0
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .push(row);
    }
}

/// A guard also accounts for errors, early returns and timed-out futures.
pub(crate) struct Stage {
    started: Option<Instant>,
    probe: Trace,
    field: fn(&mut Stages) -> &mut u64,
}
impl Stage {
    pub fn start(probe: &Trace, field: fn(&mut Stages) -> &mut u64) -> Self {
        Self {
            started: probe.as_ref().map(|_| Instant::now()),
            probe: probe.clone(),
            field,
        }
    }
}
impl Drop for Stage {
    fn drop(&mut self) {
        if let (Some(start), Some(probe)) = (self.started, &self.probe) {
            let elapsed = ns(start.elapsed());
            probe.update(|row| *(self.field)(&mut row.stages) += elapsed);
        }
    }
}

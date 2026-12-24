//! Repeated test requests with fixed compiler options. Each request still
//! goes through normal package resolution, diagnostics and launch checks.
use super::{HarnessOptions, Options, Timings};
use crate::exit::ExitCode;
use crate::pipeline;
use crate::session::Session;
use std::io::{self, Write};

pub(super) fn serve(
    options: &Options,
    flags: &HarnessOptions,
    main_ns: Option<u64>,
    live: &mut Session,
) -> ExitCode {
    let session_ns = crate::timings::monotonic_ns();
    let startup = std::time::Instant::now();
    let intervals = std::sync::Mutex::new(Vec::new());
    let record =
        |name: &'static str, start: std::time::Instant, end: std::time::Instant, bytes: usize| {
            intervals.lock().unwrap().push((
                name,
                start.duration_since(startup).as_nanos() as u64,
                end.duration_since(startup).as_nanos() as u64,
                bytes,
            ));
        };
    let trace = &proverb_sysroot::Startup::new(options.timings.then_some(&record));
    if let Err(err) = live.begin(options.target, trace) {
        pipeline::render_failure(&err, options);
        return ExitCode::FAILURE;
    }
    let library = live.library(options.target);
    let startup = startup.elapsed();
    let mut intervals = intervals.into_inner().unwrap();
    let mut last = ExitCode::SUCCESS;
    for (i, line) in io::stdin().lines().enumerate() {
        let request_ns = if i == 0 && options.timings {
            crate::timings::monotonic_ns()
        } else {
            None
        };
        let mut timings = Timings::new();
        if options.timings {
            timings.wall = Some(Vec::new());
            if i == 0 {
                // Before the first request, outside the coordinator clock.
                intervals.sort_unstable_by_key(|v| v.1);
                timings.stages.push(serde_json::json!({"stage":"session-startup","ms":startup.as_secs_f64()*1000.,
                   "main_ns":main_ns,"session_ns":session_ns,"request_ns":request_ns,
                   "intervals": intervals.iter().map(|&(name,start,end,bytes)|serde_json::json!({"name":name,"start_ns":start,"end_ns":end,"input_bytes":bytes})).collect::<Vec<_>>() }));
            }
        }
        match line.as_deref() {
            Ok("run") => {}
            Ok(line) => {
                let edit = line
                    .strip_prefix("run ")
                    .and_then(|json| serde_json::from_str::<pipeline::SourceEdit>(json).ok());
                if edit
                    .filter(|edit| edit.base == i)
                    .and_then(|edit| live.modules.replace(edit))
                    .is_none()
                {
                    eprintln!(
                        "error: send `run` or replace a UTF-8 byte range of a module from revision {i}"
                    );
                    return ExitCode::from(2);
                }
            }
            Err(e) => {
                eprintln!("error: cannot read the next test request: {e}");
                return ExitCode::FAILURE;
            }
        }
        #[cfg(feature = "jitter")]
        if i == 0 && flags.jitter {
            // Only the blank process may start before acceptance. Failure
            // to speculate leaves the normal launch path available.
            timings.measure("jitter-prestart", || {
                let _ = live.jitter.factory.prestart();
            });
        }
        #[cfg(feature = "kv")]
        // An explicit base snapshot usually needs most of the shards.
        // Keep ordinary filesystem discovery and live edits lazy.
        let recovery = if i == 0 && live.modules.pinned() {
            crate::kv::prepare()
        } else {
            None
        };
        timings.mark("request");
        let result = super::run(options, flags, &mut timings, Some(live));
        #[cfg(feature = "kv")]
        if let Some(finish) = recovery {
            timings.measure("cache-join", finish);
        }
        if options.timings {
            if options.standard.is_none() {
                if i == 0 {
                    let prefix = proverb_sysroot::prefix(options.target);
                    let (rows, copied) = prefix
                        .resolved
                        .resolved()
                        .world
                        .files
                        .iter()
                        .map(|f| f.parsed.tree.image_work())
                        .fold((0, 0), |(a, b), (n, m)| (a + n, b + m));
                    timings.stages.push(
                        serde_json::json!({"stage":"library-syntax","rows":rows,"decoded":copied}),
                    );
                    let (rows, decoded) = prefix.types.function_image_work();
                    timings.stages.push(serde_json::json!({"stage":"library-typed-functions","rows":rows,"decoded":decoded}));
                    let (rows, decoded) = prefix.resolved.use_image_work();
                    timings.stages.push(
                        serde_json::json!({"stage":"library-uses","rows":rows,"decoded":decoded}),
                    );
                }
                let (rows, decoded) = proverb_core::chapter13::prelude().definitions.image_work();
                timings.stages.push(
                    serde_json::json!({"stage":"library-prelude","rows":rows,"decoded":decoded}),
                );
            }
            let (rows, decoded) = library.program.definitions.image_work();
            timings.stages.push(
                serde_json::json!({"stage":"library-definitions","rows":rows,"decoded":decoded}),
            );
            let (rows, eager, decoded) = library.program.fns.image_work();
            timings.stages.push(serde_json::json!({"stage":"library-signatures","rows":rows,"decoded":decoded,"eager":eager}));
            let (rows, decoded) = library.program.bodies.image_work();
            timings
                .stages
                .push(serde_json::json!({"stage":"library-bodies","rows":rows,"decoded":decoded,"eager":library.program.bodies.len()-rows}));
            let (rows, decoded) = library.env.image_work();
            timings.stages.push(
                serde_json::json!({"stage":"library-elaboration","rows":rows,"decoded":decoded}),
            );
        }
        timings.mark("cleanup");
        let snapshot = live.modules.snapshot().filter(|_| result.is_ok());
        live.modules.measure(&mut timings);
        live.end(crate::session::suspect(&result));
        let success = matches!(result, Ok(true));
        last = super::finish(options, &timings, result);
        let mut event = serde_json::json!({
            "event": "revision-complete", "revision": i + 1, "success": success,
        });
        if let Some(snapshot) = snapshot {
            event["snapshot"] = snapshot.into();
        }
        if options.timings {
            #[cfg(feature = "kv")]
            {
                event["cache"] = crate::kv::stats();
            }
            event["stages"] = std::mem::take(&mut timings.stages).into();
            timings.mark("summary");
            event["wall_ns"] = serde_json::json!(timings.wall);
        }
        println!("{event}");
        if io::stdout().flush().is_err() {
            return ExitCode::FAILURE;
        }
    }
    last
}

#[cfg(test)]
mod tests;
#[cfg(not(all(target_arch = "x86_64", target_os = "linux")))]
compile_error!("This experiment uses Proverb’s Linux x86-64 ABI");
#[allow(dead_code)]
#[path = "../../proverb/compiler/crates/backend_cranelift/src/abi.rs"]
mod abi;
mod bench;
mod check;
#[path = "../../proverb/compiler/crates/backend_cranelift/src/layout.rs"]
mod layout;
mod native;
use check::{Snapshot, check_text};
use native::{Engine, Stats};
use std::{
    collections::HashMap,
    rc::Rc,
    time::{Duration, Instant},
};
#[derive(Default)]
struct Session {
    images: HashMap<String, Rc<Snapshot>>,
    engine: Option<Box<Engine>>,
    prior: check::Receipts,
}
struct Report {
    value: u32,
    proof_counts: Option<(usize, usize)>,
    stats: Stats,
    hit: bool,
    new_engine: bool,
    frontend: Duration,
    setup: Duration,
    execution: Duration,
}
impl Session {
    fn run(&mut self, text: &str, priority: &[String]) -> Result<Report, String> {
        let start = Instant::now();
        let (image, hit) = if let Some(snapshot) = self.images.get(text) {
            (snapshot.clone(), true)
        } else {
            let snapshot = Rc::new(check_text(text, &mut self.prior)?);
            self.images.insert(text.to_string(), snapshot.clone());
            (snapshot, false)
        };
        let proof_counts = (!hit).then_some(image.proof_counts);
        let frontend = start.elapsed();
        let start = Instant::now();
        let ids = priority
            .iter()
            .map(|name| {
                image
                    .program()
                    .functions
                    .iter()
                    .position(|f| &f.name == name)
                    .ok_or_else(|| format!("unknown priority function {name}"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let new_engine = self
            .engine
            .as_ref()
            .is_none_or(|e| !e.current(&image) && !e.compatible(&image));
        if new_engine {
            self.engine = Some(Engine::new(image.clone())?);
        }
        let setup = start.elapsed();
        let start = Instant::now();
        let (value, stats) = self.engine.as_ref().unwrap().run(image, &ids)?;
        Ok(Report {
            value,
            proof_counts,
            stats,
            hit,
            new_engine,
            frontend,
            setup,
            execution: start.elapsed(),
        })
    }
}
fn display(name: &str, r: &Report) {
    println!(
        "{name} -> {} | IR {} {:?}, JIT {} {:?}, run incl. lazy compile {:?}",
        r.value,
        if r.hit { "hit" } else { "miss" },
        r.frontend,
        if r.new_engine { "new" } else { "reuse" },
        r.setup,
        r.execution
    );
    if let Some((reused, checked)) = r.proof_counts {
        println!("  runtime core bodies reused={reused} checked={checked}");
    }
    let s = &r.stats;
    println!(
        "  ready={} lazy misses={} compiled={:?} | {} new stubs {:?}, lowering {:?}, native+finalize {:?}",
        s.ready, s.misses, s.compiled, s.stubs, s.stub_time, s.lowering, s.codegen
    );
}
fn main() -> Result<(), String> {
    let mut session = Session::default();
    let mut priority = vec![];
    let mut args = std::env::args().skip(1).peekable();
    if args.peek().is_some_and(|a| a == "--bench") {
        return bench::run();
    }
    if args.peek().is_none() {
        let v1 = include_str!("../samples/v1.prvb");
        let v2 = include_str!("../samples/v2.prvb");
        for (label, text) in [("cold", v1), ("repeat", v1), ("edit", v2), ("revert", v1)] {
            display(label, &session.run(text, &[])?);
        }
    }
    for file in args {
        if let Some(name) = file.strip_prefix("--prioritize=") {
            priority.push(name.to_string());
            continue;
        }
        if file == "--stdin" {
            for line in std::io::stdin().lines() {
                let path = line.map_err(|e| e.to_string())?;
                match std::fs::read_to_string(&path)
                    .map_err(|e| e.to_string())
                    .and_then(|text| session.run(&text, &priority))
                {
                    Ok(r) => display(&path, &r),
                    Err(e) => eprintln!("{e}"),
                }
            }
            continue;
        }
        let text = std::fs::read_to_string(&file).map_err(|e| e.to_string())?;
        display(&file, &session.run(&text, &priority)?);
    }
    Ok(())
}

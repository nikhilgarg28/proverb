use std::fs;
use std::path::Path;
use std::process::Command;

pub fn compare(root: &Path, count: usize, backend: &str) -> bool {
    if !matches!(backend, "all" | "c" | "cranelift" | "llvm") {
        eprintln!("error: --backend must be all, c, cranelift, or llvm");
        return false;
    }
    let exporter = root.join("lean/.lake/build/bin/export");
    let path = root.join("compiler/target/fuzz-runtime.jsonl");
    if !exporter.is_file() {
        eprintln!("error: runtime comparison requires `cd lean && lake build export`");
        return false;
    }
    if !Command::new(exporter)
        .current_dir(root.join("lean"))
        .args(["fuzz", &count.to_string()])
        .arg(&path)
        .status()
        .is_ok_and(|s| s.success())
    {
        return false;
    }
    let text = match fs::read_to_string(&path) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("error: {e}");
            return false;
        }
    };
    let mut n = 0;
    let mut accepted = 0;
    let mut bad = 0;
    for line in text.lines() {
        let case = match proverb_core::FuzzCase::from_json(line) {
            Ok(v) => v,
            Err(e) => {
                eprintln!("error: {e}");
                return false;
            }
        };
        n += 1;
        let ours = proverb_core::check_program(&case.program).is_ok();
        if ours != (case.verdict == "accept") {
            eprintln!("seed {}: checker disagreement", case.seed);
            bad += 1;
            continue;
        }
        if !ours {
            continue;
        }
        accepted += 1;
        let Some(want) = case.outcome.as_deref() else {
            eprintln!("error: exporter has no runtime outcomes; rebuild it");
            return false;
        };
        let mut results = Vec::new();
        if matches!(backend, "all" | "c") {
            results.push((
                "C (sanitized, optimized)",
                proverb_testkit::run_program(&case.program, true, true),
            ));
        }
        if matches!(backend, "all" | "cranelift") {
            results.push((
                "Cranelift dev",
                proverb_testkit::run_cranelift(&case.program, false),
            ));
            results.push((
                "Cranelift optimized",
                proverb_testkit::run_cranelift(&case.program, true),
            ));
        }
        if matches!(backend, "all" | "llvm") {
            results.push(("LLVM O0", proverb_testkit::run_llvm(&case.program, false)));
            results.push(("LLVM O3", proverb_testkit::run_llvm(&case.program, true)));
        }
        for (name, got) in results {
            if got.as_deref() != Ok(want) {
                let saved = root.join(format!("compiler/target/runtime-seed-{}.json", case.seed));
                let _ = fs::write(&saved, line);
                eprintln!(
                    "seed {}: Lean {want}, {name} {got:?}; input: {}",
                    case.seed,
                    saved.display()
                );
                bad += 1;
            }
        }
        if bad >= 5 {
            break;
        }
    }
    println!(
        "runtime: {n} random programs checked, {accepted} executed (backend={backend}; C uses sanitizers, native backends do not), {bad} disagreements"
    );
    bad == 0 && n == count
}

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

/// `diff-run --core`: every accepted program of `litmus-chapter13/` with a
/// `main`, run by the Lean model of chapter 13's run-time semantics
/// (`core-run`) and compiled through chapter 13 erasure and the C backend
/// (sanitized, optimized and not). The outcomes must agree. A program the
/// model cannot run (it reaches a declaration with no body) is reported and
/// skipped.
/// `corpus`: a chapter 13 corpus directory, `litmus-chapter13/` by default.
/// `evaluator_only` leaves the compiled programs out: the Lean runs and the
/// compiler's evaluator are compared, which takes seconds.
pub fn compare_core(root: &Path, corpus: Option<&Path>, evaluator_only: bool) -> bool {
    use proverb_core::chapter13::{Fixture, Program};
    let runner = root.join("lean/.lake/build/bin/core-run");
    if !runner.is_file() {
        eprintln!("error: this comparison requires `cd lean && lake build core-run`");
        return false;
    }
    let corpus = corpus.map_or_else(|| root.join("litmus-chapter13"), Path::to_path_buf);
    let output = match Command::new(&runner)
        .arg(&corpus)
        .arg(crate::lean_erase::COMPARE_THRESHOLD.to_string())
        .output()
    {
        Ok(o) if o.status.success() => o,
        Ok(o) => {
            eprintln!(
                "error: core-run failed: {}",
                String::from_utf8_lossy(&o.stderr)
            );
            return false;
        }
        Err(e) => {
            eprintln!("error: {e}");
            return false;
        }
    };
    let read = |path: &Path| -> Result<serde_json::Value, String> {
        let text = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        serde_json::from_str(&text).map_err(|e| format!("{}: {e}", path.display()))
    };
    let mut st = proverb_core::chapter13::new_store();
    let prelude: Program = match read(&corpus.join("prelude.json")).and_then(|v| {
        proverb_core::chapter13::terms::with_store(&mut st, || serde_json::from_value(v))
            .map_err(|e| e.to_string())
    }) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("error: {e}");
            return false;
        }
    };
    let mut programs = std::collections::BTreeMap::new();
    let mut expected = std::collections::BTreeMap::new();
    for entry in fs::read_dir(&corpus).into_iter().flatten().flatten() {
        let path = entry.path();
        if !path.to_string_lossy().ends_with(".accept.json") {
            continue;
        }
        match read(&path).and_then(|v| {
            proverb_core::chapter13::terms::with_store(&mut st, || {
                serde_json::from_value::<Fixture>(v)
            })
            .map_err(|e| e.to_string())
        }) {
            Ok(f) => {
                // The outcome a program must have, beside it, if any
                // (`cargo xtask pipeline` writes one for each `run` line).
                if let Ok(want) = fs::read_to_string(path.with_extension("expect")) {
                    expected.insert(f.name.clone(), want.trim().to_string());
                }
                programs.insert(f.name.clone(), f.whole(&mut st, &prelude));
            }
            Err(e) => {
                eprintln!("error: {e}");
                return false;
            }
        }
    }
    let (mut ran, mut skipped, mut bad, mut through_shared, mut evaluated, mut bounded) =
        (0, 0, 0, 0, 0, 0);
    for line in String::from_utf8_lossy(&output.stdout).lines() {
        let v: serde_json::Value = match serde_json::from_str(line) {
            Ok(v) => v,
            Err(e) => {
                eprintln!("error: core-run printed {line:?}: {e}");
                return false;
            }
        };
        let (Some(name), Some(want)) = (v["name"].as_str(), v["outcome"].as_str()) else {
            eprintln!("error: core-run printed {line:?}");
            return false;
        };
        if want.starts_with("stuck") || want == "out of fuel" {
            println!("skipped {name}: the model {want}");
            skipped += 1;
            continue;
        }
        if let Some(must) = expected.get(name)
            && must != want
        {
            eprintln!("{name}: Lean {want}, but its run line wants {must}");
            bad += 1;
        }
        // The Lean model's own erasure, run by the Lean IR interpreter.
        for (key, what) in [
            ("erased", ""),
            ("erasedShared", " through shared bodies"),
            ("erasedThreshold", " under the size threshold"),
            // The same IR run on values that are trees: the reference of
            // the compiler's own evaluator (`proverb-eval`).
            ("tree", " on values that are trees"),
        ] {
            let erased = v[key].as_str().unwrap_or("missing");
            if erased != want {
                eprintln!("{name}: Lean {want}, Lean's erased IR{what} {erased}");
                bad += 1;
            }
        }
        let Some(program) = programs.get(name) else {
            eprintln!("error: core-run ran {name}, which the corpus does not hold");
            return false;
        };
        use proverb_erase::chapter13 as ch13;
        let mut erase = |policy| {
            ch13::Checked13::new(&mut st, program)
                .and_then(|c| ch13::erase_with(&c, proverb_target::Target::LITTLE_64, policy, 1))
                .map_err(|e| e.to_string())
        };
        // Each policy whose program differs from those before it.
        let mut policies: Vec<(&str, Result<proverb_erase::Program, String>)> = vec![];
        for (policy, _, _, what) in crate::lean_erase::compared_policies() {
            let ir = erase(policy);
            let text = |r: &Result<proverb_erase::Program, String>| {
                r.as_ref().ok().and_then(|p| serde_json::to_string(p).ok())
            };
            if policies
                .iter()
                .any(|(_, p)| text(p).is_some() && text(p) == text(&ir))
            {
                continue;
            }
            if policy == ch13::Specialization::AlwaysShare {
                through_shared += 1;
            }
            policies.push((what, ir));
        }
        ran += 1;
        type Run = fn(&proverb_erase::Program) -> Result<String, String>;
        let backends: [(&str, Run); 6] = [
            ("C (sanitized)", |ir| {
                proverb_testkit::run_ir_c(ir, false, true)
            }),
            ("C (sanitized, optimized)", |ir| {
                proverb_testkit::run_ir_c(ir, true, true)
            }),
            ("Cranelift", |ir| {
                proverb_testkit::run_ir_native(ir, false, false)
            }),
            ("Cranelift (optimized)", |ir| {
                proverb_testkit::run_ir_native(ir, true, false)
            }),
            ("LLVM O0", |ir| {
                proverb_testkit::run_ir_native(ir, false, true)
            }),
            ("LLVM O3", |ir| {
                proverb_testkit::run_ir_native(ir, true, true)
            }),
        ];
        // The compiler's own evaluator runs only code erased for its exact
        // types: the first policy.
        if let Some((_, Ok(ir))) = policies.first() {
            let (got, used) = proverb_eval::run_main_counted(ir, proverb_eval::Budget::default());
            let used = serde_json::json!([used.steps, used.bytes, used.depth]);
            if got != want {
                eprintln!("{name}: Lean {want}, the compiler's evaluator {got}");
                bad += 1;
            }
            // What a run counts against its bounds is part of the language
            // (`macro.fn.code`): the evaluator and its reference agree on
            // it, and on which bound a run meets first. The reference keeps
            // the counts only of a run that returns.
            if got.starts_with("returns") && v["treeUsed"] != used {
                eprintln!(
                    "{name}: Lean's run on trees uses {} (steps, bytes, nested calls), the compiler's evaluator {used}",
                    v["treeUsed"]
                );
                bad += 1;
            }
            for (i, budget) in proverb_eval::tight().into_iter().enumerate() {
                let got = proverb_eval::run_main(ir, budget);
                let lean = v["treeTight"][i].as_str().unwrap_or("missing");
                if got != lean {
                    eprintln!(
                        "{name}: under {budget:?} Lean's run on trees {lean}, the compiler's evaluator {got}"
                    );
                    bad += 1;
                }
                if lean.starts_with("over") {
                    bounded += 1;
                }
            }
            evaluated += 1;
        }
        for (policy, got) in &policies {
            if evaluator_only {
                break;
            }
            for (label, run) in backends {
                let got = got.as_ref().map_err(Clone::clone).and_then(run);
                if got.as_deref() != Ok(want) {
                    eprintln!("{name}: Lean {want}, {label}{policy} {got:?}");
                    bad += 1;
                }
            }
        }
    }
    println!(
        "chapter 13 runtime: {ran} programs compared with the Lean run ({through_shared} also through shared generic bodies, {evaluated} also by the compiler's evaluator, where {bounded} runs under tight bounds met a bound), {skipped} skipped, {bad} disagreements"
    );
    bad == 0 && ran > 0
}

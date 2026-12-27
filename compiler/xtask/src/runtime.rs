use std::fs;
use std::path::Path;

/// Compare the Lean run with three erased interpreters and each distinct
/// policy output on all six backend/profile combinations.
pub fn compare_core(root: &Path, corpus: Option<&Path>) -> bool {
    use crate::chapter13_corpus::Model;
    let corpus = corpus.map_or_else(|| root.join("litmus-chapter13"), Path::to_path_buf);
    match Model::Run
        .output(root, &corpus)
        .and_then(|bytes| compare_runs(&corpus, &bytes))
    {
        Ok(ok) => ok,
        Err(e) => {
            eprintln!("error: {e}");
            false
        }
    }
}

/// Compare, as `compare_core` does, `count` random programs from seeds
/// `seed..seed + count`, written by the Lean generator
/// (`CoreSpec.Kernel.Fuzz`), and checks their mutants: the model's checker
/// must accept each program and reject each mutant under the rule its
/// planted mistake breaks, and the compiler's checker must give each mutant
/// the model's error.
pub fn fuzz(root: &Path, seed: u64, count: u64) -> bool {
    let binary = root.join("lean/.lake/build/bin/export");
    if !binary.is_file() {
        eprintln!("error: this comparison requires `cd lean && lake build export`");
        return false;
    }
    let dir = root.join("compiler/target/fuzz-chapter13");
    if let Err(e) = fs::remove_dir_all(&dir)
        && e.kind() != std::io::ErrorKind::NotFound
    {
        eprintln!("error: {}: {e}", dir.display());
        return false;
    }
    let status = std::process::Command::new(binary)
        // Run beside lean-toolchain so elan can resolve the pinned Lean without a default.
        .current_dir(root.join("lean"))
        .args(["fuzz", &seed.to_string(), &count.to_string()])
        .arg(&dir)
        .status();
    let verdicts = match status {
        Ok(s) => s.success(),
        Err(e) => {
            eprintln!("error: export: {e}");
            return false;
        }
    };
    if !verdicts {
        eprintln!(
            "error: the model's checker gave a generated program a verdict it was not meant to have"
        );
    }
    let rejects = match crate::chapter13_corpus::check_rejects(&dir) {
        Ok((count, disagreements)) => {
            for d in &disagreements {
                eprintln!("{d}");
            }
            println!(
                "planted mistakes: {count} programs checked by the compiler, {} disagreements with the model",
                disagreements.len()
            );
            disagreements.is_empty()
        }
        Err(e) => {
            eprintln!("error: {e}");
            false
        }
    };
    let runs = compare_core(root, Some(&dir));
    verdicts && rejects && runs
}

pub(crate) fn compare_runs(corpus: &Path, bytes: &[u8]) -> Result<bool, String> {
    use crate::chapter13_corpus::Model;
    use proverb_erase::chapter13 as ch13;
    let (mut ran, mut skipped, mut bad, mut through_shared) = (0, 0, 0, 0);
    let (mut blocked, mut refused, mut attempts, mut elsewhere) = (0, 0, 0, 0);
    Model::Run.visit(corpus, bytes, None, |path, name, v, checked| {
        let want = v["outcome"]
            .as_str()
            .ok_or_else(|| format!("core-run: missing outcome for {name}"))?;
        let expected = path.with_extension("expect");
        match fs::read_to_string(&expected) {
            Ok(must) if must.trim() != want => {
                eprintln!(
                    "{name}: Lean {want}, but its run line wants {}",
                    must.trim()
                );
                bad += 1;
            }
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
                return Err(format!("{}: {e}", expected.display()));
            }
            _ => {}
        }
        if want.starts_with("stuck: ") || want == "out of fuel" {
            println!("skipped {name}: the model {want}");
            skipped += 1;
            return Ok(());
        }
        // Compare each policy, even when the resulting programs agree.
        // A matching refusal still fails this runtime gate, unless a rule
        // says that the program is not built, but no backend was attempted.
        // Report the missing policy once at erasure.
        let mut policies: Vec<(&str, proverb_erase::Program)> = vec![];
        let keys = ["erased", "erasedShared", "erasedThreshold"];
        for ((policy, _, _, what), key) in
            crate::lean_erase::compared_policies().into_iter().zip(keys)
        {
            let erased = v[key]
                .as_str()
                .ok_or_else(|| format!("core-run: missing {key} outcome for {name}"))?;
            let result = ch13::erase_with(checked, checked.target(), policy, 1);
            let ir = match result {
                Ok(ir) => ir,
                Err(e) if e.refusal().is_some() && erased == format!("not erased: {e}") => {
                    refused += 1;
                    continue;
                }
                Err(e) => {
                    blocked += 1;
                    if erased == format!("not erased: {e}") {
                        eprintln!("{name}{what}: Lean {want}, both erasers refused: {e}");
                    } else {
                        bad += 1;
                        eprintln!(
                            "{name}{what}: Lean {want}, Lean IR {erased}, compiler erasure: {e}"
                        );
                    }
                    continue;
                }
            };
            if erased != want {
                eprintln!("{name}{what}: Lean {want}, Lean IR {erased}");
                bad += 1;
            }
            if policies.iter().any(|(_, p)| *p == ir) {
                continue;
            }
            if policy == ch13::Specialization::AlwaysShare {
                through_shared += 1;
            }
            policies.push((what, ir));
        }
        // The model runs any target's program, this machine only its own.
        if checked.target() != proverb_target::Target::LITTLE_64 {
            elsewhere += 1;
            return Ok(());
        }
        if !policies.is_empty() {
            ran += 1;
        }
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
        for (policy, ir) in &policies {
            for (label, run) in backends {
                attempts += 1;
                let got = run(ir);
                if got.as_deref() != Ok(want) {
                    eprintln!("{name}: Lean {want}, {label}{policy} {got:?}");
                    bad += 1;
                }
            }
        }
        Ok(())
    })?;
    println!(
        "chapter 13 runtime: {ran} programs compared with the Lean run ({through_shared} also through shared generic bodies), {attempts} backend runs, {elsewhere} for another target compared only with the model's erasure, {skipped} skipped, {refused} policies refused by a rule, {blocked} blocked at erasure, {bad} disagreements"
    );
    Ok(bad == 0 && blocked == 0 && ran > 0)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::chapter13_corpus::Model;
    use serde_json::json;

    #[test]
    fn account_for_every_runnable_main_even_when_the_model_is_stuck() {
        let corpus = crate::repo::root().join("litmus-chapter13");
        let dir = std::env::temp_dir().join(format!("runtime-rows-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        fs::copy(corpus.join("prelude.json"), dir.join("prelude.json")).unwrap();
        let file = "primitive-runs-a-complement-of-a-boolean.accept.json";
        fs::copy(corpus.join(file), dir.join(file)).unwrap();
        let library = dir.join("library.accept.json");
        let empty = proverb_core::chapter13::Program::default();
        fs::write(
            &library,
            json!({"name":"library","accept":true,"program":empty}).to_string(),
        )
        .unwrap();
        let name = "primitive runs, a complement of a boolean";
        let answer = json!({"name":name, "outcome":"out of fuel"}).to_string();
        let visit = |bytes| {
            Model::Run.visit(&dir, bytes, None, |_, n, _, _| {
                assert_eq!(n, name);
                Ok(())
            })
        };
        assert_eq!(visit(answer.as_bytes()), Ok(1));
        assert!(visit(b"").unwrap_err().contains(name));
        assert!(
            compare_runs(&dir, json!({"name":name}).to_string().as_bytes())
                .unwrap_err()
                .contains("outcome")
        );
        assert_eq!(compare_runs(&dir, answer.as_bytes()), Ok(false));
        fs::write(library.with_extension("expect"), "returns true").unwrap();
        assert!(
            visit(answer.as_bytes())
                .unwrap_err()
                .contains("runnable main")
        );
        fs::remove_dir_all(dir).unwrap();
    }
}

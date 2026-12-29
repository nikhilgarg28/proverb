//! Compare the same admitted Chapter 13 fixtures with the two Lean models.
//! The fixture directory determines coverage, including for skipped runs.
use proverb_erase::chapter13::Checked13;
use serde_json::Value as J;
use std::{collections::BTreeMap, fs, path::Path, process::Command};

/// Same entry rule as lean/CoreRunMain.lean.
fn runnable(p: &proverb_core::chapter13::Program) -> bool {
    p.fns.iter().any(|(name, sig)| {
        name == "main" && sig.params.is_empty() && sig.type_params.is_empty() && !sig.erased
    })
}

#[derive(Clone, Copy)]
pub enum Model {
    Erase,
    Run,
}

impl Model {
    fn name(self) -> &'static str {
        match self {
            Self::Erase => "core-erase",
            Self::Run => "core-run",
        }
    }

    pub fn output(self, root: &Path, corpus: &Path) -> Result<Vec<u8>, String> {
        let model = self.name();
        let binary = root.join("lean/.lake/build/bin").join(model);
        if !binary.is_file() {
            return Err(format!(
                "this comparison requires `cd lean && lake build {model}`"
            ));
        }
        // The model finds its Lean sysroot through `lean`, which elan
        // resolves by lean/lean-toolchain: run it from there.
        let output = Command::new(binary)
            .current_dir(root.join("lean"))
            .arg(corpus)
            .arg(crate::lean_erase::COMPARE_THRESHOLD.to_string())
            .output()
            .map_err(|e| format!("{model}: {e}"))?;
        if !output.status.success() {
            return Err(format!(
                "{model} failed: {}",
                String::from_utf8_lossy(&output.stderr)
            ));
        }
        Ok(output.stdout)
    }

    fn answers(self, bytes: &[u8], only: Option<&str>) -> Result<BTreeMap<String, J>, String> {
        let model = self.name();
        let mut rows = BTreeMap::new();
        for (i, line) in std::str::from_utf8(bytes)
            .map_err(|e| e.to_string())?
            .lines()
            .enumerate()
        {
            let row: J = from_json(line).map_err(|e| format!("{model} line {}: {e}", i + 1))?;
            let name = row["name"]
                .as_str()
                .ok_or_else(|| format!("{model} line {} has no program name", i + 1))?;
            if only.is_some_and(|o| !name.contains(o)) {
                continue;
            }
            if rows.contains_key(name) {
                return Err(format!("{model} returned {name} twice"));
            }
            rows.insert(name.to_owned(), row);
        }
        Ok(rows)
    }

    pub fn visit(
        self,
        corpus: &Path,
        bytes: &[u8],
        only: Option<&str>,
        mut visit: impl FnMut(&Path, &str, &J, &Checked13<'_>) -> Result<(), String>,
    ) -> Result<usize, String> {
        use proverb_core::chapter13::{Fixture, Program, terms};
        use proverb_store::terms::Store;
        use std::sync::Arc;

        let model = self.name();
        let mut rows = self.answers(bytes, only)?;
        let read =
            |path: &Path| fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()));
        let mut base = Store::new();
        let prelude = read(&corpus.join("prelude.json"))?;
        let mut prelude: Program = terms::with_store(&mut base, || from_json(&prelude))
            .map_err(|e| format!("prelude.json: {e}"))?;
        prelude.freeze();
        let base = Arc::new(base);
        // Drive coverage from the fixtures, never from the model's output.
        let mut paths = fs::read_dir(corpus)
            .and_then(|dir| {
                dir.map(|entry| entry.map(|e| e.path()))
                    .collect::<std::io::Result<Vec<_>>>()
            })
            .map_err(|e| format!("{}: {e}", corpus.display()))?;
        paths.sort();
        let mut n = 0;
        for path in paths {
            if !path.to_string_lossy().ends_with(".accept.json") {
                continue;
            }
            let mut st = Store::over_sealed(base.clone());
            let text = read(&path)?;
            let f: Fixture = terms::with_store(&mut st, || from_json(&text))
                .map_err(|e| format!("{}: {e}", path.display()))?;
            let name = f.name.clone();
            if only.is_some_and(|o| !name.contains(o)) {
                continue;
            }
            if !f.accept {
                return Err(format!("{}: expected an accepted fixture", path.display()));
            }
            let program = f.whole(&mut st, &prelude);
            if matches!(self, Self::Run) && !runnable(&program) {
                if path
                    .with_extension("expect")
                    .try_exists()
                    .map_err(|e| e.to_string())?
                {
                    return Err(format!("{name}: a run line needs a runnable main"));
                }
                continue;
            }
            let row = rows
                .remove(&name)
                .ok_or_else(|| format!("no unique {model} answer for {name}"))?;
            let checked = Checked13::new(&mut st, &program)
                .map_err(|e| format!("{name}: compiler rejected an accepted program: {e}"))?;
            visit(&path, &name, &row, &checked)?;
            n += 1;
        }
        if let Some((name, _)) = rows.first_key_value() {
            return Err(format!("unexpected {model} answer for {name}"));
        }
        if n == 0 {
            return Err("no matching accepted programs".into());
        }
        Ok(n)
    }
}

/// Check every rejected program of `corpus` with the compiler's checker,
/// which must reject it with the model's error. Returns how many were
/// checked, and a line for each disagreement.
pub fn check_rejects(corpus: &Path) -> Result<(usize, Vec<String>), String> {
    use proverb_core::chapter13::{Fixture, Program, check, terms};
    use proverb_core::generics::instances::{self, Rejected};
    use proverb_store::terms::Store;
    use std::sync::Arc;

    let read =
        |path: &Path| fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()));
    let mut base = Store::new();
    let prelude = read(&corpus.join("prelude.json"))?;
    let mut prelude: Program = terms::with_store(&mut base, || from_json(&prelude))
        .map_err(|e| format!("prelude.json: {e}"))?;
    prelude.freeze();
    let base = Arc::new(base);
    let mut paths = fs::read_dir(corpus)
        .and_then(|dir| {
            dir.map(|entry| entry.map(|e| e.path()))
                .collect::<std::io::Result<Vec<_>>>()
        })
        .map_err(|e| format!("{}: {e}", corpus.display()))?;
    paths.retain(|p| p.to_string_lossy().ends_with(".reject.json"));
    paths.sort();
    let mut disagreements = vec![];
    for path in &paths {
        let mut st = Store::over_sealed(base.clone());
        let text = read(path)?;
        let f: Fixture = terms::with_store(&mut st, || from_json(&text))
            .map_err(|e| format!("{}: {e}", path.display()))?;
        let name = f.name.clone();
        let want = f.error.clone();
        let program = f.whole(&mut st, &prelude);
        let got = check::check_program(&mut st, &program)
            .err()
            .or_else(|| instances::check(&program).map(Rejected::error));
        if want.is_none() || got != want {
            disagreements.push(format!("{name}: model {want:?}, compiler {got:?}"));
        }
    }
    Ok((paths.len(), disagreements))
}

/// Parse JSON with no nesting limit: a program's statements nest, one
/// inside the next, as deep as the program is long.
pub fn from_json<T: serde::de::DeserializeOwned>(text: &str) -> serde_json::Result<T> {
    let mut de = serde_json::Deserializer::from_str(text);
    de.disable_recursion_limit();
    let value = T::deserialize(&mut de)?;
    de.end()?;
    Ok(value)
}

//! Only the direct free functions of the experiment. Join a resolved callee
//! to the generated module's re-export. No inspection of shim Rust or C.
//! The real bridge would give us this relation and the conversion plan.
use crate::world::{Package, R};
use std::collections::BTreeMap;

#[derive(Default)]
pub struct Bridge(BTreeMap<String, String>);

impl Bridge {
    pub fn read(packages: &[Package]) -> R<Self> {
        let mut out = Self::default();
        for p in packages.iter().filter(|p| p.rust) {
            for name in ["helpers", "memchr"] {
                let file = p.folder.join(format!("src/{name}/mod.prvb"));
                if !file.is_file() {
                    continue;
                }
                for line in std::fs::read_to_string(file)
                    .map_err(|e| e.to_string())?
                    .lines()
                {
                    let Some(export) = line
                        .strip_prefix("pub use crate::")
                        .and_then(|s| s.strip_suffix(';'))
                    else {
                        continue;
                    };
                    let (internal, public) = export.split_once(" as ").unwrap_or((export, export));
                    if matches!((name, public), ("helpers", "answer") | ("memchr", "memchr")) {
                        let key = format!("rust::{internal}");
                        if out
                            .0
                            .insert(key.clone(), format!("{name}::{public}"))
                            .is_some()
                        {
                            return Err(format!("ambiguous re-export of {key}"));
                        }
                    }
                }
            }
        }
        Ok(out)
    }
    pub fn direct(&self, path: &str) -> Option<&str> {
        self.0.get(path).map(String::as_str)
    }
}

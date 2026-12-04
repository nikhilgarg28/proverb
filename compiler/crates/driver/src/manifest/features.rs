//! Declared feature groups and the additive requests of one build context.

use super::{append_words, bad, table};
use crate::pipeline::Result;
use proverb_syntax::configuration::{Atom, Configuration};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use toml::Table;

#[derive(Default)]
pub struct FeatureDemand {
    names: BTreeSet<String>,
    defaults: bool,
}

impl FeatureDemand {
    pub fn include(&mut self, names: &[String], defaults: bool) {
        self.names.extend(names.iter().cloned());
        self.defaults |= defaults;
    }
}

#[derive(Default)]
pub struct Features(BTreeMap<String, Vec<String>>);

impl Features {
    pub fn read(manifest: &Table, path: &Path) -> Result<Self> {
        let Some(table) = table(manifest, "features", path)? else {
            return Ok(Self::default());
        };
        let mut groups = BTreeMap::new();
        for (name, value) in table {
            if name.is_empty() || name.contains(|c: char| c.is_whitespace() || ",:/?".contains(c)) {
                return Err(bad(path, format!("invalid feature name `{name}`")));
            }
            groups.insert(name.clone(), append_words(value, name, path)?);
        }
        for (group, members) in &groups {
            for name in members {
                if name.contains([':', '/', '?']) {
                    return Err(bad(
                        path,
                        "dependency feature forwarding is not supported yet",
                    ));
                }
                if name == group {
                    return Err(bad(path, format!("feature `{name}` includes itself")));
                }
                if !groups.contains_key(name) {
                    return Err(bad(
                        path,
                        format!("feature `{group}` includes undeclared feature `{name}`"),
                    ));
                }
            }
        }
        Ok(Self(groups))
    }

    pub fn configure(
        &self,
        demand: &FeatureDemand,
        configuration: &mut Configuration,
        path: &Path,
    ) -> Result<()> {
        let atom = |name: &str| Atom::Value("feature".into(), name.into());
        configuration
            .declared
            .extend(self.0.keys().map(|name| atom(name)));

        let mut pending: Vec<_> = demand.names.iter().map(String::as_str).collect();
        if demand.defaults && self.0.contains_key("default") {
            pending.push("default");
        }
        let mut enabled = BTreeSet::new();
        while let Some(name) = pending.pop() {
            if !enabled.insert(name) {
                continue;
            }
            let members = self
                .0
                .get(name)
                .ok_or_else(|| bad(path, format!("requested feature `{name}` is not declared")))?;
            pending.extend(members.iter().map(String::as_str));
        }
        configuration.enabled.extend(enabled.into_iter().map(atom));
        Ok(())
    }
}

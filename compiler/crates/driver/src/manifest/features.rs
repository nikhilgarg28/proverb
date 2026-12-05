//! Feature declarations and activation for one package in one build context.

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
    pub fn include<'a>(
        &mut self,
        names: impl IntoIterator<Item = &'a str>,
        defaults: bool,
    ) -> bool {
        let prior = (self.names.len(), self.defaults);
        self.names.extend(names.into_iter().map(str::to_owned));
        self.defaults |= defaults;
        prior != (self.names.len(), self.defaults)
    }
}

pub enum Member {
    Local(String),
    Activate(String),
    Forward {
        key: String,
        feature: String,
        weak: bool,
    },
}

fn valid_name(name: &str) -> bool {
    !name.is_empty() && !name.contains(|c: char| c.is_whitespace() || ",:/?".contains(c))
}

impl Member {
    pub fn local_name<'a>(
        &'a self,
        features: &Features,
        eligible_optional: &BTreeSet<&str>,
    ) -> Option<&'a str> {
        match self {
            Self::Local(name) => Some(name),
            Self::Forward {
                key, weak: false, ..
            } if eligible_optional.contains(key.as_str()) && features.declares(key) => Some(key),
            _ => None,
        }
    }

    pub fn activation(&self) -> Option<&str> {
        match self {
            Self::Activate(key)
            | Self::Forward {
                key, weak: false, ..
            } => Some(key),
            _ => None,
        }
    }

    fn read(spelling: String, path: &Path) -> Result<Self> {
        if let Some(key) = spelling.strip_prefix("dep:")
            && valid_name(key)
        {
            return Ok(Self::Activate(key.into()));
        }
        if let Some((key, feature)) = spelling.split_once('/') {
            let (key, weak) = key
                .strip_suffix('?')
                .map_or((key, false), |key| (key, true));
            if valid_name(key) && valid_name(feature) {
                return Ok(Self::Forward {
                    key: key.into(),
                    feature: feature.into(),
                    weak,
                });
            }
        }
        if valid_name(&spelling) {
            return Ok(Self::Local(spelling));
        }
        Err(bad(path, format!("invalid feature entry `{spelling}`")))
    }
}

#[derive(Default)]
pub struct Features(BTreeMap<String, Vec<Member>>);

#[derive(Default)]
pub struct FeatureProjection<'a> {
    pub enabled: BTreeSet<&'a str>,
    pub activated: BTreeSet<&'a str>,
    pub forwarded: BTreeMap<&'a str, BTreeSet<&'a str>>,
}

impl Features {
    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.0.keys().map(String::as_str)
    }

    pub fn members(&self, group: &str) -> &[Member] {
        &self.0[group]
    }

    pub fn declares(&self, name: &str) -> bool {
        self.0.contains_key(name)
    }

    pub fn read(manifest: &Table, keys: &BTreeMap<String, bool>, path: &Path) -> Result<Self> {
        let mut groups = BTreeMap::new();
        let mut explicit = BTreeSet::new();
        for (name, value) in table(manifest, "features", path)?.into_iter().flatten() {
            if !valid_name(name) {
                return Err(bad(path, format!("invalid feature name `{name}`")));
            }
            let members = append_words(value, name, path)?
                .into_iter()
                .map(|word| Member::read(word, path))
                .collect::<Result<Vec<_>>>()?;
            for member in &members {
                if let Member::Activate(key) = member {
                    explicit.insert(key.clone());
                }
            }
            groups.insert(name.clone(), members);
        }
        for (key, optional) in keys {
            if *optional && !explicit.contains(key) {
                groups
                    .entry(key.clone())
                    .or_insert_with(|| vec![Member::Activate(key.clone())]);
            }
        }
        let mut mentioned = BTreeSet::new();
        for (group, members) in &groups {
            for member in members {
                let (key, needs_optional) = match member {
                    Member::Local(name) => {
                        if name == group {
                            return Err(bad(path, format!("feature `{name}` includes itself")));
                        }
                        if !groups.contains_key(name) {
                            return Err(bad(
                                path,
                                format!("feature `{group}` includes undeclared feature `{name}`"),
                            ));
                        }
                        continue;
                    }
                    Member::Activate(key) => (key, true),
                    Member::Forward { key, weak, .. } => (key, *weak),
                };
                let optional = keys.get(key).ok_or_else(|| {
                    bad(
                        path,
                        format!("feature `{group}` refers to unknown dependency `{key}`"),
                    )
                })?;
                if needs_optional && !optional {
                    return Err(bad(
                        path,
                        format!("feature `{group}` needs an optional dependency named `{key}`"),
                    ));
                }
                mentioned.insert(key);
            }
        }
        if let Some((key, _)) = keys
            .iter()
            .find(|(key, optional)| **optional && !mentioned.contains(key))
        {
            return Err(bad(
                path,
                format!("optional dependency `{key}` is not included in any feature"),
            ));
        }
        Ok(Self(groups))
    }

    pub fn project<'a>(
        &'a self,
        demand: &FeatureDemand,
        eligible_optional: &BTreeSet<&str>,
        all_groups: bool,
        path: &Path,
    ) -> Result<FeatureProjection<'a>> {
        let mut pending = Vec::new();
        for name in &demand.names {
            let (declared, _) = self
                .0
                .get_key_value(name)
                .ok_or_else(|| bad(path, format!("requested feature `{name}` is not declared")))?;
            pending.push(declared.as_str());
        }
        if all_groups {
            pending.extend(self.0.keys().map(String::as_str));
        } else if demand.defaults && self.0.contains_key("default") {
            pending.push("default");
        }
        let mut projection = FeatureProjection::default();
        while let Some(name) = pending.pop() {
            if !projection.enabled.insert(name) {
                continue;
            }
            for member in &self.0[name] {
                if let Some(local) = member.local_name(self, eligible_optional) {
                    pending.push(local);
                }
                if let Some(key) = member.activation() {
                    projection.activated.insert(key);
                }
                if let Member::Forward { key, feature, .. } = member {
                    projection.forwarded.entry(key).or_default().insert(feature);
                }
            }
        }
        Ok(projection)
    }

    pub fn configure(&self, configuration: &mut Configuration, enabled: &BTreeSet<String>) {
        let atom = |name: &str| Atom::Value("feature".into(), name.into());
        configuration
            .declared
            .extend(self.0.keys().map(|name| atom(name)));
        configuration
            .enabled
            .extend(enabled.iter().map(|name| atom(name)));
    }
}

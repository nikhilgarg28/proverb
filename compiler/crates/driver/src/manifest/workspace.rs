//! Workspace inheritance for package-selected commands.

use super::{append_words, bad, read, string, table};
use crate::pipeline::{Failure, Result};
use proverb_syntax::configuration::{Atom, Predicate, parse_predicate};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use toml::{Table, Value};

pub(super) struct Workspace {
    pub manifest: PathBuf,
    pub(super) data: Table,
}

const FIELDS: &[&str] = &[
    "version",
    "publish",
    "authors",
    "categories",
    "description",
    "documentation",
    "homepage",
    "keywords",
    "license",
    "license-file",
    "readme",
    "repository",
];

impl Workspace {
    pub(super) fn defines_dependency(&self, key: &str) -> bool {
        self.data
            .get("dependencies")
            .and_then(Value::as_table)
            .is_some_and(|dependencies| dependencies.contains_key(key))
    }

    pub(super) fn root(&self) -> &Path {
        self.manifest
            .parent()
            .expect("workspace manifest has a parent")
    }

    pub(super) fn words(&self, field: &str) -> Result<Vec<String>> {
        self.data
            .get(field)
            .map(|v| append_words(v, field, &self.manifest))
            .transpose()
            .map(Option::unwrap_or_default)
    }

    fn lists(&self, path: &Path) -> Result<bool> {
        if path == self.manifest {
            return Ok(true);
        }
        let package = path.parent().expect("package manifest has a parent");
        let root = self.root();
        let members = self.words("members")?;
        let literal = members.iter().any(|member| {
            !member.contains(['*', '?', '['])
                && root
                    .join(member)
                    .canonicalize()
                    .is_ok_and(|dir| dir == package)
        });
        if literal || self.excludes(path)? {
            return Ok(literal);
        }
        let Some(relative) = package.strip_prefix(root).ok() else {
            return Ok(false);
        };
        let options = glob::MatchOptions {
            require_literal_separator: true,
            require_literal_leading_dot: false,
            ..Default::default()
        };
        for member in members {
            if glob::Pattern::new(&member)
                .map_err(|e| bad(&self.manifest, e.to_string()))?
                .matches_path_with(relative, options)
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub(super) fn excludes(&self, path: &Path) -> Result<bool> {
        let package = path.parent().expect("package manifest has a parent");
        Ok(self.words("exclude")?.into_iter().any(|entry| {
            self.root()
                .join(entry)
                .canonicalize()
                .is_ok_and(|dir| package.starts_with(dir))
        }))
    }

    pub(super) fn read_workspace(path: &Path) -> Result<(Self, bool)> {
        let (manifest, parsed) = read(path)?;
        let data = table(&parsed, "workspace", &manifest)?
            .ok_or_else(|| bad(&manifest, "this manifest does not declare a workspace"))?
            .clone();
        Ok((Self { manifest, data }, parsed.contains_key("package")))
    }

    pub(super) fn expand(&self, entry: &str) -> Result<Vec<PathBuf>> {
        if Path::new(entry).is_absolute() {
            return Err(bad(
                &self.manifest,
                "workspace member paths must be relative",
            ));
        }
        if !entry.contains(['*', '?', '[']) {
            return Ok(vec![self.root().join(entry)]);
        }
        let root = self
            .root()
            .to_str()
            .ok_or_else(|| bad(&self.manifest, "workspace glob needs a Unicode root path"))?;
        let pattern = format!("{}/{entry}", glob::Pattern::escape(root));
        let options = glob::MatchOptions {
            require_literal_separator: true,
            ..Default::default()
        };
        let mut paths = Vec::new();
        for found in
            glob::glob_with(&pattern, options).map_err(|e| bad(&self.manifest, e.to_string()))?
        {
            let found = found.map_err(|e| bad(&self.manifest, e.to_string()))?;
            if found.is_dir() {
                paths.push(found);
            }
        }
        if paths.is_empty() {
            paths.push(self.root().join(entry));
        }
        Ok(paths)
    }

    pub(super) fn listed_members(&self, root_package: bool) -> Result<BTreeSet<PathBuf>> {
        let mut members = BTreeSet::new();
        if root_package {
            members.insert(self.manifest.clone());
        }
        for entry in self.words("members")? {
            let literal = !entry.contains(['*', '?', '[']);
            for directory in self.expand(&entry)? {
                let candidate = directory.join("Proverb.toml");
                if !literal && self.excludes(&candidate)? {
                    continue;
                }
                let path = candidate.canonicalize().map_err(|e| {
                    Failure::io(
                        &candidate,
                        format!("workspace member manifest not found: {e}"),
                    )
                })?;
                members.insert(path);
            }
        }
        Ok(members)
    }

    pub(super) fn default_members(
        &self,
        members: &BTreeSet<PathBuf>,
        root_package: bool,
    ) -> Result<BTreeSet<PathBuf>> {
        if !self.data.contains_key("default-members") {
            return Ok(if root_package {
                BTreeSet::from([self.manifest.clone()])
            } else {
                members.clone()
            });
        }
        let mut declared = BTreeSet::new();
        for entry in self.words("members")? {
            for directory in self.expand(&entry)? {
                if let Ok(dir) = directory.canonicalize() {
                    declared.insert(dir);
                }
            }
        }
        let mut defaults = BTreeSet::new();
        for entry in self.words("default-members")? {
            for directory in self.expand(&entry)? {
                let candidate = directory.join("Proverb.toml");
                if let Ok(path) = candidate.canonicalize()
                    && members.contains(&path)
                {
                    defaults.insert(path);
                } else if !self.excludes(&candidate)?
                    || !directory
                        .canonicalize()
                        .is_ok_and(|dir| declared.contains(&dir))
                {
                    return Err(bad(
                        &self.manifest,
                        format!(
                            "default member `{}` is not a workspace member",
                            directory.display()
                        ),
                    ));
                }
            }
        }
        Ok(defaults)
    }

    pub(super) fn load(
        path: &Path,
        manifest: &Table,
        package: &Table,
        snapshot: Option<&Path>,
    ) -> Result<Option<Self>> {
        if super::is_script(path) {
            // A single-file package belongs to no workspace (`pkg.script`).
            return Ok(None);
        }
        let own = table(manifest, "workspace", path)?;
        let explicit = string(package, "workspace", path)?;
        if own.is_some() && explicit.is_some() {
            return Err(bad(
                path,
                "a workspace root cannot also set package.workspace",
            ));
        }
        let directory = path.parent().expect("package manifest has a parent");
        let mut owner = own.map(|data| Self {
            manifest: path.into(),
            data: data.clone(),
        });
        if let Some(relative) = explicit {
            if Path::new(relative).is_absolute() {
                return Err(bad(path, "package.workspace needs a relative directory"));
            }
            let location = directory.join(relative).join("Proverb.toml");
            if let Some(root) = snapshot
                && !location
                    .canonicalize()
                    .is_ok_and(|path| path.starts_with(root))
            {
                return Err(bad(
                    path,
                    "package.workspace must stay in the fetched Git snapshot",
                ));
            }
            let (manifest, parsed) = read(&location)?;
            let data = table(&parsed, "workspace", &manifest)?
                .ok_or_else(|| bad(&manifest, "package.workspace must point to a workspace"))?;
            let workspace = Self {
                manifest,
                data: data.clone(),
            };
            if !workspace.lists(path)? {
                return Err(bad(path, "the explicit workspace must list this package"));
            }
            if owner
                .as_ref()
                .is_some_and(|prior| prior.manifest != workspace.manifest)
            {
                return Err(bad(path, "package belongs to two workspaces"));
            }
            owner = Some(workspace);
        }

        for ancestor in directory
            .ancestors()
            .skip(1)
            .take_while(|ancestor| snapshot.is_none_or(|root| ancestor.starts_with(root)))
        {
            let file = ancestor.join("Proverb.toml");
            if !file.try_exists().map_err(|e| Failure::io(&file, e))? {
                continue;
            }
            let (manifest, parsed) = read(&file)?;
            let Some(data) = table(&parsed, "workspace", &manifest)? else {
                continue;
            };
            let enclosing = Self {
                manifest,
                data: data.clone(),
            };
            if owner
                .as_ref()
                .is_some_and(|prior| prior.manifest == enclosing.manifest)
            {
                return Ok(owner);
            }
            if enclosing.lists(path)? {
                if owner.is_some() {
                    return Err(bad(path, "package belongs to two workspaces"));
                }
                return Ok(Some(enclosing));
            }
            if owner.is_none() && !enclosing.excludes(path)? {
                // The workspace closure validates automatic membership.
                return Ok(Some(enclosing));
            }
            break;
        }

        Ok(owner)
    }

    pub(super) fn package_fields(
        workspace: Option<&Self>,
        package: &Table,
        path: &Path,
    ) -> Result<Table> {
        let mut expanded = package.clone();
        for (key, value) in package {
            let Some(marker) = value.as_table().filter(|v| v.contains_key("workspace")) else {
                continue;
            };
            if key == "metadata" {
                continue;
            }
            if !FIELDS.contains(&key.as_str())
                || marker.len() != 1
                || marker.get("workspace").and_then(Value::as_bool) != Some(true)
            {
                return Err(bad(
                    path,
                    format!("package.{key} cannot inherit with this value"),
                ));
            }
            let workspace = workspace.ok_or_else(|| bad(path, "inheritance needs a workspace"))?;
            let inherited = table(&workspace.data, "package", &workspace.manifest)?
                .and_then(|fields| fields.get(key))
                .ok_or_else(|| bad(path, format!("workspace.package.{key} is not defined")))?;
            expanded.insert(key.clone(), inherited.clone());
        }
        Ok(expanded)
    }

    pub(super) fn dependency(&self, key: &str, local: &Table, path: &Path) -> Result<Table> {
        let mut base = table(&self.data, "dependencies", &self.manifest)?
            .and_then(|table| table.get(key))
            .and_then(Value::as_table)
            .cloned()
            .ok_or_else(|| bad(path, format!("workspace dependency `{key}` is not defined")))?;
        if base.contains_key("trusted") {
            return Err(bad(
                &self.manifest,
                format!(
                    "workspace dependency `{key}` cannot approve trust; put `trusted` on the member's dependency entry"
                ),
            ));
        }
        for key in ["public", "optional"] {
            if let Some(value) = base.remove(key)
                && value.as_bool() != Some(false)
            {
                return Err(bad(
                    &self.manifest,
                    format!("workspace dependency `{key}` must be omitted or false"),
                ));
            }
        }
        for (field, value) in local {
            match field.as_str() {
                "workspace" => {}
                "cfg" => {
                    if exact(Some(value), path)? != exact(base.get("cfg"), &self.manifest)? {
                        return Err(bad(
                            path,
                            format!("inherited dependency `{key}` changes exact cfg"),
                        ));
                    }
                }
                "features" => {
                    let mut inherited = base
                        .get("features")
                        .map(|v| append_words(v, "features", &self.manifest))
                        .transpose()?
                        .unwrap_or_default();
                    inherited.extend(append_words(value, "features", path)?);
                    base.insert(
                        field.clone(),
                        Value::Array(inherited.into_iter().map(Value::String).collect()),
                    );
                }
                "default-features" | "public" | "optional" | "trusted" => {
                    base.insert(field.clone(), value.clone());
                }
                _ => eprintln!(
                    "warning: {}: ignored field `{field}` on inherited dependency `{key}`",
                    path.display()
                ),
            }
        }
        Ok(base)
    }
}

fn exact(value: Option<&Value>, path: &Path) -> Result<BTreeSet<Atom>> {
    let words = value
        .map(|v| append_words(v, "cfg", path))
        .transpose()?
        .unwrap_or_default();
    words
        .into_iter()
        .map(|s| match parse_predicate(&s) {
            Ok(Predicate::Atom(atom)) => Ok(atom),
            _ => Err(bad(path, format!("`{s}` must be one exact cfg option"))),
        })
        .collect()
}

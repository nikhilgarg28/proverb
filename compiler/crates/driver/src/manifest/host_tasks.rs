//! Decode host task requirements without reading task input files or running tools.

use super::{
    Dependency, RequirementScope, Workspace, append_words, bad, dependencies, named, string, table,
};
use crate::pipeline::Result;
use proverb_syntax::configuration::Configuration;
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
};
use toml::{Table, Value};

#[derive(Clone, PartialEq, Eq)]
pub enum TargetRoot {
    Source(PathBuf),
    Generated { task: String, output: String },
}

impl TargetRoot {
    pub fn source(&self) -> Option<&Path> {
        match self {
            Self::Source(path) => Some(path),
            Self::Generated { .. } => None,
        }
    }

    pub fn checked_source(&self, manifest: &Path) -> Result<&Path> {
        match self {
            Self::Source(path) => Ok(path),
            Self::Generated { task, output } => Err(bad(
                manifest,
                format!(
                    "cannot load generated source `{output}` from task `{task}`: this driver has no enforcing host-task executor"
                ),
            )),
        }
    }
}

pub(super) fn target_root(entry: &Table, path: &Path) -> Result<Option<TargetRoot>> {
    let Some(value) = entry.get("path") else {
        return Ok(None);
    };
    if let Some(source) = value.as_str() {
        return Ok(Some(TargetRoot::Source(source.into())));
    }
    let generated = value.as_table().ok_or_else(|| {
        bad(
            path,
            "target path must be a string or a table with `task` and `output`",
        )
    })?;
    fields(
        generated,
        &["task", "output"],
        "generated target path",
        path,
    )?;
    let task = string(generated, "task", path)?
        .ok_or_else(|| bad(path, "generated target path needs a `task`"))?;
    named(task, path)?;
    let output = string(generated, "output", path)?
        .ok_or_else(|| bad(path, "generated target path needs an `output`"))?;
    relative(output, "generated target output", path)?;
    if Path::new(output)
        .extension()
        .is_none_or(|extension| extension != "prvb")
    {
        return Err(bad(path, "generated target output must name a .prvb file"));
    }
    Ok(Some(TargetRoot::Generated {
        task: task.into(),
        output: output.into(),
    }))
}

#[derive(Default)]
pub(super) struct HostTasks {
    outputs: BTreeMap<String, BTreeSet<String>>,
    pub requirements: Vec<Dependency>,
}

impl HostTasks {
    pub fn read(manifest: &Table, path: &Path, workspace: Option<&Workspace>) -> Result<Self> {
        let Some(build) = table(manifest, "build", path)? else {
            return Ok(Self::default());
        };
        fields(build, &["tasks"], "build", path)?;
        let mut tasks = Self::default();
        for (name, task) in table(build, "tasks", path)?.into_iter().flatten() {
            let alias = named(name, path)?;
            let task = task
                .as_table()
                .ok_or_else(|| bad(path, format!("host task `{name}` needs a table")))?;
            fields(
                task,
                &["tool", "args", "inputs", "env", "outputs"],
                "host task",
                path,
            )?;
            let args = words(task, "args", path)?;
            if args.iter().any(|arg| arg.contains('\0')) {
                return Err(bad(
                    path,
                    format!("host task `{name}` has an argument containing NUL"),
                ));
            }
            paths(task, "inputs", path)?;
            let env = words(task, "env", path)?;
            if env.iter().any(|key| !env_name(key))
                || env.iter().collect::<BTreeSet<_>>().len() != env.len()
            {
                return Err(bad(
                    path,
                    format!("host task `{name}` needs unique environment variable names"),
                ));
            }
            let outputs = paths(task, "outputs", path)?;
            if outputs.is_empty() {
                return Err(bad(
                    path,
                    format!("host task `{name}` needs at least one output"),
                ));
            }
            tasks.outputs.insert(name.clone(), outputs);
            let mut tool = table(task, "tool", path)?
                .cloned()
                .ok_or_else(|| bad(path, format!("host task `{name}` needs a tool requirement")))?;
            let binary = string(&tool, "bin", path)?
                .ok_or_else(|| {
                    bad(
                        path,
                        format!("host task `{name}` needs a binary target in its tool requirement"),
                    )
                })?
                .to_owned();
            named(&binary, path)?;
            tool.remove("bin");
            for field in ["optional", "public", "cfg", "workspace"] {
                if tool.contains_key(field) {
                    return Err(bad(
                        path,
                        format!("host task `{name}` tool does not support `{field}`"),
                    ));
                }
            }
            // A tool reuses the ordinary dependency source parser and resolver.
            // The task edge is separate from package feature and source aliases.
            let manifest = Table::from_iter([(
                "dependencies".into(),
                Value::Table(Table::from_iter([(alias, Value::Table(tool))])),
            )]);
            let mut requirement = dependencies(
                &manifest,
                None,
                &Configuration::default(),
                path,
                RequirementScope::ResolveLibrary,
                workspace,
            )?
            .pop()
            .expect("one unconditional tool requirement");
            requirement.table = format!("build.tasks.{name:?}.tool");
            requirement.key.clone_from(&binary);
            requirement.host_binary = Some(binary);
            tasks.requirements.push(requirement);
        }
        Ok(tasks)
    }

    pub fn validate(&self, root: &TargetRoot, path: &Path) -> Result<()> {
        if let TargetRoot::Generated { task, output } = root {
            let outputs = self.outputs.get(task).ok_or_else(|| {
                bad(
                    path,
                    format!("generated target refers to undeclared host task `{task}`"),
                )
            })?;
            if !outputs.contains(output) {
                return Err(bad(
                    path,
                    format!("host task `{task}` does not declare output `{output}`"),
                ));
            }
        }
        Ok(())
    }
}

fn fields(table: &Table, allowed: &[&str], kind: &str, path: &Path) -> Result<()> {
    if let Some(field) = table
        .keys()
        .find(|field| !allowed.contains(&field.as_str()))
    {
        return Err(bad(path, format!("unsupported {kind} field `{field}`")));
    }
    Ok(())
}

fn words(data: &Table, field: &str, path: &Path) -> Result<Vec<String>> {
    data.get(field)
        .map(|value| append_words(value, field, path))
        .transpose()
        .map(Option::unwrap_or_default)
}

fn relative(value: &str, kind: &str, path: &Path) -> Result<()> {
    if value.contains(['\\', ':', '\0'])
        || value.split('/').any(|part| matches!(part, "" | "." | ".."))
    {
        return Err(bad(
            path,
            format!("{kind} `{value}` must be a package-relative file path"),
        ));
    }
    Ok(())
}

fn paths(data: &Table, field: &str, path: &Path) -> Result<BTreeSet<String>> {
    let mut paths = BTreeSet::new();
    for value in words(data, field, path)? {
        relative(&value, field, path)?;
        if !paths.insert(value.clone()) {
            return Err(bad(
                path,
                format!("duplicate host task `{field}` path `{value}`"),
            ));
        }
    }
    for value in &paths {
        if value
            .match_indices('/')
            .any(|(index, _)| paths.contains(&value[..index]))
        {
            return Err(bad(
                path,
                format!("host task `{field}` path `{value}` has a parent declared as a file"),
            ));
        }
    }
    Ok(paths)
}

fn env_name(key: &str) -> bool {
    let mut bytes = key.bytes();
    bytes
        .next()
        .is_some_and(|byte| byte.is_ascii_alphabetic() || byte == b'_')
        && bytes.all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
}

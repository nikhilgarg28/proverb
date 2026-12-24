//! Explicit toolchain selection for Linux C builds.

use crate::{
    build::tool,
    build_options::Options,
    pipeline::{Failure, Result},
};
use proverb_target::{Platform, Target};
use serde::Deserialize;
use std::{
    collections::BTreeMap,
    ffi::OsStr,
    fs,
    path::{Path, PathBuf},
    process::Command,
};

const PLATFORM: &str = "linux/amd64";
pub const FILE: &str = "Proverb.toolchain.toml";
/// Where a pinned compiler sees the directory of the file that imports a header.
pub const INCLUDE: &str = "/include";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct File {
    version: u32,
    toolchains: BTreeMap<String, Record>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
struct Record {
    target: String,
    backend: String,
    compiler_sha256: String,
    image: String,
}

pub struct Toolchain {
    pub path: PathBuf,
    name: String,
    image: String,
}

fn failure(path: &Path, message: impl Into<String>, help: impl Into<String>) -> Failure {
    let mut error = Failure::new(903, message, help);
    error.file = Some(path.into());
    error
}

fn sha256(digest: &str) -> bool {
    digest.len() == 64
        && digest
            .bytes()
            .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
}

fn immutable_image(image: &str) -> bool {
    image
        .split_once("@sha256:")
        .is_some_and(|(repository, digest)| {
            !repository.is_empty()
                && repository.as_bytes()[0].is_ascii_alphanumeric()
                && repository.bytes().all(|byte| {
                    byte.is_ascii_lowercase() || byte.is_ascii_digit() || b"./_:-".contains(&byte)
                })
                && sha256(digest)
        })
}

impl Toolchain {
    pub fn load(root: &Path, name: &str, options: &Options) -> Result<Self> {
        let path = root.join(FILE);
        let invalid = |message| failure(&path, message, "Check the workspace toolchain file.");
        let text = fs::read_to_string(&path).map_err(|error| {
            failure(
                &path,
                format!("cannot read the selected toolchain file: {error}"),
                format!("Define toolchain `{name}` in the workspace's {FILE}."),
            )
        })?;
        // Decode the version first so newer layouts receive a version error.
        let table: toml::Table = toml::from_str(&text)
            .map_err(|error| invalid(format!("invalid toolchain file: {error}")))?;
        match table.get("version").and_then(toml::Value::as_integer) {
            Some(1) => (),
            Some(version) => {
                return Err(invalid(format!(
                    "unsupported toolchain file version {version}"
                )));
            }
            None => return Err(invalid("toolchain file needs integer `version = 1`".into())),
        }
        let file: File = toml::Value::Table(table)
            .try_into()
            .map_err(|error| invalid(format!("invalid toolchain file: {error}")))?;
        debug_assert_eq!(file.version, 1);
        let record = file
            .toolchains
            .get(name)
            .ok_or_else(|| invalid(format!("no toolchain record named `{name}`")))?;
        if record.target != PLATFORM
            || record.backend != options.backend.name()
            || !cfg!(all(target_os = "linux", target_arch = "x86_64"))
            || options.platform.triple() != Platform::host().triple()
            || options.target != Target::host()
        {
            return Err(invalid(format!(
                "toolchain `{name}` requires a matching Linux x86-64 host and C build target"
            )));
        }
        if !immutable_image(&record.image) {
            return Err(invalid(format!(
                "toolchain `{name}` needs an image pinned by a SHA-256 digest"
            )));
        }
        if !record
            .compiler_sha256
            .strip_prefix("sha256:")
            .is_some_and(sha256)
        {
            return Err(invalid(format!(
                "toolchain `{name}` needs a `compiler-sha256` in the form `sha256:DIGEST`"
            )));
        }
        // /proc/self/exe identifies this process's loaded executable even
        // if a build replaced the path after the process started.
        let executable = Path::new("/proc/self/exe");
        let digest = fs::File::open(executable)
            .and_then(proverb_package::sha256_reader)
            .map_err(|error| Failure::io(executable, error))?;
        if digest != record.compiler_sha256 {
            return Err(failure(
                &path,
                format!("running Proverb does not match toolchain `{name}` (`{digest}`)"),
                "Use the pinned Proverb executable or update the compiler digest explicitly.",
            ));
        }
        Ok(Self {
            path,
            name: name.into(),
            image: record.image.clone(),
        })
    }

    pub fn gcc(&self, scratch: &Path, arguments: &[&OsStr], stage: &str) -> Result<()> {
        let mut command = self.command(scratch, None)?;
        command.args(arguments);
        tool(&mut command, stage).map_err(|mut error| {
            error.file = Some(self.path.clone());
            error.help = format!(
                "Toolchain `{}` requires a local Docker daemon and its pinned image. Prepare it with `docker pull --platform {PLATFORM} {}`.\n{}",
                self.name, self.image, error.help,
            );
            error
        })
    }

    /// The pinned compiler, run in `scratch` as its working directory,
    /// with `include` (when given) readable at [`INCLUDE`].
    pub fn command(&self, scratch: &Path, include: Option<&Path>) -> Result<Command> {
        let scratch = scratch
            .canonicalize()
            .map_err(|error| Failure::io(scratch, error))?;
        let source = scratch
            .to_str()
            .filter(|path| !path.contains([',', '"', '\n', '\r']))
            .ok_or_else(|| {
                failure(
                    &self.path,
                    format!("cannot mount build directory {}", scratch.display()),
                    "Use a Unicode output path without commas, quotes, or line breaks.",
                )
            })?;
        let mut command = Command::new("docker");
        command.args([
            "run",
            "--rm",
            "--pull=never",
            "--platform",
            PLATFORM,
            "--network=none",
            "--read-only",
            "--tmpfs",
            "/tmp:mode=1777",
            "--cap-drop=ALL",
            "--security-opt=no-new-privileges",
            "--user",
            &mount_user(&scratch)?,
            "--env",
            "LC_ALL=C",
            "--env",
            "TZ=UTC",
            "--env",
            "SOURCE_DATE_EPOCH=1",
            "--env",
            "HOME=/tmp",
            "--env",
            "TMPDIR=/tmp",
            "--mount",
            &format!("type=bind,source={source},target=/build"),
            "--workdir",
            "/build",
        ]);
        if let Some(include) = include {
            let include = include
                .to_str()
                .filter(|path| !path.contains([',', '"', '\n', '\r']))
                .ok_or_else(|| {
                    failure(
                        &self.path,
                        format!("cannot mount header directory {}", include.display()),
                        "Use a Unicode source path without commas, quotes, or line breaks.",
                    )
                })?;
            command.args([
                "--mount",
                &format!("type=bind,source={include},target={INCLUDE},readonly"),
            ]);
        }
        command.args(["--entrypoint", "/usr/local/bin/gcc", &self.image]);
        Ok(command)
    }
}

#[cfg(unix)]
fn mount_user(scratch: &Path) -> Result<String> {
    use std::os::unix::fs::MetadataExt;

    let metadata = scratch
        .metadata()
        .map_err(|error| Failure::io(scratch, error))?;
    Ok(format!("{}:{}", metadata.uid(), metadata.gid()))
}

#[cfg(not(unix))]
fn mount_user(scratch: &Path) -> Result<String> {
    Err(Failure::io(scratch, "pinned C builds require a Linux host"))
}

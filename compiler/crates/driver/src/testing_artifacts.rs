//! Local reuse of the harness and linked test executable. A compiler or
//! linker must report its host inputs before its result can be reused.
use crate::{
    build::{Scratch, tool},
    cache::{self, TargetCache, encode},
    pipeline::Result,
    timings::Timings,
};
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeSet,
    ffi::{OsStr, OsString},
    fs,
    path::{Path, PathBuf},
    process::Command,
};

pub struct TestArtifacts<'a> {
    cc: OsString,
    cache: Option<&'a TargetCache>,
    context: Option<blake3::Hash>,
    optimize: bool,
    environment: Vec<(OsString, OsString)>,
}

#[derive(Serialize, Deserialize)]
struct Dependency {
    path: PathBuf,
    content: Option<[u8; 32]>,
}

#[derive(Serialize, Deserialize)]
struct Runner {
    revision: [u8; 32],
    artifact: [u8; 32],
    tests: Vec<usize>,
}

fn selection_key(revision: [u8; 32], tests: &[usize]) -> [u8; 32] {
    let mut hash = blake3::Hasher::new_keyed(&revision);
    encode(&mut hash, &tests);
    *hash.finalize().as_bytes()
}

impl TestArtifacts<'_> {
    pub fn new(cache: Option<&TargetCache>, optimize: bool) -> TestArtifacts<'_> {
        let cc = std::env::var_os("CC").unwrap_or_else(|| "cc".into());
        let environment = tool_environment(&cc);
        let context = cache.and_then(|_| compiler_context(&cc, &environment));
        TestArtifacts {
            cc,
            cache,
            context,
            optimize,
            environment,
        }
    }

    pub fn compile(
        &self,
        name: &str,
        source: &str,
        flags: &[&str],
        scratch: &Scratch,
        timings: &mut Timings,
    ) -> Result<PathBuf> {
        let source_path = scratch.write(&format!("{name}.c"), source)?;
        let object = format!("{name}.o");
        let optimize = if self.optimize { "-O2" } else { "-O0" };
        let key = self.key(name, |hash| {
            hash.update(source.as_bytes());
            if !flags.is_empty() {
                encode(hash, &flags);
            }
            Some(())
        });
        self.build(
            name,
            &object,
            self.path(key),
            scratch,
            timings,
            |command, path, deps| {
                command.args(["-std=c11", optimize, "-c"]);
                command.args(flags);
                if let Some(deps) = deps {
                    command.arg("-MD").arg("-MF").arg(deps);
                }
                command.arg(&source_path).arg("-o").arg(path);
            },
        )
    }

    pub fn link(
        &self,
        objects: &[PathBuf],
        source: Option<[u8; 32]>,
        tests: &[usize],
        scratch: &Scratch,
        timings: &mut Timings,
    ) -> Result<PathBuf> {
        let (executable, key) =
            self.link_output("test-link", runner_name(), objects, scratch, timings)?;
        let path = self.path(key);
        if let (Some(cache), Some(revision), Some(key), Some(path)) =
            (self.cache, self.runner_revision(source), key, path)
            && path.is_file()
        {
            remember_runner(cache, revision, key, tests);
        }
        Ok(executable)
    }

    pub fn program(
        &self,
        objects: &[PathBuf],
        scratch: &Scratch,
        timings: &mut Timings,
    ) -> Result<PathBuf> {
        self.link_output("link", "program", objects, scratch, timings)
            .map(|(file, _)| file)
    }

    fn link_output(
        &self,
        stage: &str,
        name: &str,
        objects: &[PathBuf],
        scratch: &Scratch,
        timings: &mut Timings,
    ) -> Result<(PathBuf, Option<blake3::Hash>)> {
        let key = self.key(stage, |hash| {
            for object in objects {
                hash.update(hash_file(object)?.as_bytes());
            }
            Some(())
        });
        let path = self.path(key);
        let executable = self.build(
            stage,
            name,
            path.clone(),
            scratch,
            timings,
            |command, path, deps| {
                if let Some(deps) = deps {
                    if cfg!(target_os = "macos") {
                        command
                            .args(["-Xlinker", "-dependency_info", "-Xlinker"])
                            .arg(deps);
                    } else {
                        let mut flag = OsString::from("--dependency-file=");
                        flag.push(deps);
                        command.arg("-Xlinker").arg(flag);
                    }
                }
                command.args(objects).arg("-o").arg(path);
            },
        )?;
        Ok((executable, key))
    }

    pub fn native_runner_revision(&self, source: Option<[u8; 32]>) -> Option<[u8; 32]> {
        self.cache?;
        let mut hash = blake3::Hasher::new_derive_key("Proverb standalone test executable v2");
        hash.update(&source?);
        if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
            hash.update(self.context?.as_bytes());
            encode(
                &mut hash,
                &(
                    super::REPORT_ABI,
                    super::LAUNCHER,
                    super::APPLE_LAUNCHER_FLAGS,
                ),
            );
        }
        let linker = crate::build::dev_linker();
        let paths = std::env::var_os("PATH")?;
        let path = find_tool(&linker, &paths)?;
        encode(&mut hash, &path.as_os_str().as_encoded_bytes());
        encode(
            &mut hash,
            &std::env::current_dir().ok()?.as_os_str().as_encoded_bytes(),
        );
        hash.update(hash_file(&path)?.as_bytes());
        let env: std::collections::BTreeMap<_, _> = std::env::vars_os().collect();
        for (key, value) in env {
            encode(
                &mut hash,
                &(key.as_encoded_bytes(), value.as_encoded_bytes()),
            );
        }
        Some(*hash.finalize().as_bytes())
    }

    pub fn remember_native_runner(
        &self,
        revision: Option<[u8; 32]>,
        executable: &Path,
        tests: &[usize],
    ) {
        let (Some(cache), Some(revision)) = (self.cache, revision) else {
            return;
        };
        if let Ok(bytes) = fs::read(executable) {
            let key = blake3::hash(&bytes);
            if cache.linked_generation(&key).is_file() {
                remember_runner(cache, revision, key, tests);
            }
        }
    }

    pub fn reuse_runner(
        &self,
        native_revision: Option<[u8; 32]>,
        source: Option<[u8; 32]>,
        tests: &[usize],
        scratch: &Scratch,
        timings: &mut Timings,
    ) -> Result<Option<(PathBuf, Vec<usize>)>> {
        let Some(cache) = self.cache else {
            return Ok(None);
        };
        for (revision, native) in [
            (native_revision, true),
            (self.runner_revision(source), false),
        ] {
            let Some(revision) = revision else { continue };

            let runner: Option<Runner> = cache
                .read_keyed("test-runner-selection", selection_key(revision, tests))
                .or_else(|| cache.read_keyed("test-runner-latest", revision));
            if let Some(runner) = runner
                && runner.revision == revision
                && tests
                    .iter()
                    .all(|id| runner.tests.binary_search(id).is_ok())
            {
                let key = blake3::Hash::from(runner.artifact);
                let cached = timings.lookup("test-artifact-read", || {
                    if native {
                        let bytes = fs::read(cache.linked_generation(&key)).ok()?;
                        (blake3::hash(&bytes) == key).then_some(bytes)
                    } else {
                        read(&cache.test_artifact(key))
                    }
                });
                if let Some(bytes) = cached {
                    let executable = restore(scratch, runner_name(), &bytes, true)?;
                    timings.reuse("test-executable", 1, 0);
                    return Ok(Some((executable, runner.tests)));
                }
            }
        }
        Ok(None)
    }

    fn runner_revision(&self, source: Option<[u8; 32]>) -> Option<[u8; 32]> {
        self.key("test-runner", |hash| {
            hash.update(&source?);
            Some(())
        })
        .map(|hash| *hash.as_bytes())
    }

    fn path(&self, key: Option<blake3::Hash>) -> Option<PathBuf> {
        Some(self.cache?.test_artifact(key?))
    }

    fn key(
        &self,
        stage: &str,
        input: impl FnOnce(&mut blake3::Hasher) -> Option<()>,
    ) -> Option<blake3::Hash> {
        let mut hash = blake3::Hasher::new();
        hash.update(self.context?.as_bytes());
        encode(&mut hash, &(stage, self.optimize));
        input(&mut hash)?;
        Some(hash.finalize())
    }

    fn build(
        &self,
        stage: &str,
        name: &str,
        cache_path: Option<PathBuf>,
        scratch: &Scratch,
        timings: &mut Timings,
        args: impl Fn(&mut Command, &Path, Option<&Path>),
    ) -> Result<PathBuf> {
        let output = scratch.path.join(name);
        if let Some(cache_path) = &cache_path {
            let cached = timings.lookup("test-artifact-read", || read(cache_path));
            if let Some(bytes) = cached {
                restore(scratch, name, &bytes, matches!(stage, "test-link" | "link"))?;
                timings.reuse(stage, 1, 0);
                return Ok(output);
            }
        }
        let deps = scratch.path.join(format!("{name}.d"));
        let run = |deps| {
            let mut command = Command::new(&self.cc);
            command
                .env_clear()
                .envs(self.environment.iter().map(|(k, v)| (k, v)));
            args(&mut command, &output, deps);
            tool(&mut command, stage)
        };
        let tracked = timings.measure(stage, || {
            if cache_path.is_some() && run(Some(&deps)).is_ok() {
                return Ok(true);
            }
            run(None).map(|()| false)
        })?;
        if let Some(cache_path) = cache_path {
            timings.reuse(stage, 0, 1);
            if tracked {
                timings.measure("test-artifact-write", || {
                    publish(&cache_path, &output, &deps, &scratch.path)
                });
            }
        }
        Ok(output)
    }
}

fn remember_runner(cache: &TargetCache, revision: [u8; 32], key: blake3::Hash, tests: &[usize]) {
    let runner = Runner {
        revision,
        artifact: *key.as_bytes(),
        tests: tests.to_vec(),
    };
    cache.write_keyed(
        "test-runner-selection",
        selection_key(revision, tests),
        &runner,
    );
    cache.write_keyed("test-runner-latest", revision, &runner);
}

fn runner_name() -> &'static str {
    if cfg!(windows) {
        "harness.exe"
    } else {
        "harness"
    }
}

fn restore(scratch: &Scratch, name: &str, bytes: &[u8], executable: bool) -> Result<PathBuf> {
    let path = scratch.write(name, bytes)?;
    #[cfg(unix)]
    if executable {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o700))
            .map_err(|error| crate::pipeline::Failure::io(&path, error))?;
    }
    Ok(path)
}

fn hash_file(path: &Path) -> Option<blake3::Hash> {
    let mut hash = blake3::Hasher::new();
    hash.update_reader(fs::File::open(path).ok()?).ok()?;
    Some(hash.finalize())
}

// User-supplied wrappers can read arbitrary variables. Only give the
// system tools a bounded environment when all three commands resolve there.
fn tool_environment(cc: &OsStr) -> Vec<(OsString, OsString)> {
    let paths = std::env::var_os("PATH").unwrap_or_default();
    let system = cfg!(any(target_os = "linux", target_os = "macos"))
        && std::env::var_os("CC").is_none()
        && [cc, OsStr::new("as"), OsStr::new("ld")].iter().all(|name| {
            std::env::split_paths(&paths)
                .map(|p| p.join(name))
                .find(|p| p.is_file())
                .and_then(|p| p.canonicalize().ok())
                .is_some_and(|p| p.starts_with("/usr/bin"))
        });
    let relevant = |key: &OsStr| {
        let s = key.to_string_lossy();
        matches!(
            s.as_ref(),
            "PATH"
                | "HOME"
                | "TMPDIR"
                | "TMP"
                | "TEMP"
                | "LANG"
                | "LANGUAGE"
                | "CPATH"
                | "C_INCLUDE_PATH"
                | "COMPILER_PATH"
                | "LIBRARY_PATH"
                | "SOURCE_DATE_EPOCH"
                | "SDKROOT"
                | "DEVELOPER_DIR"
                | "MACOSX_DEPLOYMENT_TARGET"
                | "ARCHFLAGS"
                | "DEPENDENCIES_OUTPUT"
                | "SUNPRO_DEPENDENCIES"
        ) || [
            "LC_", "LD_", "DYLD_", "GCC_", "CLANG_", "CCC_", "RC_", "ASAN_", "UBSAN_",
        ]
        .iter()
        .any(|p| s.starts_with(p))
    };
    std::env::vars_os()
        .filter(|(key, _)| !system || relevant(key))
        .collect::<std::collections::BTreeMap<_, _>>()
        .into_iter()
        .collect()
}

fn find_tool(name: &OsStr, paths: &OsStr) -> Option<PathBuf> {
    let executable = |path: &Path| {
        let Ok(meta) = path.metadata() else {
            return false;
        };
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            meta.is_file() && meta.permissions().mode() & 0o111 != 0
        }
        #[cfg(not(unix))]
        {
            meta.is_file()
        }
    };
    let path = Path::new(name);
    if path.components().count() > 1 || path.is_absolute() {
        executable(path)
            .then(|| fs::canonicalize(path).ok())
            .flatten()
    } else {
        std::env::split_paths(paths)
            .map(|dir| dir.join(path))
            .find(|path| executable(path))
            .and_then(|path| fs::canonicalize(path).ok())
    }
}

fn compiler_context(cc: &OsStr, environment: &[(OsString, OsString)]) -> Option<blake3::Hash> {
    if !cfg!(any(target_os = "linux", target_os = "macos")) {
        return None;
    }
    let paths = std::env::var_os("PATH")?;
    let mut hash = blake3::Hasher::new();
    encode(
        &mut hash,
        &std::env::current_dir().ok()?.as_os_str().as_encoded_bytes(),
    );
    for tool in [cc, OsStr::new("as"), OsStr::new("ld")] {
        let path = find_tool(tool, &paths)?;
        encode(&mut hash, &path.as_os_str().as_encoded_bytes());
        hash.update(hash_file(&path)?.as_bytes());
    }
    #[cfg(target_os = "macos")]
    for tool in [cc, OsStr::new("as"), OsStr::new("ld")] {
        let selected = Command::new("/usr/bin/xcrun")
            .arg("--find")
            .arg(tool)
            .output()
            .ok()?;
        if !selected.status.success() {
            return None;
        }
        let path = Path::new(std::str::from_utf8(&selected.stdout).ok()?.trim_end());
        encode(&mut hash, &path.as_os_str().as_encoded_bytes());
        hash.update(hash_file(path)?.as_bytes());
    }
    for (key, value) in environment {
        encode(
            &mut hash,
            &(key.as_encoded_bytes(), value.as_encoded_bytes()),
        );
    }
    Some(hash.finalize())
}

fn read(path: &Path) -> Option<Vec<u8>> {
    let wire = cache::read(path)?;
    let header_end = wire.iter().position(|&b| b == b'\n')?;
    let deps: Vec<Dependency> = serde_json::from_slice(&wire[..header_end]).ok()?;
    for dep in deps {
        match dep.content {
            Some(expected) if hash_file(&dep.path)?.as_bytes() == &expected => {}
            None if fs::metadata(&dep.path)
                .is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound) => {}
            _ => return None,
        }
    }
    Some(wire[header_end + 1..].to_vec())
}

fn publish(path: &Path, output: &Path, depfile: &Path, scratch: &Path) -> Option<()> {
    let report = fs::read(depfile).ok()?;
    let deps = if report.first() == Some(&0) {
        apple_dependencies(&report)?
    } else {
        dependency_paths(std::str::from_utf8(&report).ok()?)?
            .into_iter()
            .map(|path| (path, true))
            .collect()
    };
    let mut stamp = Vec::new();
    for (path, present) in deps {
        if !path.starts_with(scratch) {
            let content = if present {
                Some(*hash_file(&path)?.as_bytes())
            } else {
                if !fs::metadata(&path).is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound) {
                    return None;
                }
                None
            };
            stamp.push(Dependency { path, content });
        }
    }
    if stamp.is_empty() {
        return None;
    }
    let mut wire = serde_json::to_vec(&stamp).ok()?;
    wire.push(b'\n');
    wire.extend(fs::read(output).ok()?);
    cache::write(path, &wire);
    Some(())
}

// Read the first Make rule. GCC and the ELF linker use continuation
// lines and escape whitespace in dependency paths.
fn dependency_paths(text: &str) -> Option<BTreeSet<PathBuf>> {
    let (_, input) = text.split_once(": ")?;
    let mut chars = input.chars().peekable();
    let mut paths = BTreeSet::new();
    let mut word = String::new();
    while let Some(ch) = chars.next() {
        match ch {
            '\\' => match chars.next()? {
                '\n' => {}
                ch => word.push(ch),
            },
            '$' if chars.next_if_eq(&'$').is_some() => word.push('$'),
            ch if ch.is_ascii_whitespace() => {
                if !word.is_empty() {
                    paths.insert(PathBuf::from(std::mem::take(&mut word)));
                }
                if ch == '\n' {
                    break;
                }
            }
            ch => word.push(ch),
        }
    }
    if !word.is_empty() {
        paths.insert(PathBuf::from(word));
    }
    Some(paths)
}

// ld64 emits an opcode followed by a NUL-terminated string. A file it
// searched for and did not find must still be absent when reusing the link.
fn apple_dependencies(mut bytes: &[u8]) -> Option<Vec<(PathBuf, bool)>> {
    let mut deps = Vec::new();
    let mut version = false;
    while let Some((&kind, rest)) = bytes.split_first() {
        let end = rest.iter().position(|&b| b == 0)?;
        let field = std::str::from_utf8(&rest[..end]).ok()?;
        if field.is_empty() {
            return None;
        }
        match kind {
            0 if !version && deps.is_empty() => version = true,
            0x10 | 0x11 if version => deps.push((PathBuf::from(field), kind == 0x10)),
            0x40 if version => {}
            _ => return None,
        }
        bytes = &rest[end + 1..];
    }
    version.then_some(deps)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn apple_inputs_include_negative_lookups() {
        let deps = apple_dependencies(b"\0ld64\0\x10/a b.o\0\x11/missing\0\x40/out\0").unwrap();
        assert_eq!(
            deps,
            vec![("/a b.o".into(), true), ("/missing".into(), false)]
        );
        assert!(apple_dependencies(b"\0ld64\0\x10bad").is_none());
        assert!(apple_dependencies(b"\0ld64\0\x20unknown\0").is_none());
    }
}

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
    context: std::sync::OnceLock<Option<blake3::Hash>>,
    optimize: bool,
    /// Linker arguments for the native libraries that the packages name.
    libraries: &'a [String],
}

#[derive(Serialize, Deserialize)]
struct Dependency {
    path: PathBuf,
    content: [u8; 32],
}

#[derive(Serialize, Deserialize)]
struct Runner {
    revision: [u8; 32],
    artifact: [u8; 32],
    tests: Vec<usize>,
}

impl TestArtifacts<'_> {
    pub fn new<'a>(
        cache: Option<&'a TargetCache>,
        optimize: bool,
        libraries: &'a [String],
    ) -> TestArtifacts<'a> {
        let cc = std::env::var_os("CC").unwrap_or_else(|| "cc".into());
        TestArtifacts {
            cc,
            cache,
            context: Default::default(),
            optimize,
            libraries,
        }
    }

    pub fn compile(
        &self,
        name: &str,
        source: &str,
        scratch: &Scratch,
        timings: &mut Timings,
    ) -> Result<PathBuf> {
        let source_path = scratch.write(&format!("{name}.c"), source)?;
        let object = format!("{name}.o");
        let optimize = if self.optimize { "-O2" } else { "-O0" };
        let key = self.key(name, |hash| {
            hash.update(source.as_bytes());
            Some(())
        });
        self.build(
            name,
            &object,
            self.path(key),
            scratch,
            timings,
            |command, path, deps| {
                command.args(proverb_backend_c::COMPILER_FLAGS);
                command.args([optimize, "-c"]);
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
        let key = self.key("test-executable", |hash| {
            for object in objects {
                hash.update(hash_file(object)?.as_bytes());
            }
            encode(hash, &self.libraries);
            Some(())
        });
        let path = self.path(key);
        let executable = self.build(
            "test-link",
            runner_name(),
            path.clone(),
            scratch,
            timings,
            |command, path, deps| {
                if let Some(deps) = deps {
                    let mut flag = OsString::from("--dependency-file=");
                    flag.push(deps);
                    command.arg("-Xlinker").arg(flag);
                }
                command
                    .args(objects)
                    .arg("-o")
                    .arg(path)
                    .args(self.libraries);
            },
        )?;
        if let (Some(cache), Some(revision), Some(key), Some(path)) =
            (self.cache, self.runner_revision(source), key, path)
            && path.is_file()
        {
            cache.write(
                "test-runner.json",
                &Runner {
                    revision,
                    artifact: *key.as_bytes(),
                    tests: tests.to_vec(),
                },
            );
        }
        Ok(executable)
    }

    pub fn probed_toolchain(&self) -> bool {
        self.context.get().is_some()
    }

    pub fn reuse_runner(
        &self,
        source: Option<[u8; 32]>,
        tests: &[usize],
        scratch: &Scratch,
        timings: &mut Timings,
    ) -> Result<Option<(PathBuf, Vec<usize>)>> {
        let Some(cache) = self.cache else {
            return Ok(None);
        };
        // Do not hash the host tools on a Jitter-only path. The receipt
        // is a candidate only. Validate every input before restoring it.
        let runner: Option<Runner> = cache.read("test-runner.json");
        if let Some(runner) = runner
            && let Some(revision) = self.runner_revision(source)
            && runner.revision == revision
            && tests
                .iter()
                .all(|id| runner.tests.binary_search(id).is_ok())
        {
            let key = blake3::Hash::from(runner.artifact);
            let cached = timings.measure("test-artifact-read", || read(&cache.test_artifact(key)));
            if let Some(bytes) = cached {
                let executable = restore(scratch, runner_name(), &bytes, true)?;
                timings.reuse("test-executable", 1, 0);
                return Ok(Some((executable, runner.tests)));
            }
        }
        Ok(None)
    }

    fn runner_revision(&self, source: Option<[u8; 32]>) -> Option<[u8; 32]> {
        self.key("test-runner", |hash| {
            hash.update(&source?);
            encode(hash, &self.libraries);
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
        self.cache?;
        let context = self.context.get_or_init(|| compiler_context(&self.cc));
        hash.update(context.as_ref()?.as_bytes());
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
            let cached = timings.measure("test-artifact-read", || read(cache_path));
            if let Some(bytes) = cached {
                restore(scratch, name, &bytes, stage == "test-link")?;
                timings.reuse(stage, 1, 0);
                return Ok(output);
            }
        }
        let deps = scratch.path.join(format!("{name}.d"));
        let run = |deps| {
            let mut command = Command::new(&self.cc);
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

fn compiler_context(cc: &OsStr) -> Option<blake3::Hash> {
    if !cfg!(target_os = "linux") {
        return None;
    }
    let paths = std::env::var_os("PATH")?;
    let find = |name: &OsStr| {
        let path = Path::new(name);
        if path.components().count() > 1 {
            fs::canonicalize(path).ok()
        } else {
            std::env::split_paths(&paths)
                .map(|dir| dir.join(path))
                .find(|path| path.is_file())
                .and_then(|path| fs::canonicalize(path).ok())
        }
    };
    let mut hash = blake3::Hasher::new();
    encode(
        &mut hash,
        &std::env::current_dir().ok()?.as_os_str().as_encoded_bytes(),
    );
    for tool in [cc, OsStr::new("as"), OsStr::new("ld")] {
        let path = find(tool)?;
        encode(&mut hash, &path.as_os_str().as_encoded_bytes());
        hash.update(hash_file(&path)?.as_bytes());
    }
    for (key, value) in std::env::vars_os().collect::<std::collections::BTreeMap<_, _>>() {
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
        if hash_file(&dep.path)?.as_bytes() != &dep.content {
            return None;
        }
    }
    Some(wire[header_end + 1..].to_vec())
}

fn publish(path: &Path, output: &Path, depfile: &Path, scratch: &Path) -> Option<()> {
    let deps = dependency_paths(&fs::read_to_string(depfile).ok()?)?;
    let mut stamp = Vec::new();
    for path in deps {
        if !path.starts_with(scratch) {
            stamp.push(Dependency {
                content: *hash_file(&path)?.as_bytes(),
                path,
            });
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

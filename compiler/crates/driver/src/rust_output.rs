//! Cargo packaging for a verified Proverb library. No native code is linked.
mod publish;

use crate::{
    build::{backend_error, tool},
    build_options::Options,
    manifest::rust_toolchain::{self, VERSION},
    pipeline::{Failure, PackageInput, Result},
    timings::Timings,
};
use proverb_resolve::{Resolved, organization::Rows};
use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::Arc,
};

pub struct Library {
    folder: PathBuf,
    root: PathBuf,
    name: String,
    version: String,
}

pub struct Source {
    library: Library,
    source: Rows,
    tests: BTreeSet<String>,
    resolved: Arc<Resolved>,
    trees: std::result::Result<Vec<proverb_typed::TypedDecl>, String>,
}

fn unsupported(why: impl std::fmt::Display) -> Failure {
    let mut error = backend_error(format!("cannot print this library as Rust: {why}"));
    error.help =
        "Select a standalone library with plain functions and Copy records, or use --emit c."
            .into();
    error
}

impl Library {
    pub fn select(package: Option<&PackageInput<'_>>) -> Result<Self> {
        let p = package.ok_or_else(|| unsupported("expected a library with Proverb.toml"))?;
        let target = &p.graph.units[p.root];
        if !target.library
            || target
                .manifest
                .file_name()
                .is_none_or(|s| s != "Proverb.toml")
        {
            return Err(unsupported(
                "only library targets in Proverb.toml are supported",
            ));
        }
        if p.graph.reachable(p.root).units.len() != 1
            || !target.native.is_empty()
            || !target.rust.is_empty()
        {
            return Err(unsupported(
                "package, native and Rust dependencies are not supported yet",
            ));
        }
        if target
            .root
            .components()
            .any(|s| !matches!(s, std::path::Component::Normal(_)))
            || !target
                .name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            || target.name == "target"
        {
            return Err(unsupported("unsupported target name or library path"));
        }
        Ok(Self {
            folder: target.manifest.parent().unwrap().to_owned(),
            root: target.root.clone(),
            name: target.name.clone(),
            version: p
                .resolution
                .version(&target.manifest)
                .unwrap_or("0.0.0")
                .to_owned(),
        })
    }

    /// Keep the very snapshot elaboration consumes. No second resolution,
    /// source read or standard-library export is needed.
    pub fn capture(
        self,
        resolved: &Arc<Resolved>,
        checked: &proverb_types::Checked,
        source: Rows,
        tests: &crate::testing::TestList,
    ) -> Source {
        // Use the same identities as test discovery. A rewritten attribute
        // need not have the same spelling as in the physical file.
        let bridges: BTreeSet<_> = tests.iter().map(|test| test.path.as_str()).collect();
        let tests = tests
            .iter()
            .map(|test| format!("{}::{}", self.name, test.name))
            .collect();
        let trees = proverb_types::typed_out::emit_all(resolved, checked)
            .into_iter()
            .map(|(_, tree)| tree.map_err(|e| e.what))
            .filter(|tree| {
                !tree
                    .as_ref()
                    .is_ok_and(|d| bridges.contains(d.path_of(d.path)))
            })
            .collect();
        Source {
            tests,
            library: self,
            source,
            resolved: resolved.clone(),
            trees,
        }
    }
}

fn write(
    root: &Path,
    relative: &Path,
    contents: impl AsRef<[u8]>,
    files: &mut Vec<PathBuf>,
) -> Result<()> {
    let path = root.join(relative);
    fs::create_dir_all(path.parent().unwrap())
        .and_then(|_| fs::write(&path, contents))
        .map_err(|e| Failure::io(&path, e))?;
    files.push(relative.to_owned());
    Ok(())
}

const WORKSPACE: &str = r#"[workspace]
resolver = "3"

[profile.dev]
panic = "abort"
overflow-checks = true

[profile.release]
panic = "abort"
overflow-checks = true
"#;

impl Source {
    pub fn emit(
        &self,
        options: &Options,
        timings: &mut Timings,
        output: &Path,
        verified: &proverb_codegen::VerifiedProgram,
    ) -> Result<()> {
        let Library {
            root,
            folder,
            name,
            version,
        } = &self.library;
        let trees = self.trees.as_ref().map_err(unsupported)?;
        // Plan the whole C surface first. The source printer needs to
        // know which nested modules the root adapter must be able to name.
        let adapters = if cfg!(target_pointer_width = "64")
            && proverb_codegen::c_call::Convention::host().is_some()
        {
            proverb_backend_rust::adapters(
                trees,
                verified.exported_functions().map(|(_, name)| name),
            )
        } else {
            Err("no CPU control adapter for this host".into())
        };
        let mut printed = timings
            .measure("emit-rust", || {
                proverb_backend_rust::emit(
                    &self.resolved,
                    &self.source,
                    trees,
                    &self.tests,
                    folder,
                    root,
                    adapters.as_ref().ok(),
                )
            })
            .map_err(unsupported)?;
        let lib = root.with_extension("rs");
        if !printed.files.contains_key(&lib) {
            return Err(unsupported("could not locate the selected library root"));
        }
        let adapter = proverb_backend_rust::helper_name(&self.resolved, "proverb_c_api");
        let archive_library = adapters.is_ok().then_some("std");
        let features = if adapters.is_ok() {
            let root_text = printed.files.get_mut(&lib).unwrap();
            // A final staticlib needs a panic handler. The ordinary Rust
            // library must still be usable without the standard library.
            root_text.push_str("\n#[cfg(feature = \"c-api\")]\nextern crate std;\n");
            root_text.push_str(&format!("\n#[cfg(feature = \"c-api\")]\nmod {adapter};\n"));
            "[features]\nc-api = []\n"
        } else {
            ""
        };
        let Some(lib) = lib.to_str() else {
            return Err(unsupported("library path is not UTF-8"));
        };
        let parent = output
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        fs::create_dir_all(parent).map_err(|e| Failure::io(parent, e))?;
        let scratch = tempfile::Builder::new()
            .prefix(".proverb-rust-")
            .tempdir_in(parent)
            .map_err(|e| Failure::io(parent, e))?;
        let scratch = scratch
            .path()
            .canonicalize()
            .map_err(|e| Failure::io(parent, e))?;
        let stage = scratch.join("workspace");
        let mut files = Vec::new();
        let member = Path::new(name);
        let manifest = WORKSPACE.replace(
            "[workspace]",
            &format!("[workspace]\nmembers = [\"{name}\"]"),
        );
        write(&stage, Path::new("Cargo.toml"), manifest, &mut files)?;
        let manifest = format!(
            r#"[package]
name = "{name}"
version = "{version}"
edition = "2024"
rust-version = "{VERSION}"
build = false
autobins = false
autoexamples = false
autotests = false
autobenches = false

{features}
[lib]
doctest = false
path = {path}
"#,
            path = toml::Value::String(lib.into())
        );
        write(&stage, &member.join("Cargo.toml"), manifest, &mut files)?;
        for (path, bytes) in printed.files {
            write(&stage, &member.join(path), bytes, &mut files)?;
        }
        let c_api = match adapters {
            Ok(entries) => {
                let path = member.join(root.with_file_name(format!("{adapter}.rs")));
                if files.contains(&path) {
                    return Err(unsupported(format!(
                        "a file already uses the adapter name `{adapter}`"
                    )));
                }
                write(&stage, &path, entries.code, &mut files)?;
                let header = proverb_backend_c::header_prepared(verified.interface())
                    .map_err(backend_error)?;
                write(&stage, &member.join("api.h"), header, &mut files)?;
                "c-api available with api.h".to_owned()
            }
            Err(why) => format!("c-api unavailable: {why}"),
        };
        let report = serde_json::json!({"package":name,"library":"core","notes":printed.notes,"c_api":c_api,"c_archive_library":archive_library});
        write(
            &stage,
            Path::new("report.json"),
            serde_json::to_vec_pretty(&report).unwrap(),
            &mut files,
        )?;
        let tools = rust_toolchain::for_output(folder, options.platform.triple(), options.offline)?;
        let bin = tools.join("bin");
        // Do not take formatting options from the output's parent.
        fs::write(
            scratch.join("rustfmt.toml"),
            "reorder_imports = false\nreorder_modules = false\n",
        )
        .map_err(|e| Failure::io(&scratch, e))?;
        timings.measure("rustfmt", || {
            let mut fmt = Command::new(bin.join("rustfmt"));
            fmt.current_dir(&stage)
                .args(["--edition", "2024"])
                .arg(member.join(lib));
            tool(&mut fmt, "rustfmt")
        })?;
        timings.measure("rust-check", || -> Result<()> {
            let cargo = || {
                let mut command = Command::new(bin.join("cargo"));
                command
                    .current_dir(&stage)
                    .env("RUSTC", bin.join("rustc"))
                    .env("CARGO_TARGET_DIR", scratch.join("target"))
                    .env("CARGO_INCREMENTAL", "0");
                command
            };
            tool(
                cargo().args(["generate-lockfile", "--offline"]),
                "Cargo lock generation",
            )?;
            let check = ["check", "--offline", "--workspace", "--locked"];
            tool(cargo().args(check), "cargo check on generated Rust")?;
            if archive_library.is_some() {
                tool(
                    cargo().args(check).args(["--features", "c-api"]),
                    "cargo check on generated Rust with c-api",
                )?;
            }
            Ok(())
        })?;
        files.push("Cargo.lock".into());
        timings.measure("rust-publish", || publish::publish(&stage, output, &files))
    }
}

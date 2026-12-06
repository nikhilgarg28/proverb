use serde_json::{Value, json};
use std::{
    fs,
    path::PathBuf,
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

struct Workspace(PathBuf);
impl Workspace {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let p = std::env::temp_dir().join(format!(
            "proverb-cli-test-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&p).unwrap();
        Self(p)
    }
    fn write(&self, name: &str, contents: impl AsRef<[u8]>) {
        fs::write(self.0.join(name), contents).unwrap();
    }
    fn run(&self, args: &[&str]) -> Output {
        self.command(args).output().unwrap()
    }
    fn command(&self, args: &[&str]) -> Command {
        let mut c = Command::new(env!("CARGO_BIN_EXE_proverb"));
        c.current_dir(&self.0).args(args);
        c
    }
}
impl Drop for Workspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn success(out: Output) -> Output {
    assert!(
        out.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    out
}
fn text(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn pinned_toolchains_use_the_owning_workspace_and_check_the_running_compiler() {
    let w = Workspace::new();
    fs::create_dir_all(w.0.join("app/src")).unwrap();
    w.write("Proverb.toml", "[workspace]\nmembers = [\"app\"]\n");
    w.write("app/Proverb.toml", "[package]\nname = \"app\"\n");
    w.write("app/Proverb.toolchain.toml", "version = 9\n");
    w.write("app/src/main.prvb", "fn main() {}");
    let args = [
        "build",
        "app",
        "--toolchain",
        "release",
        "--emit",
        "c",
        "-o",
        "app.c",
    ];
    let pin = "Proverb.toolchain.toml";
    let record = |compiler: &str, image: &str| {
        format!(
            "version = 1\n[toolchains.release]\ntarget = \"linux/amd64\"\nbackend = \"c\"\n\
             compiler-sha256 = \"{compiler}\"\nimage = \"{image}\"\n"
        )
    };
    let image = format!("docker.io/library/gcc@sha256:{}", "1".repeat(64));
    let wrong = format!("sha256:{}", "0".repeat(64));
    let compiler =
        proverb_package::sha256_reader(fs::File::open(env!("CARGO_BIN_EXE_proverb")).unwrap())
            .unwrap();

    w.write(pin, "version = 2\n");
    let error = w.run(&args);
    assert!(!error.status.success());
    assert!(text(&error).contains("unsupported toolchain file version 2"));
    w.write(pin, record(&compiler, "docker.io/library/gcc:latest"));
    let error = w.run(&args);
    assert!(!error.status.success());
    assert!(text(&error).contains("needs an image pinned by a SHA-256 digest"));
    w.write(pin, record(&wrong, &image));
    let error = w.run(&args);
    assert!(!error.status.success());
    assert!(text(&error).contains("running Proverb does not match toolchain `release`"));
    assert!(!w.0.join("app.c").exists());
    assert!(!w.0.join("Proverb.lock").exists());

    let pinned = record(&compiler, &image);
    w.write(pin, &pinned);
    success(w.run(&args));
    assert!(w.0.join("app.c").is_file());
    let error = w.run(&[
        "build",
        "app",
        "--toolchain",
        "release",
        "--emit",
        "c",
        "-o",
        pin,
    ]);
    assert!(!error.status.success());
    assert!(text(&error).contains("would overwrite an input"));
    assert_eq!(fs::read_to_string(w.0.join(pin)).unwrap(), pinned);
}

fn backends() -> Vec<&'static str> {
    if cfg!(all(target_arch = "x86_64", target_os = "linux")) {
        vec!["c", "cranelift", "llvm"]
    } else {
        vec!["c"]
    }
}
fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

#[test]
fn float_abi_limitation_is_reported_at_the_declaration() {
    let w = Workspace::new();
    for (source, label) in [
        (
            "#[derive(Copy)] pub extern struct P { pub x: f32 }\n\
             pub extern fn first(p: P) -> u32 { 0 }",
            "this field uses a float in an extern layout",
        ),
        (
            "#[derive(Copy)] extern struct Inner { x: f64 }\n\
             #[derive(Copy)] pub extern struct Outer { inner: Inner }\n\
             pub extern fn first(p: Outer) -> u32 { 0 }",
            "this field uses a float in an extern layout",
        ),
        (
            "#[derive(Copy)] extern struct Unused { x: f32 }",
            "this field uses a float in an extern layout",
        ),
        (
            "pub extern type Float = f32;",
            "this extern alias names a float",
        ),
    ] {
        w.write("main.prvb", source);
        let out = w.run(&["check", "main.prvb"]);
        let stderr = text(&out);
        assert!(!out.status.success(), "{source}");
        assert_eq!(stderr.matches("error[").count(), 1, "{stderr}");
        assert!(
            stderr.contains("error[P0300]: the compiler cannot translate the floating-point C ABI")
                && stderr.contains(label),
            "{stderr}"
        );
    }
    w.write(
        "main.prvb",
        "#[derive(Copy)] pub extern struct P { pub x: u32 }\n\
         pub extern fn first(p: P) -> u32 { p.x }\n\
         #[derive(Copy)] struct Internal { x: f32 }\n\
         fn bits(x: Internal) -> u32 { x.x.to_bits() }",
    );
    success(w.run(&["check", "main.prvb"]));
}

#[test]
fn checked_lending_builds_report_the_three_admitted_assumptions() {
    let w = Workspace::new();
    let source = "fn main() -> u32 { let n = 42u32; using r = n.lend(); r.get() }";
    w.write("main.prvb", source);
    for profile in ["dev", "release"] {
        success(w.run(&[
            "build",
            ".",
            "--loose",
            "--profile",
            profile,
            "--backend",
            "c",
            "--trust-report",
            "assumptions.json",
            "-o",
            "program",
        ]));
        let report: Value =
            serde_json::from_slice(&fs::read(w.0.join("assumptions.json")).unwrap()).unwrap();
        let entries = report["assumptions"].as_array().unwrap();
        assert_eq!(entries.len(), 3, "{report}");
        for role in ["ReadSharedRef", "BeginSharedLifetime", "EndSharedLifetime"] {
            assert!(
                entries.iter().any(|f| f["intrinsic"] == role
                    && f["trusted"].as_str().is_some_and(|why| !why.is_empty())),
                "{report}"
            );
        }
        assert_eq!(
            Command::new(w.0.join("program")).status().unwrap().code(),
            Some(42)
        );
    }
    let collision = w.run(&["check", ".", "--loose", "--trust-report", "main.prvb"]);
    assert_eq!(collision.status.code(), Some(1));
    assert!(text(&collision).contains("would overwrite an input"));
    assert_eq!(fs::read_to_string(w.0.join("main.prvb")).unwrap(), source);
}

#[test]
fn replay_preserves_the_empty_enum_used_by_a_diverging_function() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"diverging\"\n");
    w.write(
        "src/main.prvb",
        "mod seed; fn stop() -> ! { loop {} } fn main() -> u32 { seed::value() }",
    );
    for n in [41, 42] {
        w.write(
            "src/seed.prvb",
            format!("pub fn value() -> u32 {{ {n}u32 }}"),
        );
        let run = w.run(&["run", "--backend", "cranelift", "--timings"]);
        assert_eq!(run.status.code(), Some(n), "{}", text(&run));
        if n == 42 {
            assert!(reuse_counts(&run, "lowered-body").0 > 0, "{}", text(&run));
        }
    }
}

#[test]
fn warm_lending_build_preserves_borrows_after_a_callee_body_edit() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"lender\"\n");
    w.write(
        "src/main.prvb",
        "mod seed; fn main() -> u32 { let n = seed::value(); using r = n.lend(); r.get() }",
    );
    let args = ["run", "--backend", "c", "--timings"];
    w.write("src/seed.prvb", "pub fn value() -> u32 { 42u32 }");
    let first = w.run(&args);
    assert_eq!(first.status.code(), Some(42), "{}", text(&first));
    w.write("src/seed.prvb", "pub fn value() -> u32 { 43u32 }");
    let edited = w.run(&args);
    assert_eq!(edited.status.code(), Some(43), "{}", text(&edited));
    assert_eq!(
        reuse_counts(&edited, "typed-body").1,
        1,
        "{}",
        text(&edited)
    );
}

#[test]
fn build_run_statuses_profiles_and_stage_timings() {
    let w = Workspace::new();
    for backend in backends() {
        for profile in ["dev", "release"] {
            for (result, code) in [
                ("", 0),
                ("-> u32 { 263u32 }", 7),
                ("-> u32 { 4294967295u32 }", 255),
            ] {
                w.write(
                    "main.prvb",
                    if result.is_empty() {
                        "fn main() {}".into()
                    } else {
                        format!("fn main() {result}")
                    },
                );
                success(w.run(&[
                    "build",
                    "main.prvb",
                    "--backend",
                    backend,
                    "--profile",
                    profile,
                    "-o",
                    "app",
                    "--timings-json",
                    "time.json",
                    "--timings",
                    "--threads=2",
                ]));
                assert_eq!(
                    Command::new(w.0.join("app")).status().unwrap().code(),
                    Some(code)
                );
                let timing: Value =
                    serde_json::from_slice(&fs::read(w.0.join("time.json")).unwrap()).unwrap();
                assert_eq!(timing["success"], true);
                assert_eq!(timing["backend"], backend);
                assert_eq!(timing["profile"], profile);
                let stages = timing["stages"].as_array().unwrap();
                for name in ["erase", "backend-prepare", "c-compile", "link"] {
                    assert!(stages.iter().any(|s| s["stage"] == name), "{timing}");
                }
                let compile = stages.iter().find(|s| s["stage"] == "c-compile").unwrap()["ms"]
                    .as_f64()
                    .unwrap();
                assert_eq!(compile == 0.0, backend != "c");
                assert!(
                    stages
                        .iter()
                        .map(|s| s["ms"].as_f64().unwrap())
                        .sum::<f64>()
                        <= timing["total_ms"].as_f64().unwrap()
                );
                let run = w.run(&[
                    "run",
                    "main.prvb",
                    "--backend",
                    backend,
                    "--profile",
                    profile,
                ]);
                assert_eq!(run.status.code(), Some(code), "{}", text(&run));
            }
        }
    }
}

#[test]
fn library_artifacts_and_check_need_no_executable_entry() {
    let w = Workspace::new();
    w.write("main.prvb", "pub extern fn answer() -> u32 { 42u32 }");
    success(
        w.command(&["check", "main.prvb", "--timings-json", "check.json"])
            .env("CC", "/no/such/compiler")
            .output()
            .unwrap(),
    );
    let t: Value = serde_json::from_slice(&fs::read(w.0.join("check.json")).unwrap()).unwrap();
    assert!(t["emit"].is_null());
    assert!(t["artifact"].is_null());
    assert!(!w.0.join("target").exists());
    for artifact in ["c", "header"] {
        success(
            w.command(&["build", "main.prvb", "--emit", artifact, "-o", artifact])
                .env("CC", "/no/such/compiler")
                .output()
                .unwrap(),
        );
    }
    let header = fs::read_to_string(w.0.join("header")).unwrap();
    assert!(header.contains("answer"));
    let source = fs::read_to_string(w.0.join("c")).unwrap();
    assert!(!source.contains("int main("));
    for backend in backends() {
        success(w.run(&[
            "build",
            "main.prvb",
            "--backend",
            backend,
            "--emit=obj",
            "-o",
            "lib.o",
        ]));
        w.write(
            "caller.c",
            "#include \"header\"\nint main(void) { return answer() != 42; }\n",
        );
        success(
            Command::new("cc")
                .current_dir(&w.0)
                .args(["caller.c", "lib.o", "-o", "caller"])
                .output()
                .unwrap(),
        );
        assert!(Command::new(w.0.join("caller")).status().unwrap().success());
    }
    if backends().contains(&"cranelift") {
        success(
            w.command(&[
                "build",
                "main.prvb",
                "--emit=obj",
                "--backend=cranelift",
                "-o",
                "native.o",
            ])
            .env("CC", "/no/such/compiler")
            .output()
            .unwrap(),
        );
        success(w.run(&["build", "main.prvb", "--emit=clif", "-o", "code.clif"]));
        assert!(
            fs::read_to_string(w.0.join("code.clif"))
                .unwrap()
                .contains("function")
        );
    }
    let out = w.run(&["check", "--executable", "main.prvb"]);
    assert!(!out.status.success());
    assert!(text(&out).contains("P0902"));
}

#[test]
fn source_entry_rejects_obligations_and_unsupported_results() {
    let w = Workspace::new();
    for source in [
        "fn main() needs(@(true)) {}",
        "fn main() needs(..) {}",
        "fn main() gives(..) {}",
        "fn main(x: u32) {}",
        "fn main<T>() {}",
        "fn main() -> bool { true }",
        "fn main() -> i32 { 0i32 }",
        "extern fn main() {}",
    ] {
        w.write("main.prvb", source);
        let out = w.run(&["check", "--executable", "--json", "main.prvb"]);
        assert!(!out.status.success(), "{source}");
        let d: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(d["code"], "P0902", "{source}: {d}");
    }
    w.write("main.prvb", "fn main() gives(@(true)) {}");
    success(w.run(&["check", "--executable", "main.prvb"]));
}

#[test]
fn rendered_entry_error_in_core_and_source() {
    let w = Workspace::new();
    w.write(
        "program.json",
        r#"{"structs":[],"enums":[],"perms":[],"fns":[]}"#,
    );
    let out = w.run(&["check", "--core", "--executable", "program.json"]);
    assert_eq!(
        text(&out),
        "error[P0902]: an executable needs a defined main function at the package root\n  --> program.json\nhelp: Use a defined, ordinary main returning unit or u32, with no arguments or caller obligations.\n"
    );
    let out = w.run(&["check", "--core", "--executable", "--json", "program.json"]);
    let d: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(
        d,
        json!({"code":"P0902","file":"program.json","message":"an executable needs a defined main function at the package root","help":"Use a defined, ordinary main returning unit or u32, with no arguments or caller obligations."})
    );
    w.write("main.prvb", "fn main() needs(@(true)) {}\n");
    let out = w.run(&["check", "--executable", "main.prvb"]);
    assert!(text(&out).contains("main.prvb:1:11"), "{}", text(&out));
    assert!(text(&out).contains("executable main must have no logical requirements"));
}

#[test]
fn outputs_cannot_replace_inputs_or_each_other_even_on_failure() {
    let w = Workspace::new();
    let source = "fn main() {}";
    w.write("main.prvb", source);
    let expected = "error[P0903]: output main.prvb would overwrite an input\n  --> main.prvb\nhelp: Choose a different output path.\n";
    let out = w.run(&["build", "main.prvb", "-o", "main.prvb"]);
    assert_eq!(text(&out), expected);
    let out = w.run(&["build", "main.prvb", "-o", "main.prvb", "--json"]);
    assert_eq!(
        serde_json::from_slice::<Value>(&out.stdout).unwrap(),
        json!({"code":"P0903","file":"main.prvb","message":"output main.prvb would overwrite an input","help":"Choose a different output path."})
    );
    let out = w.run(&["build", "main.prvb", "--timings-json", "main.prvb"]);
    assert!(!out.status.success());
    assert_eq!(fs::read_to_string(w.0.join("main.prvb")).unwrap(), source);
    w.write("app", "old executable");
    let out = w.run(&["build", "main.prvb", "-o", "app", "--timings-json", "./app"]);
    assert!(!out.status.success());
    assert_eq!(
        fs::read_to_string(w.0.join("app")).unwrap(),
        "old executable"
    );
    fs::create_dir(w.0.join("package")).unwrap();
    w.write("package/main.prvb", "fn broken(");
    let out = w.run(&[
        "check",
        "--loose",
        "package",
        "--timings-json",
        "package/main.prvb",
    ]);
    assert!(!out.status.success());
    assert_eq!(
        fs::read_to_string(w.0.join("package/main.prvb")).unwrap(),
        "fn broken("
    );
    w.write("package/bad.prvb", [0xff]);
    let out = w.run(&[
        "check",
        "--loose",
        "package",
        "--timings-json",
        "package/main.prvb",
    ]);
    assert!(!out.status.success());
    assert_eq!(
        fs::read_to_string(w.0.join("package/main.prvb")).unwrap(),
        "fn broken("
    );
}

#[cfg(unix)]
#[test]
fn tool_failure_keeps_previous_artifact_and_records_failed_stage() {
    use std::os::unix::fs::PermissionsExt;
    let w = Workspace::new();
    w.write("main.prvb", "fn main() {}");
    w.write("app", "previous");
    w.write(
        "fake-cc",
        "#!/bin/sh\necho deliberate compiler failure >&2\nexit 19\n",
    );
    fs::set_permissions(w.0.join("fake-cc"), fs::Permissions::from_mode(0o755)).unwrap();
    for backend in backends() {
        let out = w
            .command(&[
                "build",
                "main.prvb",
                "--backend",
                backend,
                "-o",
                "app",
                "--timings-json",
                "failed.json",
            ])
            .env("CC", w.0.join("fake-cc"))
            .output()
            .unwrap();
        assert!(!out.status.success());
        assert!(text(&out).contains("P0903"));
        assert!(text(&out).contains("deliberate compiler failure"));
        assert!(text(&out).contains("Build artifacts retained"));
        assert_eq!(fs::read_to_string(w.0.join("app")).unwrap(), "previous");
        let t: Value = serde_json::from_slice(&fs::read(w.0.join("failed.json")).unwrap()).unwrap();
        assert_eq!(t["success"], false);
        assert!(t["stages"].as_array().unwrap().iter().any(|s| s["stage"]
            == if backend == "c" { "c-compile" } else { "link" }
            && s["ms"].as_f64().unwrap() > 0.0));
    }
}

#[cfg(unix)]
#[test]
fn abort_and_overflow_remain_failures_in_every_profile() {
    let w = Workspace::new();
    // This fixture is accepted by the Lean checker and aborts at runtime.
    let fixture = root().join("litmus-core/multiplication-overflow-aborts.accept.json");
    for backend in backends() {
        for profile in ["dev", "release"] {
            let out = w.run(&[
                "run",
                "--core",
                fixture.to_str().unwrap(),
                "--backend",
                backend,
                "--profile",
                profile,
            ]);
            assert_eq!(out.status.code(), Some(134), "{}", text(&out));
            assert!(text(&out).contains("overflow"), "{}", text(&out));
        }
    }
}

#[test]
fn package_discovery_is_distinct_from_explicit_loose_and_core_inputs() {
    let w = Workspace::new();
    w.write("main.prvb", "fn main() -> u32 { 7u32 }");
    let no_manifest = w.run(&["check"]);
    assert!(!no_manifest.status.success() && text(&no_manifest).contains("no Proverb.toml found"));
    success(w.run(&["check", "--loose", "."]));
    for backend in backends() {
        success(w.run(&["build", "--loose", "--backend", backend]));
        assert_eq!(
            Command::new(w.0.join("target/dev/app"))
                .status()
                .unwrap()
                .code(),
            Some(7)
        );
        let implicit = w.run(&["run", "--loose", "--backend", backend]);
        let explicit = w.run(&["run", "main.prvb", "--backend", backend]);
        assert_eq!(implicit.status.code(), Some(7), "{}", text(&implicit));
        assert_eq!(implicit.status.code(), explicit.status.code());
    }
    for command in ["build", "check", "run"] {
        let out = w.run(&[command, "--core"]);
        assert_eq!(out.status.code(), Some(2));
        assert!(text(&out).starts_with("error: --core requires an explicit JSON file path\n"));
    }
    // An empty child directory has no manifest to discover.
    fs::create_dir(w.0.join("child")).unwrap();
    let out = w
        .command(&["check", "--executable"])
        .current_dir(w.0.join("child"))
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(
        text(&out).contains("no Proverb.toml found"),
        "{}",
        text(&out)
    );
}

#[test]
fn help_and_invalid_options() {
    let w = Workspace::new();
    for command in ["build", "check", "run"] {
        success(w.run(&[command, "--help"]));
    }
    success(w.run(&["--help"]));
    success(w.run(&["--version"]));
    for args in [
        vec!["build", "x", "--profile=fast"],
        vec!["build", "x", "--emit=native"],
        vec!["build", "x", "--backend=c", "--emit=clif"],
        vec!["run", "x", "--emit=obj"],
        vec!["run", "x", "--", "argument"],
        vec!["build", "x", "--threads=bad"],
    ] {
        assert_eq!(w.run(&args).status.code(), Some(2), "{args:?}");
    }
}

#[test]
fn cli_diagnostic_pages_are_executable_examples() {
    let w = Workspace::new();
    for page in ["P0902", "P0903", "P0904", "P0905"] {
        success(w.run(&["explain", page]));
        let text = fs::read_to_string(root().join(format!("diagnostics/{page}.md"))).unwrap();
        let mut examples = 0;
        for rest in text.split("```cli ").skip(1) {
            let (kind, rest) = rest.split_once('\n').unwrap();
            let code = rest.split_once("```").unwrap().0;
            let example: Value = serde_json::from_str(code).unwrap();
            if let Some(files) = example["files"].as_object() {
                for (name, contents) in files {
                    let path = w.0.join(name);
                    fs::create_dir_all(path.parent().unwrap()).unwrap();
                    w.write(name, contents.as_str().unwrap());
                }
            } else {
                w.write("main.prvb", example["source"].as_str().unwrap());
            }
            let mut args: Vec<&str> = example["args"]
                .as_array()
                .unwrap()
                .iter()
                .map(|v| v.as_str().unwrap())
                .collect();
            let testing = args.first() == Some(&"test");
            if !testing {
                args.push("--json");
            }
            let out = w.run(&args);
            if kind == "check" {
                success(out);
            } else {
                assert_eq!(kind, format!("reject {page}"));
                assert!(!out.status.success());
                if testing {
                    assert!(
                        String::from_utf8_lossy(&out.stderr).contains(&format!("error[{page}]"))
                    );
                } else {
                    let d: Value = serde_json::from_slice(&out.stdout).unwrap();
                    assert_eq!(d["code"], page, "{d}");
                }
            }
            examples += 1;
        }
        assert!(examples >= if page == "P0904" { 1 } else { 2 });
    }
}

#[test]
fn revised_integer_and_zero_payload_helpers_build_in_both_backends() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        "\
struct Empty {}\n\
fn zero(e: Empty) -> Empty { e }\n\
fn signed(x: i64) -> i64 { x }\n\
fn unsigned(x: u64) -> u64 { x }\n\
fn main() -> u32 {\n\
    let e = zero(Empty {});\n\
    let x = signed(-9223372036854775808i64);\n\
    let y = unsigned(18446744073709551615u64);\n\
    7u32\n\
}\n",
    );
    for backend in backends() {
        for profile in ["dev", "release"] {
            let run = w.run(&[
                "run",
                "main.prvb",
                "--backend",
                backend,
                "--profile",
                profile,
            ]);
            assert_eq!(run.status.code(), Some(7), "{}", text(&run));
        }
    }
}

#[test]
fn selected_target_reaches_source_checks_and_emitted_artifacts() {
    let w = Workspace::new();
    w.write("wide.prvb", "fn wide() -> usize { 4294967296usize }");
    for stage in ["typecheck", "check", "elab"] {
        let rejected = w.run(&[stage, "wide.prvb", "--pointer-width", "32"]);
        assert!(!rejected.status.success());
        assert!(text(&rejected).contains("P0207"), "{}", text(&rejected));
        success(w.run(&[stage, "wide.prvb", "--pointer-width", "64"]));
    }
    w.write("fixed.prvb", "fn size(x: usize) -> usize { x }");
    success(w.run(&[
        "build",
        "fixed.prvb",
        "--emit",
        "c",
        "--pointer-width",
        "32",
        "--endian",
        "big",
        "-o",
        "fixed.c",
    ]));
    let c = fs::read_to_string(w.0.join("fixed.c")).unwrap();
    assert!(c.contains("CHAR_BIT == 32"));
    assert!(c.contains("__ORDER_BIG_ENDIAN__"));
    let retarget = w.run(&["check", "missing.json", "--core", "--pointer-width", "32"]);
    assert!(!retarget.status.success());
    assert!(text(&retarget).contains("already carries target assumptions"));
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn release_defaults_to_llvm_and_ir_emission_needs_no_c_toolchain() {
    let w = Workspace::new();
    w.write("main.prvb", "pub extern fn answer() -> u32 { 40 + 2 }");
    success(
        w.command(&[
            "b",
            "main.prvb",
            "--profile=release",
            "--emit=obj",
            "--timings-json=time.json",
        ])
        .env("CC", "/no/such/compiler")
        .output()
        .unwrap(),
    );
    let t: Value = serde_json::from_slice(&fs::read(w.0.join("time.json")).unwrap()).unwrap();
    assert_eq!(t["backend"], "llvm");
    for name in [
        "codegen-llvm",
        "llvm-verify",
        "llvm-optimize",
        "llvm-object",
    ] {
        assert!(
            t["stages"]
                .as_array()
                .unwrap()
                .iter()
                .any(|s| s["stage"] == name)
        );
    }
    for profile in ["dev", "release"] {
        success(
            w.command(&[
                "b",
                "main.prvb",
                "--profile",
                profile,
                "--emit=llvm-ir",
                "-o",
                "code.ll",
            ])
            .env("CC", "/no/such/compiler")
            .output()
            .unwrap(),
        );
        let ir = fs::read_to_string(w.0.join("code.ll")).unwrap();
        assert!(ir.contains("define") && ir.contains("@answer("));
        assert!(!ir.contains("@main("));
    }
    assert_eq!(
        w.run(&["b", "main.prvb", "--emit=llvm-ir", "--backend=c"])
            .status
            .code(),
        Some(2)
    );
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn missing_llvm_is_diagnosed_without_replacing_the_previous_artifact() {
    let w = Workspace::new();
    w.write("main.prvb", "fn main() {}");
    w.write("app", "previous");
    let out = w
        .command(&[
            "build",
            "main.prvb",
            "--backend=llvm",
            "-o",
            "app",
            "--json",
        ])
        .env("PROVERB_LLVM_LIBRARY", "/no/such/libLLVM-19.so")
        .output()
        .unwrap();
    assert!(!out.status.success());
    let d: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(d["code"], "P0901");
    assert!(
        d["message"]
            .as_str()
            .unwrap()
            .starts_with("cannot load LLVM 19")
    );
    assert!(
        d["message"]
            .as_str()
            .unwrap()
            .contains("install libLLVM 19 or set PROVERB_LLVM_LIBRARY")
    );
    assert_eq!(fs::read_to_string(w.0.join("app")).unwrap(), "previous");
    // Other backends do not load LLVM at compiler startup.
    success(
        w.command(&["b", "main.prvb", "--backend=cranelift", "--emit=obj"])
            .env("PROVERB_LLVM_LIBRARY", "/no/such/libLLVM-19.so")
            .output()
            .unwrap(),
    );
}

#[test]
fn source_fact_scopes_are_checked_before_every_build_profile() {
    let w = Workspace::new();
    w.write("main.prvb","fn keep(n:u32)->(r:u32) gives(@(r === n)) { n } fn main() { let mut x=7; { x=keep(7); }; prove(x === 7); }");
    for profile in ["dev", "release"] {
        let output = w.run(&["check", "main.prvb", "--profile", profile]);
        assert!(!output.status.success());
        assert!(
            text(&output).contains("error[P0312]: cannot prove `(x === 7)`"),
            "{}",
            text(&output)
        );
        for backend in backends() {
            let output = w.run(&[
                "build",
                "main.prvb",
                "--profile",
                profile,
                "--backend",
                backend,
                "-o",
                "app",
            ]);
            assert!(!output.status.success());
            assert!(
                text(&output).contains("error[P0312]: cannot prove `(x === 7)`"),
                "{}",
                text(&output)
            );
            assert!(!w.0.join("app").exists());
        }
    }
    w.write("main.prvb","fn keep(n:u32)->(r:u32) gives(@(r === n)) { n } fn main() { let x=keep(7); { prove(x === 7); }; prove(x === 7); }");
    success(w.run(&["check", "main.prvb"]));
}

#[test]
fn standard_unreachable_checks_the_call_and_erases_the_proof() {
    let ws = Workspace::new();
    let source = include_str!("../../elab/tests/runtime-false-elimination.prvb");
    ws.write("sample.prvb", source);
    let accepted = success(ws.run(&["elab", "--core", "sample.prvb"]));
    let mut program: Value = serde_json::from_slice(&accepted.stdout).unwrap();
    let functions = program["fns"].as_array_mut().unwrap();
    let library = functions
        .iter()
        .find(|f| f["name"] == "std::ops::unreachable")
        .unwrap();
    assert_eq!(library["body"]["Block"], json!(["EliminateFalse"]));
    assert_eq!(library["params"], json!([]));
    let main = functions.iter_mut().find(|f| f["name"] == "main").unwrap();
    main["body"] = json!({"Block": ["EliminateFalse"]});
    ws.write("forged.json", serde_json::to_vec(&program).unwrap());
    assert!(!ws.run(&["check", "--core", "forged.json"]).status.success());
    ws.write(
        "sample.prvb",
        source.replace("{ 42 }", "{ unreachable(_) }"),
    );
    assert!(!ws.run(&["check", "sample.prvb"]).status.success());
}

#[test]
fn explicit_modules_and_cfg_are_checked_from_manifest_roots() {
    let w = Workspace::new();
    fs::create_dir_all(w.0.join("src/codec")).unwrap();
    w.write(
        "Proverb.toml",
        "[package]\nname = \"demo\"\n[cfg]\nflags = [\"extra\"]\n",
    );
    w.write(
        "src/lib.prvb",
        "mod codec;\n#[cfg(false)] mod absent;\n#[cfg(extra)] mod missing;\n\
         pub fn value() -> u32 { codec::value() }\n\
         struct S { #[cfg(false)] omitted: Missing, value: u32 }\n\
         fn cfg_value() -> bool {\n\
            #[cfg(false)] missing();\n\
            let s = S { #[cfg(false)] omitted: missing(), value: 1u32 };\n\
            cfg!(all(not(extra), true))\n\
         }\n",
    );
    w.write(
        "src/codec.prvb",
        "mod child;\nfn private() -> u32 { 1u32 }\n\
         pub(crate) fn value() -> u32 { child::value() }\n",
    );
    w.write(
        "src/codec/child.prvb",
        "pub(crate) fn value() -> u32 { super::private() }\n",
    );
    w.write("src/undeclared.prvb", "deliberately invalid source!");
    success(w.run(&["check"]));
    success(w.run(&["check", "src/codec"]));
    let missing = w.run(&["check", "--cfg", "extra"]);
    assert!(!missing.status.success() && text(&missing).contains("module `missing` has no source"));
    let undeclared = w.run(&["check", "--cfg", "typo"]);
    assert!(
        !undeclared.status.success() && text(&undeclared).contains("not a declared user option")
    );

    w.write(
        "src/lib.prvb",
        "mod codec;\nfn forbidden() -> u32 { codec::private() }\n",
    );
    let private = w.run(&["check"]);
    assert!(!private.status.success() && text(&private).contains("private"));
}

#[test]
fn local_features_union_before_source_selection() {
    let w = Workspace::new();
    for package in ["app", "helper", "codec"] {
        fs::create_dir_all(w.0.join(package).join("src")).unwrap();
    }
    w.write(
        "app/Proverb.toml",
        r#"[package]
name = "app"
[features]
default = ["unwanted"]
unwanted = []
bundle = ["leaf"]
leaf = ["bundle"]
extra = []
[dependencies]
codec = { path = "../codec", default-features = false, features = ["left"] }
helper = { path = "../helper" }
[target.'cfg(any())'.dependencies]
off = { path = "../codec", features = ["inactive"] }
"#,
    );
    w.write(
        "app/src/lib.prvb",
        r#"#[cfg(all(feature = "leaf", feature = "extra", not(feature = "unwanted")))]
pub fn check() { codec::left(); codec::right(); codec::defaults(); helper::check(); }
#[cfg(feature = "extra")]
#[test]
fn selected() { check(); }
"#,
    );
    w.write("app/src/main.prvb", "fn main() { app::check(); }");
    w.write(
        "helper/Proverb.toml",
        r#"[package]
name = "helper"
[dependencies]
renamed = { path = "../codec", features = ["right"] }
"#,
    );
    w.write(
        "helper/src/lib.prvb",
        "pub fn check() { renamed::left(); renamed::right(); }",
    );
    let codec = r#"[package]
name = "codec"
[features]
left = []
right = []
default = []
inactive = []
"#;
    w.write("codec/Proverb.toml", codec);
    w.write(
        "codec/src/lib.prvb",
        r#"#[cfg(feature = "left")]
pub fn left() {}
#[cfg(feature = "right")]
pub fn right() {}
#[cfg(all(feature = "default", not(feature = "inactive")))]
pub fn defaults() {}
"#,
    );
    let options = [
        "--manifest-path",
        "app/Proverb.toml",
        "--features=bundle",
        "--features",
        "extra, bundle",
        "--no-default-features",
    ];
    let mut check = vec!["check", "--bin", "app"];
    check.extend(options);
    success(w.run(&check));
    let mut test = vec!["test", "--lib", "--no-run"];
    test.extend(options);
    success(w.run(&test));

    check.extend(["--features", "unknown"]);
    let out = w.run(&check);
    assert!(!out.status.success());
    assert!(text(&out).contains("requested feature `unknown` is not declared"));

    w.write(
        "codec/Proverb.toml",
        format!("{codec}unused = [\"unused\"]\n"),
    );
    let out = w.run(&["check", "--manifest-path", "codec/Proverb.toml"]);
    assert!(!out.status.success());
    assert!(text(&out).contains("feature `unused` includes itself"));
}

#[test]
fn optional_features_revisit_packages_after_later_requests() {
    let w = Workspace::new();
    for package in ["app", "a_codec", "json", "z_helper"] {
        fs::create_dir_all(w.0.join(package).join("src")).unwrap();
    }
    w.write(
        "app/Proverb.toml",
        r#"[package]
name = "app"
[dependencies]
codec = { path = "../a_codec", features = ["diagnostics"] }
helper = { path = "../z_helper", optional = true }
json = { path = "../json", default-features = false }
[features]
full = ["dep:helper"]
"#,
    );
    w.write(
        "app/src/lib.prvb",
        r#"#[cfg(feature = "full")]
fn f() { codec::decode(); json::logs(); }
#[cfg(not(feature = "full"))]
fn f() { json::quiet(); }
"#,
    );
    w.write(
        "a_codec/Proverb.toml",
        r#"[package]
name = "codec"
[dependencies]
json-lib = { path = "../json", optional = true, default-features = false, features = ["base"] }
[features]
enable = ["dep:json-lib"]
diagnostics = ["json-lib?/logs"]
"#,
    );
    w.write(
        "a_codec/src/lib.prvb",
        r#"#[cfg(feature = "enable")]
pub fn decode() { json_lib::base(); json_lib::logs(); }
"#,
    );
    let json = r#"[package]
name = "json"
[features]
base = []
logs = []
default = []
"#;
    w.write("json/Proverb.toml", json);
    w.write(
        "json/src/lib.prvb",
        r#"#[cfg(feature = "base")]
pub fn base() {}
#[cfg(all(feature = "logs", not(feature = "default")))]
pub fn logs() {}
#[cfg(not(any(feature = "logs", feature = "base")))]
pub fn quiet() {}
"#,
    );
    w.write(
        "z_helper/Proverb.toml",
        r#"[package]
name = "helper"
[dependencies]
codec = { path = "../a_codec", features = ["enable"] }
"#,
    );
    w.write(
        "z_helper/src/lib.prvb",
        "fn use_codec() { codec::decode(); }",
    );

    let mut command = vec!["check", "--manifest-path", "app/Proverb.toml"];
    success(w.run(&command));
    command.extend(["--features", "full"]);
    success(w.run(&command));

    w.write(
        "json/Proverb.toml",
        format!("{json}[dependencies]\ncodec = {{ path = \"../a_codec\" }}\n"),
    );
    // An optional edge that closes a cycle is checked only when activated.
    success(w.run(&command[..3]));
    let out = w.run(&command);
    assert!(!out.status.success());
    assert!(text(&out).contains("cycle in selected crate dependencies"));
}

#[test]
fn workspace_resolution_checks_inactive_requirements_without_checking_their_sources() {
    let w = Workspace::new();
    for package in ["app", "tool", "automatic", "unlisted", "excluded/child"] {
        fs::create_dir_all(w.0.join("work").join(package).join("src")).unwrap();
    }
    fs::create_dir_all(w.0.join("external/src")).unwrap();
    w.write(
        "work/Proverb.toml",
        r#"[workspace]
members = ["app", "tool"]
exclude = ["excluded"]
[workspace.dependencies]
unused = { path = "missing" }
"#,
    );
    w.write(
        "work/app/Proverb.toml",
        r#"[package]
name = "app"
[dependencies]
automatic = { path = "../automatic", optional = true }
"#,
    );
    w.write("work/app/src/lib.prvb", "pub fn value() -> u32 { 1u32 }");
    w.write(
        "work/tool/Proverb.toml",
        r#"[package]
name = "tool"
[features]
hidden = ["outside/resolve_only"]
[target.'cfg(any())'.dependencies]
outside = { path = "../../external", optional = true, cfg = ["absent"] }
"#,
    );
    for package in ["tool", "automatic", "unlisted", "excluded/child"] {
        w.write(
            &format!("work/{package}/src/lib.prvb"),
            "fn unfinished() { unknown(); }",
        );
        if package != "tool" {
            w.write(
                &format!("work/{package}/Proverb.toml"),
                format!(
                    "[package]\nname = \"{}\"\n",
                    package.rsplit('/').next().unwrap()
                ),
            );
        }
    }
    let external = r#"[package]
name = "external"
[dev-dependencies]
inactive = { path = "../missing" }
"#;
    w.write("external/Proverb.toml", external);
    w.write("external/src/lib.prvb", "fn unfinished() { unknown(); }");
    let app = ["check", "--manifest-path", "work/app/Proverb.toml"];
    let missing = w.run(&app);
    assert!(!missing.status.success());
    assert!(text(&missing).contains("requested feature `resolve_only` is not declared"));
    assert!(text(&missing).contains("tool/Proverb.toml"));

    w.write(
        "external/Proverb.toml",
        format!("{external}[features]\nresolve_only = []\n"),
    );
    success(w.run(&app));
    let automatic = w.run(&["check", "--manifest-path", "work/automatic/Proverb.toml"]);
    assert!(text(&automatic).contains("nothing named `unknown` is in scope"));
    let unlisted = w.run(&["check", "--manifest-path", "work/unlisted/Proverb.toml"]);
    assert!(text(&unlisted).contains("package is not a member of the enclosing workspace"));
    let excluded = w.run(&[
        "check",
        "--manifest-path",
        "work/excluded/child/Proverb.toml",
    ]);
    assert!(text(&excluded).contains("nothing named `unknown` is in scope"));

    let out = w.run(&[
        "check",
        "--manifest-path",
        "work/app/Proverb.toml",
        "--timings-json",
        "external/Proverb.toml",
    ]);
    assert!(!out.status.success());
    assert!(text(&out).contains("would overwrite an input"));
}

#[test]
fn explicit_abort_is_divergent_and_distinct_from_an_ordinary_call() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        r#"fn abort() -> u32 { 7u32 }
fn ordinary() -> u32 { abort() }
fn statement() -> u32 { abort!(); }
fn initializer() -> u32 { let x: u32 = abort!(); }
fn result() -> u32 { return abort!(); }
fn identity(x: u32) -> u32 { x }
fn argument() -> u32 { identity(abort!()) }
fn main() -> u32 {
    if ordinary() == 7u32 { argument() } else { 0u32 }
}
"#,
    );
    for backend in backends() {
        success(w.run(&["build", "main.prvb", "--backend", backend, "-o", "aborting"]));
        let status = Command::new(w.0.join("aborting"))
            .current_dir(&w.0)
            .status()
            .unwrap();
        assert!(
            !status.success(),
            "{backend} allowed control to pass abort!()"
        );
        #[cfg(unix)]
        {
            use std::os::unix::process::ExitStatusExt;
            assert!(
                status.signal().is_some(),
                "{backend} exited normally: {status}"
            );
        }
    }
    w.write("main.prvb", "fn main() { abort!(true); }");
    let out = w.run(&["check", "main.prvb"]);
    assert!(!out.status.success());
    assert!(text(&out).contains("`abort!()` takes no arguments"));
    w.write("main.prvb", "fn main() { example::abort!(); }");
    assert!(!w.run(&["check", "main.prvb"]).status.success());
}

#[test]
fn workspace_commands_route_features_and_share_the_build_union() {
    let w = Workspace::new();
    for package in ["work/a", "work/b", "shared"] {
        fs::create_dir_all(w.0.join(package).join("src")).unwrap();
    }
    let workspace = "[workspace]\nmembers = [\"a\", \"b\"]\n";
    w.write(
        "work/Proverb.toml",
        format!("{workspace}default-members = [\"a\"]\n"),
    );
    w.write(
        "work/a/Proverb.toml",
        r#"[package]
name = "a"
[features]
fast = []
trace = []
[dependencies]
left = { path = "../../shared", features = ["left"] }
"#,
    );
    w.write(
        "work/a/src/lib.prvb",
        r#"fn check() { left::left(); }
#[cfg(feature = "fast")]
fn require_right() { left::right(); }
#[test]
#[cfg(feature = "trace")]
fn a_trace() { left::in_tests(); }
#[test]
#[cfg(feature = "fast")]
fn a_fast() { left::in_tests(); }
"#,
    );
    w.write(
        "work/b/Proverb.toml",
        r#"[package]
name = "b"
[features]
trace = []
[dependencies]
right = { path = "../../shared", features = ["right"] }
[dev-dependencies]
right = { path = "../../shared", features = ["in_tests"] }
"#,
    );
    w.write(
        "work/b/src/lib.prvb",
        r#"fn check() { right::right(); }
#[test]
#[cfg(feature = "trace")]
fn b_trace() { right::in_tests(); }
"#,
    );
    w.write(
        "shared/Proverb.toml",
        r#"[package]
name = "shared"
[features]
left = []
right = []
in_tests = []
"#,
    );
    w.write(
        "shared/src/lib.prvb",
        r#"#[cfg(feature = "left")]
pub fn left() {}
#[cfg(feature = "right")]
pub fn right() {}
#[cfg(all(test, feature = "in_tests"))]
fn fail_if_dependency_is_a_test_crate() { missing(); }
#[cfg(feature = "in_tests")]
pub fn in_tests() {}
"#,
    );
    let default = success(w.run(&["check", "--manifest-path", "work/Proverb.toml"]));
    assert!(text(&default).contains("work/a/Proverb.toml"));
    assert!(!text(&default).contains("work/b/Proverb.toml"));
    let direct = success(w.run(&["check", "work/b/src"]));
    assert!(text(&direct).contains("work/b/Proverb.toml"));
    let selected = success(w.run(&["check", "--manifest-path", "work/Proverb.toml", "-p", "b"]));
    assert!(text(&selected).contains("work/b/Proverb.toml"));
    assert!(!text(&selected).contains("work/a/Proverb.toml"));

    let prefix = [
        "test",
        "--manifest-path",
        "work/Proverb.toml",
        "--workspace",
    ];
    let list = |features| {
        let mut args = prefix.to_vec();
        args.extend(["--features", features, "--", "--list"]);
        String::from_utf8(success(w.run(&args)).stdout).unwrap()
    };
    let bare = list("fast, trace");
    for name in ["a_fast", "a_trace", "b_trace"] {
        assert!(bare.contains(name), "{bare}");
    }
    let qualified = list("a/trace");
    assert!(qualified.contains("a_trace"));
    assert!(!qualified.contains("b_trace"));
    for (request, diagnostic) in [
        (
            "b/fast",
            "requested feature `fast` is not declared by package `b`",
        ),
        ("other/trace", "no selected workspace package named `other`"),
        ("absent", "requested feature `absent` is not declared"),
    ] {
        let out = w.run(&[
            "check",
            "--manifest-path",
            "work/Proverb.toml",
            "--workspace",
            "--features",
            request,
        ]);
        assert!(!out.status.success());
        assert!(text(&out).contains(diagnostic), "{}", text(&out));
    }
    let single = w.run(&[
        "check",
        "--manifest-path",
        "work/Proverb.toml",
        "--features",
        "fast",
    ]);
    assert!(!single.status.success());
    assert!(text(&single).contains("declares no `right`"));
    success(w.run(&[
        "build",
        "--manifest-path",
        "work/Proverb.toml",
        "--workspace",
        "--backend",
        "c",
    ]));
    assert!(w.0.join("target/dev/a.o").is_file());
    assert!(w.0.join("target/dev/b.o").is_file());

    w.write("work/Proverb.toml", workspace);
    let all = success(w.run(&["check", "--manifest-path", "work/Proverb.toml"]));
    assert!(text(&all).contains("work/a/Proverb.toml"));
    assert!(text(&all).contains("work/b/Proverb.toml"));

    fs::create_dir(w.0.join("work/b/tests")).unwrap();
    w.write(
        "work/b/tests/api.prvb",
        "#[test]\n#[cfg(feature = \"trace\")]\nfn b_api() {}",
    );
    let api = success(w.run(&[
        "test",
        "--manifest-path",
        "work/Proverb.toml",
        "--workspace",
        "--test",
        "api",
        "--features",
        "b/trace",
        "--",
        "--list",
    ]));
    assert!(String::from_utf8_lossy(&api.stdout).contains("b_api: test"));
}

#[test]
fn workspace_members_inherit_selected_metadata_and_dependency_sources() {
    let w = Workspace::new();
    for dir in ["crates/app/src", "crates/wire/src", "crates/excluded/src"] {
        fs::create_dir_all(w.0.join(dir)).unwrap();
    }
    w.write(
        "Proverb.toml",
        r#"
[workspace]
members = ["crates/*"]
exclude = ["crates/excluded"]
[workspace.package]
version = "1.2.3"
authors = ["A"]
[workspace.dependencies]
wire = {path = "crates/wire", cfg = ["trace", 'mode = "quiet"']}
"#,
    );
    w.write(
        "crates/wire/Proverb.toml",
        r#"
[package]
name = "wire"
[cfg]
flags = ["trace"]
values.mode = ["quiet"]
"#,
    );
    w.write(
        "crates/wire/src/lib.prvb",
        "#[cfg(all(trace, mode = \"quiet\"))] pub fn value() -> u32 { 3u32 }",
    );
    let member = r#"
[package]
name = "app"
version.workspace = true
authors.workspace = true
[lib.dependencies]
"#;
    w.write(
        "crates/app/Proverb.toml",
        format!(r#"{member}wire = {{ workspace = true, cfg = ['mode="quiet"', "trace"], public = true }}"#),
    );
    w.write(
        "crates/app/src/lib.prvb",
        "pub fn value() -> u32 { wire::value() }",
    );
    success(w.run(&["check", "crates/app/src"]));
    success(w.run(&["check", "--manifest-path", "crates/app/Proverb.toml"]));

    w.write(
        "crates/app/Proverb.toml",
        format!(r#"{member}wire = {{ workspace = true, cfg = ["trace"] }}"#),
    );
    let conflict = w.run(&["check", "crates/app"]);
    assert!(!conflict.status.success() && text(&conflict).contains("changes exact cfg"));

    w.write(
        "crates/excluded/Proverb.toml",
        "[package]\nname = \"excluded\"\nauthors = \"A\"",
    );
    w.write("crates/excluded/src/lib.prvb", "fn value() {}");
    let malformed = w.run(&["check", "crates/excluded"]);
    assert!(!malformed.status.success() && text(&malformed).contains("authors must be a list"));
    w.write(
        "crates/excluded/Proverb.toml",
        "[package]\nname = \"excluded\"",
    );
    success(w.run(&["check", "crates/excluded"]));
}

#[test]
fn dev_dependencies_are_private_and_available_only_in_test_crates() {
    let w = Workspace::new();
    for dir in ["app/src", "app/tests", "helper/src"] {
        fs::create_dir_all(w.0.join(dir)).unwrap();
    }
    let manifest = "[package]\nname = \"app\"\n[dev-dependencies]\n";
    w.write(
        "app/Proverb.toml",
        format!("{manifest}helper = {{path = \"../helper\"}}"),
    );
    w.write("helper/Proverb.toml", "[package]\nname = \"helper\"\n");
    w.write(
        "helper/src/lib.prvb",
        "pub struct State {}
         pub fn state() -> State { State {} }
         #[cfg(test)] pub fn internal_only() {}",
    );
    w.write(
        "app/src/lib.prvb",
        "#[cfg(test)] pub fn mock() -> helper::State { helper::state() }
         #[test] fn unit() { let s = mock(); }",
    );
    w.write(
        "app/tests/integration.prvb",
        "#[test] fn external() { let s = helper::state(); }",
    );
    success(w.run(&["check", "app"]));
    let out = success(w.run(&["test", "--manifest-path", "app/Proverb.toml"]));
    let report = String::from_utf8_lossy(&out.stdout);
    assert!(report.contains("test unit ... ok"));
    assert!(report.contains("test external ... ok"));

    w.write(
        "app/src/lib.prvb",
        "fn invalid() { let s = helper::state(); }",
    );
    let invalid = w.run(&["check", "app"]);
    assert!(!invalid.status.success() && text(&invalid).contains("helper"));

    w.write(
        "app/Proverb.toml",
        format!("{manifest}helper = {{path = \"../helper\", public = true}}"),
    );
    let public = w.run(&["check", "app"]);
    assert!(!public.status.success() && text(&public).contains("must be private and non-optional"));
}

#[test]
fn impl_ownership_uses_crates_and_normalized_ordinary_heads() {
    let w = Workspace::new();
    for dir in ["app/src", "wire/src"] {
        fs::create_dir_all(w.0.join(dir)).unwrap();
    }
    w.write(
        "app/Proverb.toml",
        "[package]\nname = \"app\"\n[dependencies]\nwire = {path = \"../wire\", public = true}\n",
    );
    w.write("wire/Proverb.toml", "[package]\nname = \"wire\"\n");
    w.write(
        "wire/src/lib.prvb",
        "pub struct Packet {} pub struct Holder<T> { value: T }
         pub trait Pair<A, B> { fn code(&self) -> u32; }",
    );
    w.write(
        "app/src/lib.prvb",
        "pub struct Local {}
         pub trait T { fn n(&self) -> u32; }
         mod implementations {
             impl crate::T for crate::Local { fn n(&self) -> u32 { 2u32 } }
             impl<U> wire::Pair<wire::Holder<U>, crate::Local> for wire::Packet {
                 fn code(&self) -> u32 { 1u32 }
             }
         }",
    );
    success(w.run(&["check", "app"]));

    w.write(
        "app/src/lib.prvb",
        "pub struct Local {}
         impl<U> wire::Pair<U, Local> for wire::Packet { fn code(&self) -> u32 { 1u32 } }",
    );
    let uncovered = w.run(&["check", "app"]);
    assert!(
        !uncovered.status.success()
            && text(&uncovered).contains("uncovered type parameter U precedes local type Local")
    );

    w.write(
        "app/src/lib.prvb",
        "pub type Local = wire::Packet;
         impl wire::Pair<u32, Local> for wire::Packet { fn code(&self) -> u32 { 1u32 } }",
    );
    let alias = w.run(&["check", "app"]);
    assert!(
        !alias.status.success()
            && text(&alias).contains("implementation has no local trait or local type anchor")
    );
}

#[test]
fn restricted_visibility_names_an_ancestor_and_admits_its_descendants() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"scope\"\n");
    let source = "
        mod host {
            mod inner {
                pub(in crate::host) struct Value { pub code: u32 }
                pub(super) fn value() -> Value { Value { code: 4u32 } }
                pub(in self) fn only_here() {}
                pub(super) mod nested { pub(in super::super) fn walk() {} }
            }
            mod sibling {
                pub(in super) fn consume() -> u32 {
                    crate::host::inner::nested::walk();
                    let value = super::inner::value();
                    value.code
                }
            }
            pub(crate) fn invoke() -> u32 { sibling::consume() }
        }
        pub fn entry() -> u32 { host::invoke() }
    ";
    w.write("src/lib.prvb", source);
    success(w.run(&["check"]));

    w.write(
        "src/lib.prvb",
        format!("{source} fn outside() {{ host::inner::nested::walk(); }}"),
    );
    let inaccessible = w.run(&["check"]);
    assert!(!inaccessible.status.success() && text(&inaccessible).contains("visible"));

    w.write(
        "src/lib.prvb",
        "mod a {} mod b { pub(in crate::a) fn invalid() {} }",
    );
    let unrelated = w.run(&["check"]);
    assert!(
        !unrelated.status.success()
            && text(&unrelated).contains("visibility restriction must name an ancestor")
    );
    w.write("src/lib.prvb", "pub(super) fn outside_root() {}");
    let outside_root = w.run(&["check"]);
    assert!(
        !outside_root.status.success()
            && text(&outside_root).contains("visibility restriction must name an ancestor")
    );
}

#[test]
fn inline_modules_and_path_attributes_use_logical_identities() {
    let w = Workspace::new();
    fs::create_dir_all(w.0.join("src/inline")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"paths\"\n");
    w.write(
        "src/lib.prvb",
        "#[cfg_attr(true, path = \"chosen.prvb\")]\nmod source;\n\
         mod inline {\n\
            mod child;\n\
            fn helper() -> u32 { crate::source::value() }\n\
            pub(crate) fn value() -> u32 { child::value() }\n\
         }\n\
         pub fn value() -> u32 { inline::value() }\n",
    );
    w.write("src/chosen.prvb", "pub(crate) fn value() -> u32 { 2u32 }\n");
    w.write(
        "src/inline/child.prvb",
        "pub(crate) fn value() -> u32 { super::helper() }\n",
    );
    success(w.run(&["check", "--manifest-path", "Proverb.toml"]));

    fs::create_dir(w.0.join("src/vendor")).unwrap();
    w.write("src/vendor/Proverb.toml", "[package]\nname = \"vendor\"\n");
    w.write("src/vendor/file.prvb", "pub fn f() {}\n");
    w.write(
        "src/lib.prvb",
        "#[path = \"vendor/file.prvb\"] mod hidden;\n",
    );
    let boundary = w.run(&["check"]);
    assert!(!boundary.status.success() && text(&boundary).contains("crosses a nested package"));
}

#[test]
#[cfg(unix)]
fn local_dependency_aliases_compose_cfg_and_public_authorization() {
    let w = Workspace::new();
    for dir in ["app/src", "codec/src", "wire/src"] {
        fs::create_dir_all(w.0.join(dir)).unwrap();
    }
    w.write(
        "codec/Proverb.toml",
        "[package]\nname=\"codec\"\n[cfg]\nflags=[\"trace\"]\n\
        [dependencies]\nwire={path=\"../wire\"}\n",
    );
    w.write("wire/Proverb.toml", "[package]\nname=\"wire\"\n");
    w.write("wire/src/lib.prvb", "pub fn value() -> u32 { 42u32 }");
    w.write(
        "codec/src/lib.prvb",
        "pub struct Value {}\n\
        #[cfg(trace)] pub fn value() -> u32 { wire::value() }",
    );
    let manifest = "[package]\nname=\"app\"\n[dependencies]\n\
        alias={path=\"../codec\", cfg=[\"trace\"]}\n\
        [target.'cfg(unix)'.dependencies]\nalias={path=\"../codec\", cfg=[\"trace\"], public=true}\n";
    w.write("app/Proverb.toml", manifest);
    w.write(
        "app/src/lib.prvb",
        "pub fn signature(x: alias::Value) -> alias::Value { x }\n\
        pub fn value() -> u32 { alias::value() }",
    );
    success(w.run(&["check", "app"]));

    w.write(
        "app/Proverb.toml",
        manifest.replace("public=true", "public=false"),
    );
    let private = w.run(&["check", "app"]);
    assert!(!private.status.success() && text(&private).contains("private dependency"));

    w.write(
        "app/Proverb.toml",
        manifest.replace("cfg(unix)", "cfg(not(unix))"),
    );
    let inactive = w.run(&["check", "app"]);
    assert!(!inactive.status.success() && text(&inactive).contains("private dependency"));

    w.write(
        "app/Proverb.toml",
        manifest.replace("cfg=[\"trace\"], public=true", "cfg=[], public=true"),
    );
    let disagreement = w.run(&["check", "app"]);
    assert!(
        !disagreement.status.success() && text(&disagreement).contains("conflicting exact cfg")
    );

    w.write("app/Proverb.toml", manifest);
    w.write("app/src/lib.prvb", "fn value() -> u32 { wire::value() }");
    let transitive = w.run(&["check", "app"]);
    assert!(!transitive.status.success() && text(&transitive).contains("wire"));
}

#[test]
fn binary_target_uses_its_own_library_through_a_direct_alias() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname=\"app\"\n");
    w.write("src/lib.prvb", "pub fn value() -> u32 { 7u32 }");
    w.write("src/main.prvb", "fn main() -> u32 { app::value() }");
    let output = w.run(&["run", "--bin", "app", "--backend", "c"]);
    assert_eq!(output.status.code(), Some(7), "{}", text(&output));
}

#[test]
fn cfg_selects_list_elements_and_validates_the_remaining_form() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"selected\"\n");
    w.write(
        "src/main.prvb",
        r#"
#[cfg_attr(all(), cfg_attr(true, derive(Copy)))]
struct Pair { #[cfg(false)] gone: Missing, kept: u32 }
enum Shape { Value(#[cfg(false)] Missing, u32), #[cfg(false)] Hidden(Missing) }
fn pick(#[cfg(false)] gone: Missing, x: u32) -> u32 { x }
fn main() -> u32 {
    let p = Pair { #[cfg(false)] gone: missing(), kept: pick(#[cfg(false)] missing(), 7u32) };
    let shape = Shape::Value(#[cfg(false)] missing(), p.kept);
    match shape {
        #[cfg(false)] Shape::Hidden(_) => missing(),
        Shape::Value(#[cfg(false)] missing, x) => x,
    }
}
"#,
    );
    let output = w.run(&["run", "--backend", "c"]);
    assert_eq!(output.status.code(), Some(7), "{}", text(&output));

    w.write(
        "src/main.prvb",
        r#"
fn main() {
    let a = [1u32, #[cfg(false)] missing(), 2u32, #[cfg(false)] missing()];
}
"#,
    );
    let output = w.run(&["check"]);
    assert!(output.status.success(), "{}", text(&output));

    for (source, expected) in [
        (
            "fn main() { let x = #[cfg(false)] 1u32; }",
            "configuration removed a required form",
        ),
        (
            "fn main() { let x = [0u32, #[cfg(any(true, typo))] 1u32]; }",
            "unknown configuration option",
        ),
        (
            "#[cfg_attr(false, unimplemented)] fn main() {}",
            "unsupported conditional attribute",
        ),
        (
            "fn main() #[cfg(false)] needs(@true) {}",
            "cfg is not allowed on a contract clause",
        ),
    ] {
        w.write("src/main.prvb", source);
        let output = w.run(&["check"]);
        assert!(!output.status.success(), "{source}");
        let diagnostic = text(&output);
        assert!(
            diagnostic.contains("P0018") && diagnostic.contains(expected),
            "{diagnostic}"
        );
    }
}

#[test]
fn cfg_platform_facts_are_declared_and_follow_selected_layout() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"selected\"\n");
    w.write(
        "src/lib.prvb",
        r#"
#[cfg(any(target_env = "gnu", target_abi = "", target_vendor = "apple",
          target_feature = "avx2", target_has_atomic = "ptr"))]
fn known_values() {}
#[cfg(not(target_pointer_width = "32"))] fn wrong_width() { missing(); }
#[cfg(not(target_endian = "big"))] fn wrong_endian() { missing(); }
#[cfg(all(unix, not(target_family = "unix")))] fn wrong_unix() { missing(); }
#[cfg(all(windows, not(target_family = "windows")))] fn wrong_windows() { missing(); }
"#,
    );
    let output = w.run(&["check", "--pointer-width", "32", "--endian", "big"]);
    assert!(output.status.success(), "{}", text(&output));
}

#[cfg(target_os = "linux")]
#[test]
fn stage_artifacts_survive_replacement_of_the_driver() {
    if proverb_syntax::CACHE_REVISION.is_none() {
        return;
    }
    let w = Workspace::new();
    w.write("Proverb.toml", "[package]\nname = \"syntax_identity\"\n");
    fs::create_dir(w.0.join("src")).unwrap();
    let source = |n| format!("pub fn f() -> u32 {{ {n}u32 }}\npub fn g() -> u32 {{ 8u32 }}");
    w.write("src/lib.prvb", source(7));
    let mut args = vec!["build", "--lib", "--emit", "obj", "--timings"];
    let native = backends().contains(&"cranelift");
    if native {
        args.extend(["--backend", "cranelift"]);
    }
    assert_reuse(&success(w.run(&args)), "parse-files", 0, 1);
    let other = w.0.join("other-proverb");
    fs::copy(env!("CARGO_BIN_EXE_proverb"), &other).unwrap();
    let replaced = || {
        success(
            Command::new(&other)
                .args(&args)
                .current_dir(&w.0)
                .output()
                .unwrap(),
        )
    };
    let second = replaced();
    assert_reuse(&second, "parse-files", 1, 0);
    if option_env!("PROVERB_FRONTEND_REVISION").is_some() {
        assert_reuse(&second, "frontend", 1, 0);
    }
    if proverb_core::check_memo::CACHE_REVISION.is_some() {
        assert_reuse(&second, "core-check", 2, 0);
    }
    if native && option_env!("PROVERB_NATIVE_REVISION").is_some() {
        assert_reuse(&second, "native-object", 1, 0);
    }
    if option_env!("PROVERB_FRONTEND_REVISION").is_some() {
        w.write("src/lib.prvb", source(9));
        let edited = replaced();
        assert_reuse(&edited, "frontend", 0, 1);
        assert_reuse(&edited, "lowered-body", 1, 1);
        let (hits, misses) = reuse_counts(&edited, "typed-body");
        assert!(hits > 0, "{}", text(&edited));
        assert_eq!(misses, 1, "{}", text(&edited));
    }
}

#[test]
fn warm_builds_distinguish_bodies_checked_contexts_and_configuration() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write(
        "Proverb.toml",
        "[package]\nname = \"app\"\n[cfg]\nflags = [\"alternate\"]\n",
    );
    w.write(
        "src/main.prvb",
        "mod support; fn main() -> u32 { support::value() }",
    );
    let support = |value| {
        format!(
            "fn offset() -> u32 {{ 0u32 }}\n\
             #[cfg(not(alternate))] pub fn value() -> u32 {{ let x = offset(); {value}u32 }}\n\
             #[cfg(alternate)] pub fn value() -> u32 {{ 9u32 }}"
        )
    };
    w.write("src/support.prvb", support(3));
    let backend = if backends().contains(&"cranelift") {
        "cranelift"
    } else {
        "c"
    };
    let args = ["run", "--backend", backend, "--timings"];
    let cold = w.run(&args);
    assert_eq!(cold.status.code(), Some(3), "{}", text(&cold));
    assert!(
        text(&cold).contains("0 reused, 2 recomputed"),
        "{}",
        text(&cold)
    );
    let warm = w.run(&args);
    assert_eq!(warm.status.code(), Some(3), "{}", text(&warm));
    let log = text(&warm);
    assert!(
        log.contains("parse-files                2 reused, 0 recomputed"),
        "{log}"
    );
    assert!(
        log.contains("frontend                   1 reused, 0 recomputed"),
        "{log}"
    );
    assert!(
        log.contains("core-check                 3 reused, 0 recomputed"),
        "{log}"
    );
    if backend == "cranelift" {
        assert_reuse(&warm, "native-object", 2, 0);
    }

    w.write("src/support.prvb", support(7));
    let changed = w.run(&args);
    assert_eq!(changed.status.code(), Some(7), "{}", text(&changed));
    assert!(
        text(&changed).contains("core-check                 2 reused, 1 recomputed"),
        "{}",
        text(&changed)
    );
    if backend == "cranelift" {
        assert_reuse(&changed, "native-object", 1, 1);
        assert_reuse(&changed, "native-functions", 1, 1);
    }
    let alternate = w.run(&["run", "--backend", backend, "--cfg", "alternate"]);
    assert_eq!(alternate.status.code(), Some(9), "{}", text(&alternate));
    let restored = w.run(&args);
    assert_eq!(restored.status.code(), Some(7), "{}", text(&restored));

    // A → B → A → B uses the original verified frontend outputs after undo.
    for value in [3, 7] {
        w.write("src/support.prvb", support(value));
        let reverted = w.run(&args);
        assert_eq!(reverted.status.code(), Some(value), "{}", text(&reverted));
        assert_reuse(&reverted, "frontend", 1, 0);
        assert_reuse(&reverted, "parse-files", 2, 0);
        assert_reuse(&reverted, "core-check", 3, 0);
    }
    for context in fs::read_dir(w.0.join("target/proverb-cache/frontend-v1")).unwrap() {
        for blob in fs::read_dir(context.unwrap().path().join("blobs")).unwrap() {
            fs::write(blob.unwrap().path(), "corrupt").unwrap();
        }
    }
    let rebuilt = w.run(&args);
    assert_eq!(rebuilt.status.code(), Some(7), "{}", text(&rebuilt));
    assert!(
        text(&rebuilt).contains("frontend                   0 reused, 1 recomputed"),
        "{}",
        text(&rebuilt)
    );
}

#[test]
fn native_objects_observe_only_referenced_function_signatures() {
    if !backends().contains(&"cranelift") {
        return;
    }
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname='objects'\n");
    let main = |args: &str| {
        w.write("src/main.prvb", format!(
        "mod left; mod right; fn main() -> u32 {{ if left::value({args}) == 1u32 {{ right::other() }} else {{ 0u32 }} }}"
    ))
    };
    main("");
    w.write("src/right.prvb", "pub fn other() -> u32 { 7u32 }");
    w.write(
        "src/left.prvb",
        "fn helper() -> u32 { 1u32 } pub fn value() -> u32 { helper() }",
    );
    let build = || {
        let r = w.run(&[
            "run",
            "--backend",
            "cranelift",
            "--timings",
            "--verify-incremental",
        ]);
        assert_eq!(r.status.code(), Some(7), "{}", text(&r));
        r
    };
    assert_reuse(&build(), "native-object", 0, 3);
    w.write(
        "src/left.prvb",
        "fn helper(x: u32) -> u32 { x } pub fn value() -> u32 { helper(1u32) }",
    );
    assert_reuse(&build(), "native-object", 2, 1);
    main("1u32");
    w.write(
        "src/left.prvb",
        "fn helper(x: u32) -> u32 { x } pub fn value(x: u32) -> u32 { helper(x) }",
    );
    assert_reuse(&build(), "native-object", 1, 2);
    // A sibling insertion shifts both defined and imported numeric IDs.
    w.write(
        "src/left.prvb",
        "fn earlier() {} fn helper(x: u32) -> u32 { x } pub fn value(x: u32) -> u32 { helper(x) }",
    );
    assert_reuse(&build(), "native-object", 2, 1);
    w.write(
        "src/right.prvb",
        "pub fn other() -> u32 { 7u32 } struct Extra { c: u32 }",
    );
    assert_reuse(&build(), "native-object", 3, 0);
}

#[test]
fn warm_signature_edits_recheck_callers_without_rechecking_unrelated_bodies() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"replay\"\n");
    w.write(
        "src/lib.prvb",
        "mod dependency; mod independent; pub fn caller() -> u32 { dependency::value(1u32) }\n\
         pub fn outer() -> u32 { caller() }",
    );
    w.write("src/independent.prvb", "pub fn other() -> u32 { 7u32 }");
    let write_signature = |excluded: u32| {
        w.write(
            "src/dependency.prvb",
            format!("pub fn value(x: u32) -> u32 needs(@(x != {excluded}u32)) {{ x }}"),
        );
    };
    let check = || w.run(&["check", "--timings"]);
    write_signature(0);
    let cold = success(check());
    let (0, typed) = reuse_counts(&cold, "typed-body") else {
        panic!("unexpected reuse on first build");
    };
    let (_, modules) = reuse_counts(&cold, "module-signatures");

    write_signature(2);
    let revised = success(check());
    assert_reuse(&revised, "module-signatures", modules - 1, 1);
    assert_reuse(&revised, "typed-body", typed - 2, 2);
    assert_reuse(&revised, "lowered-body", 2, 2);
    assert!(
        text(&revised).contains("core-check                 2 reused, 2 recomputed"),
        "{}",
        text(&revised)
    );

    write_signature(1);
    let rejected = check();
    assert!(!rejected.status.success(), "{}", text(&rejected));
    assert!(
        text(&rejected).contains("call of replay::dependency::value"),
        "{}",
        text(&rejected)
    );

    write_signature(2);
    let restored = success(check());
    assert!(
        text(&restored).contains("core-check                 4 reused, 0 recomputed"),
        "{}",
        text(&restored)
    );
}

fn assert_reuse(output: &Output, stage: &str, reused: usize, recomputed: usize) {
    assert_eq!(
        reuse_counts(output, stage),
        (reused, recomputed),
        "{}",
        text(output)
    );
}

fn reuse_counts(output: &Output, stage: &str) -> (usize, usize) {
    let log = text(output);
    log.lines()
        .find_map(|line| {
            let fields: Vec<_> = line.split_whitespace().collect();
            match fields.as_slice() {
                [name, reused, "reused,", recomputed, "recomputed"] if *name == stage => {
                    Some((reused.parse().unwrap(), recomputed.parse().unwrap()))
                }
                _ => None,
            }
        })
        .unwrap_or_else(|| panic!("missing {stage} in {log}"))
}

#[test]
fn warm_source_replay_keeps_shifted_functions_and_other_module_signatures() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"replay\"\n");
    w.write(
        "src/other.prvb",
        "pub fn value(s: &str) -> u32 { if s.len() == 2usize { 17u32 } else { 0u32 } }",
    );
    let revision = |body: &str| {
        w.write(
            "src/main.prvb",
            format!(
                "mod other;\nfn edited() -> u32 {{ {body} }}\n\
             fn shifted() -> u32 {{ other::value(\"ok\") }}\n\
             fn main() -> u32 {{ if shifted() == edited() {{ 0u32 }} else {{ 1u32 }} }}"
            ),
        );
    };
    let build = || w.run(&["build", "--backend", "c", "--timings", "-o", "app"]);
    revision("17u32");
    let cold = success(build());
    let (_, typed) = reuse_counts(&cold, "typed-body");
    revision("let a = 17u32; a");
    let warm = success(build());
    assert_reuse(&warm, "typed-body", typed - 1, 1);
    assert_reuse(&warm, "lowered-body", 3, 1);
    let log = text(&warm);
    assert!(
        log.lines().any(|line| {
            line.starts_with("  module-signatures ")
                && line.ends_with("1 recomputed")
                && !line.contains(" 0 reused")
        }),
        "{log}"
    );
    let executable = fs::read(w.0.join("app")).unwrap();
    assert!(Command::new(w.0.join("app")).status().unwrap().success());
    fs::remove_dir_all(w.0.join("target/proverb-cache")).unwrap();
    success(build());
    assert_eq!(fs::read(w.0.join("app")).unwrap(), executable);

    let check = || w.run(&["check", "--timings"]);
    w.write("src/other.prvb", "pub fn value(s: &str) -> u32 { 170u32 }");
    let cold = success(check());
    let (modules_already_cached, modules_recomputed) = reuse_counts(&cold, "module-signatures");
    w.write(
        "src/other.prvb",
        "pub fn value(s: &str) -> u32 { let value = 170u32; value }",
    );
    assert_reuse(
        &success(check()),
        "module-signatures",
        modules_already_cached + modules_recomputed,
        0,
    );
}

#[test]
fn warm_source_replay_type_checks_changed_imports_and_function_types() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"replay\"\n");
    w.write(
        "src/lib.prvb",
        "mod inputs;\nuse inputs::small as request;\n\
         pub fn caller() -> u32 { request() }\n\
         pub fn independent() -> u32 { 99u32 }",
    );
    let inputs = |ty| {
        w.write(
            "src/inputs.prvb",
            format!("pub fn small() -> {ty} {{ 9{ty} }}\npub fn large() -> u64 {{ 9u64 }}"),
        )
    };
    inputs("u32");
    let check = || w.run(&["check", "--timings"]);
    let cold = success(check());
    let (_, typed) = reuse_counts(&cold, "typed-body");
    inputs("u64");
    let error = check();
    assert!(!error.status.success());
    assert!(text(&error).contains("error[P0200]"), "{}", text(&error));
    assert_reuse(&error, "typed-body", typed - 2, 2);

    inputs("u32");
    success(check());
    w.write(
        "src/lib.prvb",
        "mod inputs;\nuse inputs::large as request;\n\
         pub fn caller() -> u32 { request() }\n\
         pub fn independent() -> u32 { 99u32 }",
    );
    let rebound = check();
    assert!(!rebound.status.success());
    assert!(
        text(&rebound).contains("error[P0200]"),
        "{}",
        text(&rebound)
    );
    assert_reuse(&rebound, "typed-body", typed - 1, 1);
}

#[test]
fn warm_source_proofs_replay_after_runtime_edits_and_observe_opened_bodies() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"replay\"\n");
    w.write("src/lib.prvb", "mod laws; mod edits;");
    w.write("src/edits.prvb", "pub fn value() -> u32 { 1u32 }");
    let law = |definition: &str| {
        w.write(
            "src/laws.prvb",
            format!(
                "logic fn same(n: Nat) -> Nat {{ {definition} }}\n\
                 logic fn law(n: Nat) -> @(same(n) === n) {{ unfold!(same(n)) }}\n\
                 fn proven(n: u32) -> (r: u32) gives(@(r === same(n))) {{\n\
                     rewrite same(n) => (n) using unfold!(same(n)); n\n\
                 }}"
            ),
        );
    };
    let check = || w.run(&["check", "--timings"]);
    law("n");
    let cold = success(check());
    assert_reuse(&cold, "source-proofs", 0, 4);
    w.write("src/edits.prvb", "pub fn value() -> u32 { 2u32 }");
    assert_reuse(&success(check()), "source-proofs", 4, 0);

    let laws = fs::read_to_string(w.0.join("src/laws.prvb")).unwrap();
    w.write(
        "src/laws.prvb",
        format!("// Shift statement spans.\n{laws}"),
    );
    w.write("src/edits.prvb", "pub fn value() -> u32 { 3u32 }");
    let shifted = success(w.run(&["check", "--timings", "--verify-incremental"]));
    assert_eq!(
        reuse_counts(&shifted, "lowered-body").1,
        1,
        "{}",
        text(&shifted)
    );

    law("n + 1");
    let stale = check();
    assert!(!stale.status.success(), "{}", text(&stale));
    assert!(text(&stale).contains("laws.prvb"), "{}", text(&stale));
    assert_eq!(
        reuse_counts(&stale, "source-proofs").0,
        0,
        "{}",
        text(&stale)
    );
}

#[test]
fn test_only_edits_preserve_production_and_list_still_checks_proofs() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"harness\"\n");
    let source = |body: &str| {
        format!("fn ordinary() {{}}\n#[test] fn a() {{ {body} }}\n#[test] fn b() {{}}")
    };
    w.write("src/lib.prvb", source("ordinary();"));
    let args = [
        "test",
        "--timings",
        "--timings-json",
        "test-timings.json",
        "b",
        "--",
        "--list",
        "--exact",
    ];
    let cold = success(w.run(&args));
    assert_eq!(cold.stdout, b"b: test\n");
    let report: serde_json::Value =
        serde_json::from_slice(&fs::read(w.0.join("test-timings.json")).unwrap()).unwrap();
    assert_eq!(report["command"], "test");
    assert_eq!(report["success"], true);
    let overwrite = w.run(&["test", "--timings-json", "src/lib.prvb", "--", "--list"]);
    assert!(!overwrite.status.success(), "{}", text(&overwrite));
    assert!(text(&overwrite).contains("would overwrite an input"));
    assert_eq!(
        fs::read_to_string(w.0.join("src/lib.prvb")).unwrap(),
        source("ordinary();")
    );

    w.write("src/lib.prvb", source("let x = 7u32; ordinary();"));
    let changed = success(w.run(&args));
    let log = text(&changed);
    assert!(
        log.contains("frontend                   1 reused, 0 recomputed"),
        "{log}"
    );
    assert!(
        log.contains("frontend                   0 reused, 1 recomputed"),
        "{log}"
    );
    assert!(
        log.contains("discover-tests             1 reused, 0 recomputed"),
        "{log}"
    );
    assert!(
        log.lines()
            .any(|line| line.contains("core-check") && line.ends_with("reused, 1 recomputed")),
        "{log}"
    );

    w.write(
        "src/lib.prvb",
        source("let values = [0u32]; let n = values[5usize];"),
    );
    let rejected = w.run(&args);
    assert!(!rejected.status.success());
    assert!(text(&rejected).contains("P0312"), "{}", text(&rejected));
    assert!(rejected.stdout.is_empty());
    let focused = w.run(&["test", "b", "--", "--exact"]);
    assert!(!focused.status.success());
    assert!(text(&focused).contains("P0312"), "{}", text(&focused));
}

#[test]
fn focused_tests_reuse_the_launcher_and_can_run_from_a_cached_suite() {
    if !backends().contains(&"cranelift") {
        return;
    }
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"filter\"\n");
    let source = |code| {
        format!(
            "mod support;\n#[test] fn a() {{ assert(support::value() == 7usize); }}\n\
         #[test] fn b() -> Result<(), u32> {{ Err({code}u32) }}"
        )
    };
    w.write("src/lib.prvb", source(21));
    w.write(
        "src/support.prvb",
        "fn size(s: &str) -> usize { s.len() } pub fn value() -> usize { size(\"1234567\") }",
    );
    let first = success(w.run(&["test", "--timings", "a", "--", "--exact"]));
    assert_eq!(first.stdout, b"test a ... ok\n");
    let (_, focused_compiled) = reuse_counts(&first, "native-functions");
    let warm = success(w.run(&["test", "--timings", "a", "--", "--exact"]));
    assert_eq!(warm.stdout, b"test a ... ok\n");
    assert_reuse(&warm, "test-executable", 1, 0);
    w.write("src/lib.prvb", source(22));
    let unchanged = success(w.run(&["test", "--timings", "a", "--", "--exact"]));
    assert_eq!(unchanged.stdout, first.stdout);
    assert_eq!(reuse_counts(&unchanged, "native-object").1, 0);
    assert_reuse(&unchanged, "test-link", 1, 0);
    let second = w.run(&["test", "--timings", "b", "--", "--exact"]);
    assert!(!second.status.success());
    assert_eq!(second.stdout, b"test b ... FAILED (error code 22)\n");
    assert_reuse(&second, "test-launcher", 1, 0);
    assert_reuse(&second, "test-link", 0, 1);
    let first_again = success(w.run(&["test", "--timings", "a", "--", "--exact"]));
    assert_eq!(first_again.stdout, first.stdout);
    assert_reuse(&first_again, "test-executable", 1, 0);
    let suite = w.run(&["test", "--timings"]);
    assert!(!suite.status.success());
    assert_eq!(
        suite.stdout,
        b"test a ... ok\ntest b ... FAILED (error code 22)\n"
    );
    fs::remove_dir_all(w.0.join("target/proverb-cache")).unwrap();
    let cold_suite = w.run(&["test", "--timings"]);
    assert_eq!(cold_suite.stdout, suite.stdout);
    assert!(
        reuse_counts(&cold_suite, "native-functions").1 > focused_compiled,
        "{}",
        text(&cold_suite)
    );
    let from_suite = w.run(&["test", "--timings", "b", "--", "--exact"]);
    assert!(!from_suite.status.success());
    assert_eq!(from_suite.stdout, second.stdout);
    assert_reuse(&from_suite, "test-executable", 1, 0);
    assert!(
        !text(&from_suite).contains("codegen-cranelift"),
        "{}",
        text(&from_suite)
    );
    w.write("src/lib.prvb", source(23));
    let edited = w.run(&["test", "--timings", "b", "--", "--exact"]);
    assert!(!edited.status.success());
    assert_eq!(edited.stdout, b"test b ... FAILED (error code 23)\n");
    assert_reuse(&edited, "test-link", 0, 1);
    let release = success(w.run(&["test", "--profile", "release", "a", "--", "--exact"]));
    assert_eq!(release.stdout, first.stdout);
}

#[test]
fn unit_tests_use_cfg_and_require_a_normal_exit_and_report() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname=\"harness\"\n");
    w.write(
        "src/lib.prvb",
        "#[test]\nfn aborts() { assert(false); }\n\
        #[test]\nmod invalid_if_active {}\n",
    );
    let bad = w.run(&["test"]);
    assert!(
        !bad.status.success() && text(&bad).contains("module-level function"),
        "{}",
        text(&bad)
    );
    w.write(
        "src/lib.prvb",
        "#[test]\nfn aborts() { assert(false); }\n\
        #[cfg(test)] mod inner { #[test] fn survives() {} }\n\
        #[test] #[ignore = \"fixture\"] fn ignored() {}\n",
    );
    success(w.run(&["check"]));
    let output = w.run(&["test", "--", "--test-threads", "1"]);
    assert!(!output.status.success(), "{}", text(&output));
    let log = String::from_utf8_lossy(&output.stdout);
    assert!(
        log.contains("aborts ... FAILED")
            && log.contains("inner::survives ... ok")
            && log.contains("ignored ... ignored"),
        "{log}\n{}",
        text(&output)
    );
    success(w.run(&[
        "test",
        "inner::survives",
        "--",
        "--exact",
        "--require-match",
    ]));
    success(w.run(&["test", "unknown", "--", "--exact"]));
    let strict = w.run(&["test", "unknown", "--", "--exact", "--require-match"]);
    assert!(!strict.status.success() && text(&strict).contains("no tests match the selection"));
    let listed = success(w.run(&["test", "--", "--list", "--ignored"]));
    assert_eq!(String::from_utf8_lossy(&listed.stdout), "ignored: test\n");
}

#[cfg(unix)]
#[test]
fn test_failures_show_separate_spooled_streams() {
    use std::os::unix::fs::PermissionsExt;

    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"harness\"\n");
    w.write(
        "src/lib.prvb",
        "#[test] fn exits() {} #[test] fn passes() {} #[test] fn reports() {} #[test] fn stalls() {}",
    );
    w.write(
        "fake-cc",
        r#"#!/bin/sh
while [ "$1" != -o ]; do shift; done
if [ "${NO_TEST_EXECUTABLE:-}" ]; then exit 0; fi
cat >"$2" <<'CHILD'
#!/bin/sh
if [ "${PROVERB_TEST_PASS_ONLY:-}" ]; then
  echo 'hidden passing output'
  printf '%sP\n' "$3" >"$2"
  exit 0
fi
case "$1" in
  0) echo 'exited on stderr' >&2; exit 13 ;;
  1) echo 'hidden passing output'; printf '%sP\n' "$3" >"$2" ;;
  2) echo 'reported on stdout'; printf '%8200s' '' ; echo 'hidden tail'
     echo 'reported on stderr' >&2; printf '%sF\007\000\000\000' "$3" >"$2" ;;
  3) echo 'started before timeout'; while :; do :; done ;;
esac
CHILD
chmod +x "$2"
"#,
    );
    let cc = w.0.join("fake-cc");
    fs::set_permissions(&cc, fs::Permissions::from_mode(0o755)).unwrap();
    let output = w
        .command(&["test", "--", "--test-threads", "2", "--timeout", "2s"])
        .env("CC", &cc)
        .output()
        .unwrap();
    assert!(!output.status.success(), "{}", text(&output));
    let log = String::from_utf8_lossy(&output.stdout);
    for expected in [
        "exits ... FAILED (exit status: 13)\n  stderr:\nexited on stderr",
        "passes ... ok",
        "reports ... FAILED (error code 7)\n  stdout:\nreported on stdout",
        "[stdout truncated]\n  stderr:\nreported on stderr",
        "stalls ... FAILED (timeout)\n  stdout:\nstarted before timeout",
    ] {
        assert!(log.contains(expected), "missing {expected:?}\n{log}");
    }
    assert!(!log.contains("hidden"));
    assert!(!log.contains("[stderr truncated]"));

    for flag in ["--show-output", "--nocapture"] {
        let visible = success(
            w.command(&["test", "passes", "--", flag])
                .env("CC", &cc)
                .env("PROVERB_TEST_PASS_ONLY", "1")
                .output()
                .unwrap(),
        );
        assert!(String::from_utf8_lossy(&visible.stdout).contains("hidden passing output"));
    }

    let output = w
        .command(&["test", "passes"])
        .env("CC", &cc)
        .env("NO_TEST_EXECUTABLE", "1")
        .output()
        .unwrap();
    assert!(!output.status.success());
    let diagnostic = text(&output);
    assert!(
        diagnostic.contains("P0903")
            && diagnostic.contains("cannot start test executable")
            && diagnostic.contains("Proverb.toml"),
        "{diagnostic}"
    );
    assert!(output.stdout.is_empty());
}

#[test]
fn into_iterator_is_a_public_name_for_the_same_owning_conversion() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"iteration\"\n");
    let source = r#"use std::IntoIterator;
use std::iter::{Consume, Iterator};
use std::option::Option;
struct Values {}
pub struct Cursor {}
impl Iterator for Cursor {
    type Item = u32;
    type Needs = ();
    fn next(&mut self) -> Option<u32> needs(&()) { Option::None }
}
impl IntoIterator for Values {
    type IntoIter = Cursor;
    fn into_iter(self) -> Cursor { Cursor {} }
}
fn convert(v: Values) -> Cursor { <Values as Consume>::into_iter(v) }
fn visit(v: Values) { for n in v { let item: u32 = n; } }
fn main() -> u32 { 42 }
"#;
    w.write("src/main.prvb", source);
    success(w.run(&["typecheck", "."]));
    w.write(
        "src/main.prvb",
        source.replace("let item: u32", "let item: bool"),
    );
    let wrong = w.run(&["typecheck", "."]);
    assert!(
        !wrong.status.success() && text(&wrong).contains("expected `bool`, found `u32`"),
        "{}",
        text(&wrong)
    );
    w.write("src/main.prvb", format!("{source}impl Consume for Values {{ type IntoIter = Cursor; fn into_iter(self) -> Cursor {{ Cursor {{}} }} }}"));
    let overlap = w.run(&["typecheck", "."]);
    assert!(
        !overlap.status.success() && text(&overlap).contains("no unique declared trait evidence"),
        "{}",
        text(&overlap)
    );
}

#[test]
fn tests_call_the_nominal_consuming_report_protocol() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"harness\"\n");
    w.write(
        "src/lib.prvb",
        r#"
use std::test::{IntoTestFailure, Report, Termination, TestResult};

#[derive(!Discard)]
struct Verdict { passed: bool }

impl Termination for Verdict {
    fn report(self) -> Report {
        let Verdict { passed } = self;
        if passed {
            Report::Passed
        } else {
            Report::Failed(IntoTestFailure::into_test_failure(258u32))
        }
    }
}

struct Aborts {}
impl Termination for Aborts {
    fn report(self) -> Report { abort!(); }
}

// The generated identifier cannot replace or call a user declaration.
fn proverb_test_bridge_0() -> u32 { 42u32 }

#[test] fn a_aborts() -> Aborts { Aborts {} }
#[test] fn b_unit() {}
#[test] fn c_code() -> Result<(), u32> { Err(4294967295u32) }
#[test] fn d_custom() -> Verdict { Verdict { passed: false } }
#[test] fn e_nested() -> Result<Verdict, u32> { Ok(Verdict { passed: true }) }
#[test] fn f_identity() -> TestResult { Err(IntoTestFailure::into_test_failure(0u32)) }
#[cfg(test)]
mod nested { #[test] fn private() -> Result<(), u32> { Ok(()) } }
"#,
    );
    success(w.run(&["check"]));
    for profile in ["dev", "release"] {
        let output = w.run(&["test", "--profile", profile, "--", "--test-threads", "1"]);
        assert!(!output.status.success(), "{}", text(&output));
        let log = String::from_utf8_lossy(&output.stdout);
        for line in [
            "a_aborts ... FAILED",
            "b_unit ... ok",
            "c_code ... FAILED (error code 4294967295)",
            "d_custom ... FAILED (error code 258)",
            "e_nested ... ok",
            "f_identity ... FAILED (error code 0)",
            "nested::private ... ok",
        ] {
            assert!(log.contains(line), "{log}\n{}", text(&output));
        }
    }

    w.write(
        "src/lib.prvb",
        r#"
trait Termination { fn report(self) -> u32; }
struct Lookalike {}
impl Termination for Lookalike { fn report(self) -> u32 { 0u32 } }
#[test] fn bad() -> Lookalike { Lookalike {} }
"#,
    );
    let output = w.run(&["test", "--", "--list"]);
    assert!(!output.status.success());
    let diagnostics = text(&output);
    assert!(diagnostics.contains("error[P0904]"), "{diagnostics}");
    assert!(
        diagnostics.contains("std::test::Termination"),
        "{diagnostics}"
    );
    assert!(
        !diagnostics.contains("proverb_test_bridge_"),
        "{diagnostics}"
    );
}

#[test]
fn test_targets_validate_production_and_stop_between_targets() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    fs::create_dir(w.0.join("tests")).unwrap();
    w.write("Proverb.toml", "[package]\nname=\"suite\"\n");
    w.write(
        "src/lib.prvb",
        "pub fn value() -> u32 { 1u32 }\n\
        #[test] fn aborts() { assert(false); }\n\
        #[test] fn later_in_unit_target() {}\n",
    );
    w.write(
        "tests/integration.prvb",
        "#[test] fn integration() { assert(suite::value() == 1u32); }",
    );
    let output = w.run(&["test", "--", "--test-threads", "1"]);
    let log = String::from_utf8_lossy(&output.stdout);
    assert!(
        !output.status.success()
            && log.contains("later_in_unit_target ... ok")
            && !log.contains("integration ..."),
        "{log}\n{}",
        text(&output)
    );
    let output = w.run(&["test", "--no-fail-fast"]);
    let log = String::from_utf8_lossy(&output.stdout);
    assert!(
        !output.status.success() && log.contains("integration ... ok"),
        "{log}\n{}",
        text(&output)
    );
    success(w.run(&["test", "--test", "integration"]));
    w.write(
        "src/lib.prvb",
        "#[cfg(not(test))] fn production() { missing(); }\n\
        #[test] fn passing() {}\n",
    );
    let output = w.run(&["test", "--lib", "passing"]);
    assert!(!output.status.success() && text(&output).contains("missing"));
}

#[test]
fn module_imports_preserve_namespaces_and_follow_forward_aliases() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"imports\"\n");
    w.write(
        "src/lib.prvb",
        "
        use alias::{Record as Renamed, inner::{value,}};
        use crate::detail::{self as alias,};
        mod detail {
            pub struct Record {}
            pub fn Record() -> u32 { 10u32 }
            pub mod inner { pub fn value() -> u32 { 4u32 } }
        }
        pub fn check() -> u32 {
            let record = Renamed {};
            Renamed() + value()
        }
        ",
    );
    success(w.run(&["check"]));

    w.write(
        "src/lib.prvb",
        "use crate::again as alias;
         use crate::alias as again;",
    );
    let cycle = w.run(&["check"]);
    assert!(!cycle.status.success() && text(&cycle).contains("cannot resolve"));
}

#[test]
fn public_reexports_keep_private_paths_and_dependencies_private() {
    let w = Workspace::new();
    for dir in ["consumer/src", "provider/src", "wire/src"] {
        fs::create_dir_all(w.0.join(dir)).unwrap();
    }
    w.write(
        "consumer/Proverb.toml",
        "[package]\nname = \"consumer\"\n[dependencies]\nprovider = {path = \"../provider\", public = true}\n",
    );
    w.write(
        "provider/Proverb.toml",
        "[package]\nname = \"provider\"\n[dependencies]\nwire = {path = \"../wire\"}\n",
    );
    w.write("wire/Proverb.toml", "[package]\nname = \"wire\"\n");
    w.write(
        "wire/src/lib.prvb",
        "pub struct Data {} pub trait Read { fn read(&self) -> u32; }",
    );
    let public = "
        mod detail {
            pub struct Number { pub value: u32 }
            pub fn make() -> Number { Number { value: 7u32 } }
        }
        pub use crate::detail::{Number, make};
    ";
    w.write("provider/src/lib.prvb", public);
    w.write(
        "consumer/src/lib.prvb",
        "pub fn make() -> provider::Number { provider::make() }",
    );
    success(w.run(&["check", "consumer"]));

    w.write(
        "consumer/src/lib.prvb",
        "fn hidden() { let x = provider::detail::make(); }",
    );
    let hidden = w.run(&["check", "consumer"]);
    assert!(!hidden.status.success() && text(&hidden).contains("module `detail` is private"));

    w.write(
        "provider/src/lib.prvb",
        "mod detail { pub(crate) struct Number {} }
         pub use crate::detail::Number;",
    );
    let widening = w.run(&["check", "provider"]);
    assert!(!widening.status.success() && text(&widening).contains("would widen the visibility"));

    w.write("provider/src/lib.prvb", "pub use wire::Data;");
    let direct = w.run(&["check", "provider"]);
    assert!(!direct.status.success() && text(&direct).contains("exposes a private dependency"));

    w.write("provider/src/lib.prvb", "pub use wire::Data as _;");
    success(w.run(&["check", "provider"]));
    w.write("provider/src/lib.prvb", "pub use wire::Read as _;");
    let anonymous = w.run(&["check", "provider"]);
    assert!(
        !anonymous.status.success()
            && text(&anonymous).contains("re-export of `Read` exposes a private dependency"),
        "{}",
        text(&anonymous)
    );

    w.write(
        "provider/src/lib.prvb",
        "mod detail { pub fn get() -> wire::Data { wire::Data {} } }
         pub use crate::detail::get;",
    );
    let signature = w.run(&["check", "provider"]);
    assert!(!signature.status.success() && text(&signature).contains("from a private dependency"));
}

#[test]
fn glob_imports_deduplicate_and_only_diagnose_used_ambiguity() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"globs\"\n");
    w.write(
        "src/lib.prvb",
        "
        mod a { pub fn only() -> u32 { 1u32 } pub use crate::b::*; }
        mod b { pub use crate::a::*; }
        use crate::{a::*, b::*};
        fn one() -> u32 { only() }
    ",
    );
    success(w.run(&["check"]));

    let declarations = "
        mod a { pub fn value() -> u32 { 1u32 } pub(crate) fn local() {} fn hidden() {} }
        mod b { pub use crate::a::*; }
        mod c { pub fn value() -> u32 { 2u32 } }
        mod empty_a { pub use crate::empty_b::*; }
        mod empty_b { pub use crate::empty_a::*; }
        pub use crate::{a::*, b::*, c::*};
    ";
    w.write(
        "src/lib.prvb",
        format!("{declarations} fn ok() {{ local(); }}"),
    );
    success(w.run(&["check"]));

    w.write(
        "src/lib.prvb",
        format!("{declarations} fn bad() -> u32 {{ value() }}"),
    );
    let ambiguous = w.run(&["check"]);
    assert!(!ambiguous.status.success() && text(&ambiguous).contains("`value` is ambiguous"));

    w.write(
        "src/lib.prvb",
        format!("{declarations} use crate::a::value; fn ok() -> u32 {{ value() }}"),
    );
    success(w.run(&["check"]));

    w.write(
        "src/lib.prvb",
        format!("{declarations} fn bad() {{ hidden(); }}"),
    );
    let hidden = w.run(&["check"]);
    assert!(!hidden.status.success() && text(&hidden).contains("hidden"));

    w.write("src/lib.prvb", "use crate::*;");
    let self_glob = w.run(&["check"]);
    assert!(!self_glob.status.success() && text(&self_glob).contains("cannot import itself"));
}

#[test]
fn block_imports_are_lexical_and_visible_before_their_written_position() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"lexical\"\n");
    let source = "
        mod a { pub fn pick() -> u32 { 2u32 } }
        mod b { pub fn pick() -> u32 { 3u32 } }
        use crate::a::pick;
        fn main() -> u32 {
            let before = pick();
            use crate::b::pick;
            let nested = { use crate::a::pick; pick() };
            pub use crate::b::pick as exposed;
            before + nested + exposed()
        }
    ";
    w.write("src/main.prvb", source);
    let result = w.run(&["run"]);
    assert_eq!(result.status.code(), Some(8), "{}", text(&result));

    w.write(
        "src/main.prvb",
        format!("{source} fn outside() -> u32 {{ exposed() }}"),
    );
    let escaped = w.run(&["check"]);
    assert!(!escaped.status.success() && text(&escaped).contains("exposed"));

    w.write(
        "src/main.prvb",
        "mod a { pub fn pick() {} }
        fn main() { fn pick() {} use crate::a::pick; }",
    );
    let conflict = w.run(&["check"]);
    assert!(!conflict.status.success() && text(&conflict).contains("already a name in this block"));

    w.write(
        "src/main.prvb",
        "fn main() { let local = 1u32; use local as alias; }",
    );
    let capture = w.run(&["check"]);
    assert!(
        !capture.status.success()
            && text(&capture).contains("cannot resolve `local` in this import")
    );
}

#[test]
fn trait_methods_require_lexical_access_and_inherent_methods_take_precedence() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"methods\"\n");
    let declarations = "
        mod values {
            pub struct Data {}
            pub trait A { fn n(&self) -> u32; }
            pub trait B { fn n(&self) -> u32; }
            impl A for Data { fn n(&self) -> u32 { 1u32 } }
            impl B for Data { fn n(&self) -> u32 { 2u32 } }
        }
        mod extensions { pub use crate::values::A as _; }
    ";
    w.write(
        "src/lib.prvb",
        format!("{declarations} use crate::values as v; fn read(d: &v::Data) -> u32 {{ d.n() }}"),
    );
    let missing = w.run(&["check"]);
    assert!(!missing.status.success() && text(&missing).contains("is not in scope for method"));

    w.write(
        "src/lib.prvb",
        format!(
            "{declarations} fn read(d: &values::Data) -> u32 {{
             let n = d.n(); use crate::extensions::*; n
         }}"
        ),
    );
    success(w.run(&["check"]));

    w.write(
        "src/lib.prvb",
        format!(
            "{declarations} use crate::values::A as _;
             fn read(d: &values::Data) -> u32 {{ d.n() }}"
        ),
    );
    success(w.run(&["check"]));

    w.write(
        "src/lib.prvb",
        format!(
            "{declarations} use crate::values::{{A as _, B as _}};
             fn read(d: &values::Data) -> u32 {{ d.n() }}"
        ),
    );
    let ambiguous = w.run(&["check"]);
    assert!(!ambiguous.status.success() && text(&ambiguous).contains("2 methods named `n`"));

    w.write(
        "src/lib.prvb",
        format!(
            "{declarations} use crate::values::{{A as _, B as _}};
             impl crate::values::Data {{ pub fn n(&self) -> u32 {{ 3u32 }} }}
             fn read(d: &values::Data) -> u32 {{ d.n() }}"
        ),
    );
    success(w.run(&["check"]));
}

#[test]
fn anchored_paths_distinguish_dependency_aliases_from_local_modules() {
    let w = Workspace::new();
    for dir in ["app/src", "wire/src"] {
        fs::create_dir_all(w.0.join(dir)).unwrap();
    }
    w.write(
        "app/Proverb.toml",
        "[package]\nname = \"app\"\n[dependencies]\nwire = {path = \"../wire\"}\n",
    );
    w.write("wire/Proverb.toml", "[package]\nname = \"wire\"\n");
    w.write(
        "wire/src/lib.prvb",
        "pub struct Number { pub value: u32 }
         pub fn remote() -> Number { Number { value: 4u32 } }",
    );
    w.write(
        "app/src/main.prvb",
        "
        mod wire { pub fn local() -> u32 { 2u32 } }
        use ::wire::{self as external, Number};
        mod a { pub(crate) mod b {
            pub(crate) fn value() -> u32 { super::super::wire::local() }
        } }
        fn produce() -> ::wire::Number { ::wire::remote() }
        fn another() -> self::Number { external::remote() }
        fn main() -> u32 {
            let ::wire::Number { value } = produce();
            let other = another();
            value + a::b::value() + other.value
        }
        ",
    );
    let result = w.run(&["run", "app"]);
    assert_eq!(result.status.code(), Some(10), "{}", text(&result));

    w.write(
        "app/src/main.prvb",
        "mod wire {} use wire::{::wire}; fn main() {}",
    );
    let invalid = w.run(&["check", "app"]);
    assert!(!invalid.status.success() && text(&invalid).contains("only at the start of its path"));
}

#[test]
fn public_signatures_expose_the_public_fields_and_methods_of_inferred_types() {
    let w = Workspace::new();
    for dir in ["app/src", "wire/src"] {
        fs::create_dir_all(w.0.join(dir)).unwrap();
    }
    w.write(
        "app/Proverb.toml",
        "[package]\nname = \"app\"\n[dependencies]\nwire = {path = \"../wire\"}\n",
    );
    w.write("wire/Proverb.toml", "[package]\nname = \"wire\"\n");
    w.write(
        "wire/src/lib.prvb",
        "pub struct Packet {} pub trait Inspect { fn n(&self) -> u32; }",
    );
    let hidden = "mod detail {
        pub struct Data { pub packet: wire::Packet }
        pub fn new() -> Data { Data {packet: wire::Packet {}} }
    }";
    w.write("app/src/lib.prvb", hidden);
    success(w.run(&["check", "app"]));

    w.write(
        "app/src/lib.prvb",
        format!("{hidden} pub fn public_data() -> detail::Data {{ detail::new() }}"),
    );
    let exposed = w.run(&["check", "app"]);
    assert!(
        !exposed.status.success() && text(&exposed).contains("`Data` exposes `Packet`"),
        "{}",
        text(&exposed)
    );

    let private_storage = hidden.replace("pub packet:", "packet:");
    w.write(
        "app/src/lib.prvb",
        format!("{private_storage} pub fn public_data() -> detail::Data {{ detail::new() }}"),
    );
    success(w.run(&["check", "app"]));

    w.write(
        "app/src/lib.prvb",
        format!(
            "{private_storage}
            pub fn public_data() -> detail::Data {{ detail::new() }}
            mod methods {{
                impl crate::detail::Data {{
                    pub fn packet(&self) -> wire::Packet {{ wire::Packet {{}} }}
                }}
            }}"
        ),
    );
    let method = w.run(&["check", "app"]);
    assert!(
        !method.status.success() && text(&method).contains("`Data` exposes `Packet`"),
        "{}",
        text(&method)
    );

    w.write(
        "app/src/lib.prvb",
        "pub struct Data {}
         mod methods {
             impl wire::Inspect for crate::Data { fn n(&self) -> u32 { 1u32 } }
         }",
    );
    let trait_impl = w.run(&["check", "app"]);
    assert!(
        !trait_impl.status.success()
            && text(&trait_impl).contains("public implementation for `Data`"),
        "{}",
        text(&trait_impl)
    );
}

#[test]
fn trait_qualified_calls_check_explicit_receiver_modes() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"qualified\"\n");
    let source = "
        mod values {
            pub struct S { pub value: u32 }
            pub trait A { fn n(&self) -> u32; }
            pub trait B { fn n(&self) -> u32; }
            pub trait Edit { fn set(&mut self, value: u32); }
            pub trait Family<T> { fn keep(&self, value: T) -> T { value } }
            impl A for S { fn n(&self) -> u32 { self.value } }
            impl B for S { fn n(&self) -> u32 { 2u32 } }
            impl Edit for S { fn set(&mut self, value: u32) { self.value = value; } }
            impl Family<u32> for S {}
        }
        use crate::values::A as Choose;
        use crate::values::S;
        fn forward<T: Choose>(s: &T) -> u32 { Choose::n(&s) }
        fn main() -> u32 {
            let mut s = S { value: 1u32 };
            values::Edit::set(&mut s, 3u32);
            Choose::n(&s) + <S as values::B>::n(&s) +
                values::Family<u32>::keep(&s, 4u32) + forward(&s)
        }
    ";
    w.write("src/main.prvb", source);
    let result = w.run(&["run"]);
    assert_eq!(result.status.code(), Some(12), "{}", text(&result));

    w.write(
        "src/main.prvb",
        source.replace("Choose::n(&s) +", "Choose::n(s) +"),
    );
    let implicit = w.run(&["check"]);
    assert!(
        !implicit.status.success() && text(&implicit).contains("passed by value"),
        "{}",
        text(&implicit)
    );

    w.write(
        "src/main.prvb",
        source.replace("Edit::set(&mut s,", "Edit::set(&s,"),
    );
    let shared = w.run(&["check"]);
    assert!(
        !shared.status.success() && text(&shared).contains("P0202"),
        "{}",
        text(&shared)
    );

    w.write(
        "src/main.prvb",
        format!("{source}\nstruct Other {{}}\nfn bad(s: &Other) -> u32 {{ Choose::n(&s) }}"),
    );
    let missing = w.run(&["check"]);
    assert!(
        !missing.status.success() && text(&missing).contains("does not satisfy `A`"),
        "{}",
        text(&missing)
    );
}

#[test]
fn dependency_exposure_follows_selectable_implementations_and_contracts() {
    let w = Workspace::new();
    for dir in ["api/src", "wire/src"] {
        fs::create_dir_all(w.0.join(dir)).unwrap();
    }
    w.write("wire/Proverb.toml", "[package]\nname = \"wire\"\n");
    w.write(
        "wire/src/lib.prvb",
        "pub struct Packet {}\n
         pub logic fn allowed(n: Nat) -> Prop { n === n }",
    );
    let manifest = "[package]\nname = \"api\"\n[dependencies]\nwire = {path = \"../wire\"";
    w.write("api/Proverb.toml", format!("{manifest}}}\n"));
    let implementation = "
        pub trait Read { type Value; }
        mod hidden {
            pub struct Handle {}
            impl crate::Read for Handle { type Value = wire::Packet; }
        }
    ";
    w.write("api/src/lib.prvb", implementation);
    success(w.run(&["check", "api"]));

    let exposed = format!("{implementation}\npub use self::hidden::Handle;");
    w.write("api/src/lib.prvb", &exposed);
    let reject = w.run(&["check", "api"]);
    let error = text(&reject);
    assert!(!reject.status.success(), "{error}");
    assert!(
        error.contains("error[P0105]") && error.contains("public implementation"),
        "{error}"
    );
    assert!(
        error.contains("`wire` in the manifest for crate `api`"),
        "{error}"
    );

    w.write("api/Proverb.toml", format!("{manifest}, public = true}}\n"));
    success(w.run(&["check", "api"]));

    w.write("api/Proverb.toml", format!("{manifest}}}\n"));
    w.write(
        "api/src/lib.prvb",
        "pub trait Read { type Value; }
         mod hidden { impl crate::Read for (u32, bool) { type Value = wire::Packet; } }",
    );
    let reject = w.run(&["typecheck", "api"]);
    assert!(
        !reject.status.success() && text(&reject).contains("public implementation"),
        "{}",
        text(&reject)
    );

    let contract = "
        mod behind {
            pub fn keep(n: u32) -> (r: u32)
                needs(@(wire::allowed(0))) gives(@(wire::allowed(0))) { n }
            pub fn keep_private(n: u32) -> (r: u32)
                needs(@(wire::allowed(0))) gives(@(wire::allowed(0))) { n }
        }
        pub use crate::behind::keep;
    ";
    w.write("api/src/lib.prvb", contract);
    w.write("api/Proverb.toml", format!("{manifest}}}\n"));
    let reject = w.run(&["check", "api", "--json"]);
    let output = String::from_utf8_lossy(&reject.stdout);
    assert!(!reject.status.success(), "{output}");
    assert_eq!(
        output.lines().filter(|line| line.contains("P0105")).count(),
        1,
        "{output}"
    );
    assert!(
        output.contains("keep") && output.contains("private dependency"),
        "{output}"
    );
    assert!(!output.contains("keep_private"), "{output}");
}

#[test]
fn dependency_exposure_distinguishes_c_layout_and_executable_apis() {
    let w = Workspace::new();
    for dir in ["api/src", "wire/src"] {
        fs::create_dir_all(w.0.join(dir)).unwrap();
    }
    w.write("wire/Proverb.toml", "[package]\nname = \"wire\"\n");
    w.write(
        "wire/src/lib.prvb",
        "#[derive(Copy)] pub extern struct Packet { pub tag: u32 }",
    );
    let manifest = "[package]\nname = \"api\"\n[dependencies]\nwire = {path = \"../wire\"";
    w.write("api/Proverb.toml", format!("{manifest}}}\n"));
    w.write(
        "api/src/main.prvb",
        "pub fn echo(p: wire::Packet) -> wire::Packet { p }\nfn main() {}",
    );
    success(w.run(&["check", "api"]));
    w.write(
        "api/src/main.prvb",
        "pub extern fn echo(p: wire::Packet) -> wire::Packet { p }\nfn main() {}",
    );
    let reject = w.run(&["check", "api"]);
    assert!(
        !reject.status.success()
            && text(&reject).contains("published C signature mentions private dependency wire"),
        "{}",
        text(&reject)
    );

    w.write(
        "api/src/main.prvb",
        "#[derive(Copy)] pub extern struct WireFrame { payload: wire::Packet }\nfn main() {}",
    );
    let reject = w.run(&["check", "api"]);
    assert!(
        !reject.status.success()
            && text(&reject).contains("published C layout mentions private dependency wire"),
        "{}",
        text(&reject)
    );
    w.write("api/Proverb.toml", format!("{manifest}, public = true}}\n"));
    success(w.run(&["check", "api"]));
}

#[test]
fn feature_report_explains_local_forwarded_and_development_requests() {
    let w = Workspace::new();
    for dir in ["app/src", "codec/src"] {
        fs::create_dir_all(w.0.join(dir)).unwrap();
    }
    w.write(
        "app/Proverb.toml",
        r#"[package]
name = "app"
[dependencies]
codec = { path = "../codec", optional = true, default-features = false }
[dev-dependencies]
codec = { path = "../codec", default-features = false, features = ["dev"] }
[features]
default = ["observe"]
observe = ["codec?/logs"]
fast = ["enable"]
enable = ["dep:codec"]
"#,
    );
    w.write("app/src/lib.prvb", "#[test] fn smoke() {}");
    w.write(
        "codec/Proverb.toml",
        "[package]\nname = \"codec\"\n[features]\nlogs = []\ndev = []\n",
    );
    w.write("codec/src/lib.prvb", "");
    let app = w.0.join("app/Proverb.toml");
    let codec = w.0.join("codec/Proverb.toml");
    let output = success(w.run(&["features", "app", "--test", "--json"]));
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    let contexts = &report["contexts"];
    assert_eq!(
        contexts["production"][app.to_str().unwrap()]["features"]["observe"][0],
        json!({"kind":"group","name":"default"}),
    );
    assert!(
        contexts["production"]
            .get(codec.to_str().unwrap())
            .is_none()
    );
    let features = &contexts["test"][codec.to_str().unwrap()]["features"];
    assert_eq!(features["logs"][0]["group"], "observe");
    assert_eq!(features["logs"][0]["table"], "dev-dependencies");
    assert_eq!(features["logs"][0]["weak"], true);
    assert_eq!(features["dev"][0]["table"], "dev-dependencies");

    let output = success(w.run(&["features", "app", "--features", "fast"]));
    let output = String::from_utf8_lossy(&output.stdout);
    assert!(output.contains("selected root --features"), "{output}");
    assert!(output.contains("local group fast"), "{output}");
    assert!(
        output.contains("optional edge activated by enable"),
        "{output}"
    );
    assert!(
        output.contains("group observe forwards codec?/logs via dependencies.codec"),
        "{output}"
    );
}

#[test]
fn package_developer_commands_use_the_same_module_tree_as_build() {
    let w = Workspace::new();
    fs::create_dir_all(w.0.join("src/helpers")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"driver_modules\"\n");
    w.write(
        "src/lib.prvb",
        "mod helpers; pub fn answer() -> u32 { helpers::math::answer() }",
    );
    w.write("src/helpers/mod.prvb", "pub mod math;");
    w.write("src/helpers/math.prvb", "pub fn answer() -> u32 { 42u32 }");
    w.write("src/ignored.prvb", "fn not_a_selected_module(");
    success(w.run(&["parse", "src/lib.prvb"]));
    success(w.run(&["resolve", "src/helpers", "--names"]));
    success(w.run(&["typecheck", "--manifest-path", "Proverb.toml", "--types"]));
    let output = success(w.run(&["elab", "--core"]));
    assert!(serde_json::from_slice::<Value>(&output.stdout).is_ok());
    w.write("src/helpers/mod.prvb", "mod math;");
    let output = w.run(&["resolve", "--json"]);
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stdout).contains("module `math` is private"));
}

#[test]
fn an_executable_can_publish_c_types_through_its_own_library_public_path() {
    let w = Workspace::new();
    for dir in ["app/src", "storage/src"] {
        fs::create_dir_all(w.0.join(dir)).unwrap();
    }
    w.write("storage/Proverb.toml", "[package]\nname = \"storage\"\n");
    w.write(
        "storage/src/lib.prvb",
        "#[derive(Copy)] pub extern struct Table { pub tag: u32 }",
    );
    w.write("app/src/lib.prvb", "pub fn marker() -> u32 { 1u32 }");
    w.write(
        "app/src/main.prvb",
        "pub extern fn echo(value: storage::Table) -> storage::Table { value }
         fn main() {}",
    );
    for (public, expected) in [(true, true), (false, false)] {
        w.write(
            "app/Proverb.toml",
            format!(
                r#"[package]
name = "app"
[lib]
name = "codec"
[lib.dependencies]
storage = {{ path = "../storage", public = {public} }}
[[bin]]
name = "app"
path = "src/main.prvb"
[bin.dependencies]
storage = {{ path = "../storage" }}
"#,
            ),
        );
        let out = w.run(&[
            "build", "app", "--bin", "app", "--emit", "header", "-o", "echo.h",
        ]);
        assert_eq!(out.status.success(), expected, "{}", text(&out));
        if expected {
            let header = fs::read_to_string(w.0.join("echo.h")).unwrap();
            assert!(
                header.contains("echo(") && header.contains("Table"),
                "{header}"
            );
        } else {
            assert!(
                text(&out).contains("published C signature mentions private dependency storage")
            );
        }
    }
}

#[test]
fn git_manifest_constraints_are_checked_before_acquisition() {
    let w = Workspace::new();
    fs::create_dir_all(w.0.join("src")).unwrap();
    w.write("src/lib.prvb", "fn unused() {}");
    for (entry, error) in [
        (
            r#"package = "github.com/acme/toolkit/codec", branch = "main", tag = "codec/v1.0.0""#,
            "select at most one Git",
        ),
        (
            r#"package = "github.com/acme/toolkit/codec", git = "https://github.com/other/toolkit.git""#,
            "does not match the GitHub package authority",
        ),
        (
            r#"package = "github.com/acme/toolkit/codec", subdirectory = "other""#,
            "does not match the GitHub package identity",
        ),
        (
            r#"package = "github.com/acme/toolkit/codec", branch = "main", version = "^1""#,
            "version assertion needs one full version",
        ),
        (
            r#"package = "github.com/acme/toolkit/codec", version = "no version""#,
            "invalid version requirement",
        ),
    ] {
        w.write("Proverb.toml", format!(
            "[package]\nname = \"app\"\n[target.'cfg(any())'.dependencies]\ncodec = {{ {entry} }}\n",
        ));
        let result = w.run(&["check"]);
        assert!(
            !result.status.success() && text(&result).contains(error),
            "{}",
            text(&result)
        );
    }
}

#[test]
fn dependency_edits_follow_cargo_discovery_and_keep_manifest_and_lock_consistent() {
    let w = Workspace::new();
    for package in ["app", "wire"] {
        fs::create_dir_all(w.0.join(package).join("src")).unwrap();
    }
    let root = "[workspace]\nmembers = [\"app\", \"wire\"]\ndefault-members = [\"app\"]\n\
                [workspace.dependencies]\nwire = { path = \"wire\" }\n";
    let app = "# User comment.\n[package]\nname = \"app\" # Keep this comment.\n";
    w.write("Proverb.toml", root);
    w.write("app/Proverb.toml", app);
    w.write("app/src/lib.prvb", "");
    w.write(
        "wire/Proverb.toml",
        "[package]\nname = \"wire\"\n[features]\nfast = []\n",
    );
    w.write("wire/src/lib.prvb", "pub fn answer() -> u32 { 7u32 }");
    let manifest = || fs::read_to_string(w.0.join("app/Proverb.toml")).unwrap();
    let lock = || fs::read_to_string(w.0.join("Proverb.lock")).unwrap();
    let error = w.run(&["add", "wire"]);
    assert!(!error.status.success() && text(&error).contains("virtual workspace root"));
    success(w.run(&[
        "add",
        "-p",
        "app",
        "wire",
        "--features",
        "fast",
        "--dry-run",
    ]));
    assert_eq!(manifest(), app);
    assert!(!w.0.join("Proverb.lock").exists());
    success(w.run(&["add", "-p", "app", "wire", "--features", "fast"]));
    assert!(manifest().starts_with(app));
    assert!(manifest().contains("wire = { workspace = true, features = [\"fast\"] }"));
    assert_eq!(fs::read_to_string(w.0.join("Proverb.toml")).unwrap(), root);

    let before = (manifest(), lock());
    let bad = w.run(&["add", "-p", "app", "wire", "-F", "unknown"]);
    assert!(!bad.status.success() && text(&bad).contains("unknown"));
    assert_eq!(before, (manifest(), lock()));
    let locked = w.run(&["rm", "-p", "app", "wire", "--locked"]);
    assert!(!locked.status.success() && text(&locked).contains("--locked"));
    assert_eq!(before, (manifest(), lock()));

    let from_source = |args: &[&str]| {
        w.command(args)
            .current_dir(w.0.join("app/src"))
            .output()
            .unwrap()
    };
    success(from_source(&[
        "add",
        "--path",
        "../../wire",
        "--dev",
        "--target=cfg(unix)",
        "--rename",
        "test_wire",
    ]));
    assert!(manifest().contains("[target.\"cfg(unix)\".dev-dependencies]"));
    assert!(manifest().contains("test_wire = { path = \"../wire\" }"));
    w.write(
        "app/src/lib.prvb",
        "pub fn value() -> u32 { wire::answer() }",
    );
    success(from_source(&["check", "--locked"]));
    success(from_source(&[
        "rm",
        "test_wire",
        "--dev",
        "--target",
        "cfg(unix)",
    ]));

    success(from_source(&[
        "add",
        "--path",
        "../../wire",
        "--rename",
        "optional_wire",
        "--optional",
    ]));
    let with_features = format!(
        "{}extra = [\"dep:optional_wire\", \"optional_wire?/fast\"]\n",
        manifest()
    );
    w.write("app/Proverb.toml", with_features);
    success(from_source(&["remove", "optional_wire"]));
    assert!(manifest().contains("extra = []"));
    success(from_source(&["check", "--locked"]));
}

#[test]
fn test_filters_and_json_follow_the_rust_test_workflow() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"test_cli\"\n");
    w.write(
        "src/lib.prvb",
        r#"
fn answer() -> u32 { 42u32 }
#[cfg(test)]
mod tests {
    use super::*;
    use std::test::{TestResult, expect};

    #[test]
    fn succeeds() { assert(answer() == 42u32); }

    #[test]
    fn fails() -> TestResult { expect(answer() == 3u32) }

    #[test]
    #[ignore]
    fn ignored() { abort!(); }
}
"#,
    );
    success(w.run(&["check"]));
    let selected = success(w.run(&[
        "test",
        "--release",
        "--lib",
        "--",
        "tests",
        "--skip",
        "fails",
    ]));
    assert_eq!(
        selected.stdout,
        b"test tests::ignored ... ignored\ntest tests::succeeds ... ok\n"
    );
    let list = success(w.run(&["test", "--", "--format=json", "--list"]));
    let events = |output: &Output| -> Vec<Value> {
        String::from_utf8_lossy(&output.stdout)
            .lines()
            .map(|line| serde_json::from_str(line).expect(line))
            .collect()
    };
    let listed = events(&list);
    assert_eq!(listed.len(), 3);
    assert_eq!(listed[1]["name"], "tests::ignored");
    assert_eq!(listed[1]["ignored"], true);
    let failed = w.run(&["test", "tests::fails", "--", "--exact", "--format", "json"]);
    assert!(!failed.status.success(), "{}", text(&failed));
    let results = events(&failed);
    assert_eq!(results[0]["name"], "tests::fails");
    assert_eq!(results[0]["target"]["kind"], "lib");
    assert_eq!(results[0]["code"], 1);
    assert!(results[0]["duration_seconds"].is_number());
    assert_eq!(results[1]["failed"], 1);
    let built = success(w.run(&["test", "--no-run", "--", "--format", "json"]));
    assert_eq!(events(&built)[0]["event"], "built");
    w.write("src/lib.prvb", "");
    for profile in ["dev", "release"] {
        let empty = success(w.run(&[
            "test",
            "--profile",
            profile,
            "--no-run",
            "--",
            "--format",
            "json",
        ]));
        assert_eq!(events(&empty)[0]["event"], "built");
        assert_eq!(events(&empty)[0]["selected"], 0);
    }
}

#[test]
fn dependency_trust_checks_each_edge_before_reusing_a_build() {
    let w = Workspace::new();
    for name in ["app", "sensors", "board_hal"] {
        fs::create_dir_all(w.0.join(name).join("src")).unwrap();
    }
    w.write(
        "app/src/lib.prvb",
        "pub fn sample() -> u32 { sensors::sample() }",
    );
    w.write(
        "sensors/src/lib.prvb",
        "pub fn sample() -> u32 { board_hal::sample() }",
    );
    let leaf = |source, version: &str| {
        w.write(
            "board_hal/Proverb.toml",
            format!("[package]\nname = \"board_hal\"\nversion = {version:?}\n"),
        );
        w.write("board_hal/src/lib.prvb", source);
    };
    let app = |trusted: &str| {
        w.write(
            "app/Proverb.toml",
            format!(
                "[package]\nname = \"app\"\n[dependencies]\nsensors = {{path = \"../sensors\"{trusted}}}"
            ),
        );
    };
    let sensors = |trusted: &str| {
        w.write(
            "sensors/Proverb.toml",
            format!(
                "[package]\nname = \"sensors\"\nversion = \"2.0.0\"\n[dependencies]\nboard_hal = {{path = \"../board_hal\"{trusted}}}"
            ),
        );
    };
    let check = || w.run(&["check", "app", "--json"]);
    let trust_error = |output: Output, owner: &str, message: &str| {
        assert!(!output.status.success());
        let report: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(report["code"], "P0905", "{report}");
        assert!(
            report["file"].as_str().unwrap().ends_with(owner),
            "{report}"
        );
        let reason = report["message"].as_str().unwrap();
        for detail in [message, "app -> sensors -> board_hal", "clock"] {
            assert!(reason.contains(detail), "{reason}");
        }
    };
    let clean = "pub fn sample() -> u32 { 42u32 }";
    let trusted = r#"
use "time.h" { trusted "matches the documented clock interface" fn clock() -> i64; }
pub fn sample() -> u32 { 42u32 }
"#;
    app("");
    sensors("");
    leaf(clean, "1.4.2");
    success(check());

    leaf(trusted, "1.4.2");
    trust_error(check(), "app/Proverb.toml", "[dependencies].sensors");
    app(", trusted = \"=2.0.0\"");
    trust_error(check(), "sensors/Proverb.toml", "[dependencies].board_hal");
    sensors(", trusted = \"=1.4.2\"");
    success(check());
    let warm = success(w.run(&["check", "app", "--timings"]));
    assert_reuse(&warm, "frontend", 1, 0);

    leaf(trusted, "1.4.3");
    trust_error(check(), "sensors/Proverb.toml", "resolved version 1.4.3");
    sensors(", trusted = \">=1.4.2, <1.5.0\"");
    success(check());
    success(w.run(&["check", "app", "--frozen"]));

    app("");
    trust_error(check(), "app/Proverb.toml", "[dependencies].sensors");
    app(", trusted = \"=2.0.0\"");
    w.write("board_hal/Proverb.toml", "[package]\nname = \"board_hal\"");
    trust_error(check(), "sensors/Proverb.toml", "no version");
}

#[test]
fn trust_approvals_follow_active_optional_edges_and_cannot_come_from_workspace_defaults() {
    let w = Workspace::new();
    for name in ["app", "hal", "alternate"] {
        fs::create_dir_all(w.0.join(name).join("src")).unwrap();
    }
    w.write(
        "Proverb.toml",
        "[workspace]\nmembers = [\"app\", \"hal\"]\n[workspace.dependencies]\nhal = {path = \"hal\"}",
    );
    w.write(
        "app/Proverb.toml",
        "[package]\nname=\"app\"\n[dependencies]\nhal={workspace=true, optional=true}\n[features]\nuse_hal=[\"dep:hal\"]",
    );
    w.write("app/src/lib.prvb", "pub fn run() {}");
    w.write(
        "hal/Proverb.toml",
        "[package]\nname=\"hal\"\nversion=\"1.4.2\"\n[features]\nforeign=[]",
    );
    w.write(
        "hal/src/lib.prvb",
        r#"
#[cfg(feature = "foreign")]
mod runtime {
    use "time.h" { trusted "matches the documented clock interface" fn clock() -> i64; }
}
pub fn run() {}
"#,
    );
    success(w.run(&["check", "-p", "app", "--threads", "1"]));
    success(w.run(&["check", "-p", "app", "--features", "use_hal"]));
    success(w.run(&["add", "-p", "app", "hal", "-F", "foreign"]));
    success(w.run(&["check", "-p", "app"]));
    let missing = w.run(&["check", "-p", "app", "--features", "use_hal"]);
    assert!(
        !missing.status.success() && text(&missing).contains("P0905"),
        "{}",
        text(&missing)
    );
    success(w.run(&["add", "-p", "app", "hal", "--trusted", "^1.4"]));
    success(w.run(&["check", "-p", "app", "--features", "use_hal"]));

    // Retargeting an alias must not carry over approval for a different package.
    w.write(
        "alternate/Proverb.toml",
        "[package]\nname=\"alternate\"\nversion=\"1.4.2\"\n[features]\nforeign=[]",
    );
    w.write(
        "alternate/src/lib.prvb",
        fs::read(w.0.join("hal/src/lib.prvb")).unwrap(),
    );
    success(w.run(&["add", "-p", "app", "--path", "alternate", "--rename", "hal"]));
    let manifest = fs::read_to_string(w.0.join("app/Proverb.toml")).unwrap();
    assert!(!manifest.contains("trusted"), "{manifest}");
    let missing = w.run(&["check", "-p", "app", "--features", "use_hal"]);
    assert!(
        !missing.status.success() && text(&missing).contains("P0905"),
        "{}",
        text(&missing)
    );

    w.write(
        "Proverb.toml",
        "[workspace]\nmembers=[\"app\",\"hal\"]\n[workspace.dependencies]\nhal={path=\"hal\", trusted=\"=1.4.2\"}",
    );
    w.write(
        "app/Proverb.toml",
        "[package]\nname=\"app\"\n[dependencies]\nhal={workspace=true}",
    );
    let invalid = w.run(&["check", "-p", "app"]);
    assert!(!invalid.status.success() && text(&invalid).contains("member's dependency entry"));
}

#[test]
fn dependency_trust_is_enforced_for_run_and_for_test_only_edges() {
    let w = Workspace::new();
    fs::create_dir_all(w.0.join("app/src")).unwrap();
    fs::create_dir_all(w.0.join("hal/src")).unwrap();
    w.write(
        "hal/Proverb.toml",
        "[package]\nname=\"hal\"\nversion=\"1.4.2\"",
    );
    w.write(
        "hal/src/lib.prvb",
        r#"
use "time.h" { trusted "matches the documented clock interface" fn clock() -> i64; }
pub fn value() -> u32 { 42u32 }
"#,
    );
    w.write("app/src/main.prvb", "fn main() {}");
    w.write(
        "app/src/lib.prvb",
        "#[test] fn test_value() { assert(hal::value() == 42u32); }",
    );
    let manifest = |table: &str, approval: &str| {
        w.write(
            "app/Proverb.toml",
            format!("[package]\nname=\"app\"\n[{table}]\nhal={{path=\"../hal\"{approval}}}"),
        );
    };
    manifest("dev-dependencies", "");
    success(w.run(&["check", "app", "--lib"]));
    let missing = w.run(&[
        "test",
        "--manifest-path",
        "app/Proverb.toml",
        "--lib",
        "--no-run",
    ]);
    assert!(!missing.status.success() && text(&missing).contains("[dev-dependencies].hal"));
    manifest("dev-dependencies", ", trusted = \"=1.4.2\"");
    success(w.run(&["test", "--manifest-path", "app/Proverb.toml", "--lib"]));

    w.write(
        "app/src/main.prvb",
        "fn main() { assert(hal::value() == 42u32); }",
    );
    manifest("dependencies", "");
    let missing = w.run(&["run", "app", "--bin", "app"]);
    assert!(!missing.status.success() && text(&missing).contains("P0905"));
    manifest("dependencies", ", trusted = \"=1.4.2\"");
    success(w.run(&["run", "app", "--bin", "app"]));

    // Approval cannot supply a foreign runtime binding.
    w.write(
        "hal/src/lib.prvb",
        r#"
use "time.h" { trusted "matches the documented clock interface" fn clock() -> i64; }
pub fn value() -> u32 { if clock() == 0i64 { 0u32 } else { 42u32 } }
"#,
    );
    let unsupported = w.run(&["check", "app", "--bin", "app"]);
    assert!(
        !unsupported.status.success()
            && text(&unsupported)
                .contains("a trusted C import without a validated runtime binding"),
        "{}",
        text(&unsupported),
    );
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn native_object_list_replays_checked_builds_and_audits_order() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"order\"\n");
    w.write(
        "src/main.prvb",
        "mod answer; fn main() -> u32 { answer::value() }",
    );
    w.write("src/answer.prvb", "pub fn value() -> u32 { 7u32 }");
    let args = ["build", "-o", "image", "--timings-json", "timings.json"];
    let stages = || {
        let report: Value =
            serde_json::from_slice(&fs::read(w.0.join("timings.json")).unwrap()).unwrap();
        report["stages"].as_array().unwrap().clone()
    };
    success(w.run(&args));
    assert!(stages().iter().any(|s| s["stage"] == "erase"));
    let original = fs::read(w.0.join("image")).unwrap();
    success(w.run(&args));
    let warm = stages();
    assert!(
        warm.iter()
            .any(|s| s["stage"] == "native-object-list" && s["reused"] == 1)
    );
    assert!(
        !warm
            .iter()
            .any(|s| s["stage"] == "erase" || s["stage"] == "backend-prepare")
    );
    assert_eq!(fs::read(w.0.join("image")).unwrap(), original);

    let artifact = |pattern| {
        glob::glob(w.0.join(pattern).to_str().unwrap())
            .unwrap()
            .next()
            .unwrap()
            .unwrap()
    };
    let object = artifact("target/proverb-cache/native-v1/*/module-objects/*.o");
    fs::write(&object, "damaged object").unwrap();
    success(w.run(&args));
    assert!(stages().iter().any(|s| s["stage"] == "erase"));
    assert_eq!(fs::read(w.0.join("image")).unwrap(), original);

    let record = artifact("target/proverb-cache/native-v1/*/states/dev-executable-objects-v1/*");
    let receipt = fs::read(&record).unwrap();
    let cache = record.ancestors().nth(3).unwrap();
    let blob = |digest: &[u8; 32]| {
        cache
            .join("blobs")
            .join(blake3::Hash::from(*digest).to_hex().as_str())
    };
    let objects = fs::read(blob(receipt[32..64].try_into().unwrap())).unwrap();
    let (records, trailing) = objects.as_chunks::<64>();
    assert!(trailing.is_empty());
    let wrong: Vec<_> = records.iter().rev().flatten().copied().collect();
    assert_ne!(wrong, objects);
    let digest = blake3::hash(&wrong);
    fs::write(blob(digest.as_bytes()), wrong).unwrap();
    let mut forged = receipt[..32].to_vec();
    forged.extend_from_slice(digest.as_bytes());
    forged.extend_from_slice(blake3::hash(&forged).as_bytes());
    fs::write(record, forged).unwrap();
    let verified = w.run(&["build", "-o", "image", "--verify-incremental"]);
    assert!(!verified.status.success());
    assert!(
        text(&verified).contains("cached native object list disagrees"),
        "{}",
        text(&verified)
    );
    assert_eq!(fs::read(w.0.join("image")).unwrap(), original);
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn module_receipts_bind_input_keys_and_verify_the_recorded_object() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"receipts\"\n");
    w.write(
        "src/main.prvb",
        "mod answer; fn main() -> u32 { answer::value() }",
    );
    w.write("src/answer.prvb", "pub fn value() -> u32 { 7u32 }");
    let args = ["build", "-o", "image"];
    success(w.run(&args));
    let paths: Vec<_> = glob::glob(
        w.0.join("target/proverb-cache/native-v1/*/module-keys/*")
            .to_str()
            .unwrap(),
    )
    .unwrap()
    .map(|p| p.unwrap())
    .collect();
    let victim = &paths[0];
    let original = fs::read(victim).unwrap();
    let other = paths
        .iter()
        .map(|p| fs::read(p).unwrap())
        .find(|r| r[32..64] != original[32..64])
        .unwrap();
    // An intact record copied from another path must self-heal on ordinary builds.
    fs::write(victim, &other).unwrap();
    success(w.run(&args));
    assert_eq!(fs::read(victim).unwrap(), original);
    assert_eq!(
        Command::new(w.0.join("image")).status().unwrap().code(),
        Some(7)
    );
    // Even a well-formed mapping can name the wrong object if the producer
    // has a keying bug. The independent replay must still detect that.
    let mut forged = original[..32].to_vec();
    forged.extend_from_slice(&other[32..64]);
    forged.extend_from_slice(blake3::hash(&forged).as_bytes());
    fs::write(victim, forged).unwrap();
    let bad = w.run(&["build", "-o", "image", "--verify-incremental"]);
    assert!(!bad.status.success());
    assert!(
        text(&bad).contains("fresh native object disagree"),
        "{}",
        text(&bad)
    );
    assert_eq!(
        Command::new(w.0.join("image")).status().unwrap().code(),
        Some(7)
    );
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn native_stencils_survive_module_and_function_insertion() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"stencils\"\n");
    w.write(
        "src/main.prvb",
        "mod tail; fn main() -> u32 { tail::value() }",
    );
    let tail = "fn a() -> u32 { 2u32 } fn b() -> u32 { 4u32 } fn c() -> u32 { 8u32 }";
    w.write(
        "src/tail.prvb",
        format!("{tail} pub fn value() -> u32 {{ a() + b() + c() }}"),
    );
    let args = ["run", "--verify-incremental", "--timings"];
    let cold = w.run(&args);
    assert_eq!(cold.status.code(), Some(14), "{}", text(&cold));

    let archives = |stage| -> std::collections::BTreeSet<_> {
        let namespace = if stage == "lowered-body" {
            "lowered-v1"
        } else {
            "typed-v1"
        };
        let pattern =
            w.0.join(format!("target/proverb-cache/{namespace}/*/{stage}/m-*"));
        glob::glob(pattern.to_str().unwrap())
            .unwrap()
            .map(|path| path.unwrap())
            .collect()
    };
    let stages = ["module-signatures", "typed-body", "lowered-body"];
    let before = stages.map(archives);
    let archive_slots = |path: &PathBuf| {
        let bytes = fs::read(path).unwrap();
        let mut offset = 0;
        let mut slots = std::collections::BTreeSet::new();
        while offset < bytes.len() - 32 {
            let slot = u64::from_le_bytes(bytes[offset..offset + 8].try_into().unwrap());
            let size = u64::from_le_bytes(bytes[offset + 40..offset + 48].try_into().unwrap());
            slots.insert(slot);
            offset += 48 + size as usize;
        }
        assert_eq!(offset, bytes.len() - 32);
        slots
    };
    let slot_count = |paths: &std::collections::BTreeSet<PathBuf>| {
        paths
            .iter()
            .map(|path| archive_slots(path).len())
            .sum::<usize>()
    };
    let before_slots = [slot_count(&before[1]), slot_count(&before[2])];

    w.write(
        "src/main.prvb",
        "mod first; mod tail; fn main() -> u32 { first::one() + tail::value() }",
    );
    w.write("src/first.prvb", "pub fn one() -> u32 { 1u32 }");
    w.write("src/tail.prvb", format!("fn extra() -> u32 {{ 16u32 }} {tail} pub fn value() -> u32 {{ extra() + a() + b() + c() }}"));
    let edited = w.run(&args);
    assert_eq!(edited.status.code(), Some(31), "{}", text(&edited));
    assert_eq!(
        slot_count(&before[1]),
        before_slots[0] + 1,
        "typed body buckets"
    );
    assert_eq!(
        slot_count(&before[2]),
        before_slots[1] + 1,
        "lowered body buckets"
    );
    for (stage, paths) in stages.into_iter().zip(before) {
        let after = archives(stage);
        assert!(!paths.is_empty());
        assert!(paths.is_subset(&after), "{stage} archive names changed");
        assert_eq!(after.len(), paths.len() + 1, "{stage}");
    }
    assert_eq!(reuse_counts(&edited, "native-object").0, 0);
    assert!(
        reuse_counts(&edited, "native-functions").0 >= 3,
        "{}",
        text(&edited)
    );
}

#[test]
fn scalar_bodies_rebind_direct_calls_after_module_insertion() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"scalar_replay\"\n");
    w.write(
        "src/main.prvb",
        "mod middle; mod tail; fn main() -> u32 { middle::value() }",
    );
    let middle = |module| {
        w.write(
            "src/middle.prvb",
            format!("use super::{module}::id as pick; pub fn value() -> u32 {{ if true {{ pick(7u32) }} else {{ 8u32 }} }}"),
        );
    };
    middle("tail");
    w.write("src/tail.prvb", "pub fn id(x: u32) -> u32 { x }");
    let args = ["run", "--verify-incremental", "--timings"];
    assert_eq!(w.run(&args).status.code(), Some(7));
    w.write(
        "src/main.prvb",
        "mod earlier; mod middle; mod tail; fn main() -> u32 { middle::value() }",
    );
    w.write("src/earlier.prvb", "pub fn id(x: u32) -> u32 { x + 12u32 }");
    let inserted = w.run(&args);
    assert_eq!(inserted.status.code(), Some(7), "{}", text(&inserted));
    for stage in ["typed-body", "lowered-body"] {
        assert!(reuse_counts(&inserted, stage).0 >= 3, "{}", text(&inserted));
    }
    middle("earlier");
    let rebound = w.run(&args);
    assert_eq!(rebound.status.code(), Some(19), "{}", text(&rebound));
    middle("tail");

    w.write(
        "src/tail.prvb",
        "pub fn id(x: bool) -> u32 { if x { 1u32 } else { 0u32 } }",
    );
    let bad = w.run(&args);
    assert!(!bad.status.success());
    assert!(text(&bad).contains("expected `bool`"), "{}", text(&bad));
    w.write("src/tail.prvb", "pub fn id(x: u32) -> u32 { x }");
    let restored = w.run(&args);
    assert_eq!(restored.status.code(), Some(7), "{}", text(&restored));
}

#[test]
fn scalar_replay_survives_adding_an_unrelated_dependency() {
    let w = Workspace::new();
    for (name, value) in [
        ("app", 0),
        ("first", 20),
        ("original", 7),
        ("replacement", 9),
    ] {
        fs::create_dir_all(w.0.join(name).join("src")).unwrap();
        if name != "app" {
            w.write(
                format!("{name}/Proverb.toml").as_str(),
                format!("[package]\nname = \"{name}\"\n"),
            );
            w.write(
                format!("{name}/src/lib.prvb").as_str(),
                format!("pub fn value() -> u32 {{ {value}u32 }}"),
            );
        }
    }
    w.write(
        "app/src/main.prvb",
        "fn adjust(x: u32) -> u32 { x + 1u32 } fn main() -> u32 { adjust(zz::value()) }",
    );
    let manifest = |dependency, first| {
        w.write("app/Proverb.toml", format!("[package]\nname = \"app\"\n[dependencies]\n{first}zz = {{ path = \"../{dependency}\" }}\n"));
    };
    let args = [
        "run",
        "--manifest-path",
        "app/Proverb.toml",
        "--verify-incremental",
        "--timings",
    ];
    manifest("original", "");
    let cold = w.run(&args);
    assert_eq!(cold.status.code(), Some(8), "{}", text(&cold));

    let extra = "aa = { path = \"../first\" }\n";
    manifest("original", extra);
    let inserted = w.run(&args);
    assert_eq!(inserted.status.code(), Some(8), "{}", text(&inserted));
    for stage in ["typed-body", "lowered-body"] {
        assert_eq!(reuse_counts(&inserted, stage).0, 3, "{}", text(&inserted));
    }
    manifest("replacement", extra);
    let rebound = w.run(&args);
    assert_eq!(rebound.status.code(), Some(10), "{}", text(&rebound));
    for stage in ["typed-body", "lowered-body"] {
        assert_eq!(reuse_counts(&rebound, stage).0, 2, "{}", text(&rebound));
    }
}

#[test]
fn shifted_generic_proof_plans_match_fresh_compilation() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"proof_nodes\"\n");
    for (index, fixture) in [
        include_str!("../../elab/tests/generic-concrete-certificates.prvb"),
        include_str!("../../elab/tests/generic-overwrite.prvb"),
    ]
    .into_iter()
    .enumerate()
    {
        let check = |prefix: &str| {
            w.write(
                "src/lib.prvb",
                format!("fn earlier{index}() -> u32 {{ {prefix} }}\n{fixture}"),
            );
            success(w.run(&["check", "--verify-incremental", "--timings"]))
        };
        let cold = reuse_counts(&check("0u32"), "lowered-body");
        let total = cold.0 + cold.1;
        for body in ["let z = 0u32; z", "(0u32)"] {
            assert_reuse(&check(body), "lowered-body", total - 1, 1);
        }
    }
}

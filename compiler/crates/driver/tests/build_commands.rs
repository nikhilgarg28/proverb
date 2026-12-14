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
        // Scripts keep their lock and build output in this per-user cache.
        c.current_dir(&self.0)
            .env("PROVERB_CACHE_DIR", self.cache())
            .args(args);
        c
    }
    fn cache(&self) -> PathBuf {
        self.0.with_extension("cache")
    }
}
impl Drop for Workspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
        let _ = fs::remove_dir_all(self.cache());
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
fn chapter13_library_publishes_only_public_extern_functions() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        "pub extern fn decrement(n: u32) -> u32 { if n > 0 { n - 1 } else { 0 } }
         extern fn hidden() -> u32 { 2 }
         pub fn ordinary() -> u32 { 3 }",
    );
    success(w.run(&[
        "build",
        "main.prvb",
        "--chapter13",
        "--emit",
        "header",
        "-o",
        "lib.h",
    ]));
    let header = fs::read_to_string(w.0.join("lib.h")).unwrap();
    assert!(header.contains("decrement("), "{header}");
    assert!(
        !header.contains("hidden") && !header.contains("ordinary"),
        "{header}"
    );
    w.write(
        "call.c",
        "#include \"lib.h\"\nint main(void) { return decrement(43) != 42 || decrement(0) != 0; }",
    );
    for backend in backends() {
        success(w.run(&[
            "build",
            "main.prvb",
            "--chapter13",
            "--backend",
            backend,
            "--profile",
            "release",
            "--emit",
            "obj",
            "-o",
            "lib.o",
        ]));
        success(
            Command::new("cc")
                .current_dir(&w.0)
                .args(["call.c", "lib.o", "-o", "call"])
                .output()
                .unwrap(),
        );
        success(Command::new(w.0.join("call")).output().unwrap());
    }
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
    let source = "fn main() -> u32 { let n = 42u32; using n.lend() as r { r.get() } }";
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
        "mod seed; fn main() -> u32 { let n = seed::value(); using n.lend() as r { r.get() } }",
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
                for name in ["erase", "backend-prepare", "link"] {
                    assert!(stages.iter().any(|s| s["stage"] == name), "{timing}");
                }
                // Only the C backend runs a C compiler; a native backend
                // reports its own stages.
                let compile = stages
                    .iter()
                    .find(|s| s["stage"] == "c-compile")
                    .map_or(0.0, |s| s["ms"].as_f64().unwrap());
                assert_eq!(compile == 0.0, backend != "c", "{timing}");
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
        // the errors, after any warning (an unused `x`)
        let codes: Vec<Value> = String::from_utf8_lossy(&out.stdout)
            .lines()
            .map(|l| serde_json::from_str::<Value>(l).unwrap())
            .filter(|d| d["severity"] != "warning")
            .map(|d| d["code"].clone())
            .collect();
        assert_eq!(codes, ["P0902"], "{source}");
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
fn unused_imports_warn_and_are_reported_again_when_reused() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        "\
mod math {
    pub fn add(a: u32, b: u32) -> u32 { a + b }
    pub fn sub(a: u32, b: u32) -> u32 { a - b }
}
mod shapes {
    pub trait Area { fn area(&self) -> u32; }
    pub trait Square { fn square(&self) -> u32; }
    pub struct Box2 { pub w: u32 }
    impl Area for Box2 { fn area(&self) -> u32 { self.w } }
    impl Square for Box2 { fn square(&self) -> u32 { self.w } }
}
use crate::math::{add, sub};
use crate::shapes::{Area, Box2};
use crate::shapes::Square as _;

fn main() -> u32 {
    let b = Box2 { w: 3u32 };
    {
        use crate::math::sub as minus;
        use crate::math::add as plus;
        minus(add(b.area(), 2u32), 1u32)
    }
}
",
    );
    let file = w.0.join("main.prvb").display().to_string();
    let expected = "\
warning[W0001]: `sub` is imported and never used
  --> main.prvb:12:24
   |
12 | use crate::math::{add, sub};
   |                        ^^^ unused import
help: remove the import
   |
12 | use crate::math::{add};

warning[W0001]: `plus` is imported and never used
  --> main.prvb:20:33
   |
20 |         use crate::math::add as plus;
   |                                 ^^^^ unused import
help: remove the import
   |
20 | 

warning[W0001]: the import of `Square` as `_` is never used
  --> main.prvb:14:30
   |
14 | use crate::shapes::Square as _;
   |                              ^ no method call goes through this trait
help: remove the import
   |
14 | 

3 warnings
Checked main.prvb
";
    // the second run reuses the first one's result, and reports its
    // warnings again
    for _ in 0..2 {
        let out = success(w.run(&["check", &file]));
        assert_eq!(text(&out).replace(&file, "main.prvb"), expected);
    }
    let out = w.run(&["check", "--deny-warnings", &file]);
    assert_eq!(out.status.code(), Some(1));
    assert!(
        text(&out).ends_with(
            "3 warnings\nerror: the source has warnings, and --deny-warnings makes them fail the build\n"
        ),
        "{}",
        text(&out)
    );
}

/// A crate with a module that has no implementation is checked, and is not
/// built, even when the build reuses the front end its check stored
/// (`mod.spec.complete`).
#[test]
fn an_incomplete_crate_is_not_built_from_a_stored_check() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"incomplete\"\n");
    w.write(
        "src/main.prvb",
        "pub spec mod m { pub struct S { pub n: u32, .. } }\nfn main() -> u32 { 0 }\n",
    );
    success(w.run(&["check"]));
    for _ in 0..2 {
        let out = w.run(&[
            "build",
            "--emit",
            "c",
            "-o",
            "out.c",
            "--timings-json",
            "time.json",
        ]);
        assert!(!out.status.success(), "{}", text(&out));
        assert!(text(&out).contains("error[P0128]"), "{}", text(&out));
        assert!(!w.0.join("out.c").exists());
    }
    let t: Value = serde_json::from_slice(&fs::read(w.0.join("time.json")).unwrap()).unwrap();
    let frontend = t["stages"]
        .as_array()
        .unwrap()
        .iter()
        .find(|s| s["stage"] == "frontend")
        .map(|s| s["reused"].as_u64().unwrap());
    assert_eq!(frontend, Some(1), "the build reuses the stored check");
}

/// `issues/configuration-in-every-key.md`: an item checked in one
/// configuration is reused by another that selects the same text, and an
/// item whose selected text differs is checked again.
#[test]
fn configurations_share_the_items_they_select_alike() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"shared\"\n");
    let source = |gated: &str| {
        format!(
            "fn same(x: u32) -> u32 {{ x }}\n\
             fn other(x: u32) -> u32 {{ x }}\n\
             fn gated() -> u32 {{\n    #[cfg(debug_assertions)] {gated}\n    1u32\n}}\n\
             fn main() -> u32 {{ same(other(gated())) }}\n"
        )
    };
    let reuse = |profile: &str| {
        let out = w.run(&["check", "--profile", profile, "--timings-json", "time.json"]);
        let t: Value = serde_json::from_slice(&fs::read(w.0.join("time.json")).unwrap()).unwrap();
        let stage = |name: &str| {
            t["stages"]
                .as_array()
                .unwrap()
                .iter()
                .find(|s| s["stage"] == name)
                .map(|s| {
                    (
                        s["reused"].as_u64().unwrap(),
                        s["recomputed"].as_u64().unwrap(),
                    )
                })
        };
        (out, stage("typed-body"))
    };
    w.write("src/main.prvb", source("let y: u32 = 2u32;"));
    let (out, _) = reuse("dev");
    success(out);
    // release selects the same text in every body but `gated`
    let (out, bodies) = reuse("release");
    success(out);
    let (reused, recomputed) = bodies.unwrap();
    assert_eq!(recomputed, 1, "only `gated` differs: {reused} reused");
    assert!(reused >= 3);
    // a body that is wrong only where it is selected
    w.write("src/main.prvb", source("let y: bool = 2u32;"));
    let (out, _) = reuse("release");
    success(out);
    let (out, _) = reuse("dev");
    assert!(
        !out.status.success() && text(&out).contains("P02"),
        "{}",
        text(&out)
    );
    let (out, _) = reuse("release");
    success(out);
}

#[test]
fn cli_diagnostic_pages_are_executable_examples() {
    let w = Workspace::new();
    for page in [
        "P0023", "P0113", "P0121", "P0122", "P0123", "P0124", "P0125", "P0126", "P0127", "P0128",
        "P0251", "P0252", "P0253", "W0001", "W0002", "W0003", "W0004", "W0005", "W0006", "P0902",
        "P0903", "P0904", "P0905",
    ] {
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
            // the chapter 13 path links the toolchain's checked standard
            // library, which the first such example makes for this compiler
            let out = if args.contains(&"--chapter13") {
                w.command(&args).output().unwrap()
            } else {
                w.run(&args)
            };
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
                    // the page's diagnostic, after any other warnings the
                    // example has
                    let stdout = String::from_utf8_lossy(&out.stdout);
                    let errors: Vec<Value> = stdout
                        .lines()
                        .filter_map(|l| serde_json::from_str::<Value>(l).ok())
                        .filter(|d| d["severity"] != "warning" || d["code"] == page)
                        .collect();
                    assert!(
                        errors.first().is_some_and(|d| d["code"] == page),
                        "{stdout}"
                    );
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
         struct S { value: u32 }\n\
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
struct Pair { kept: u32 }
enum Shape { Value(u32) }
fn pick(x: u32) -> u32 { x }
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
            "#[cfg_attr(false, decreases(1))] fn main() {}",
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

    for context in fs::read_dir(w.0.join("target/proverb-cache/v1")).unwrap() {
        let frontend = context.unwrap().path().join("frontend.json");
        fs::write(frontend, "corrupt").unwrap();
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

/// A check and a build select the same sources, so the build reuses every
/// body the check stored: whether a build needs an entry is not part of the
/// shared store's key (RFC 0056).
#[test]
fn a_build_after_a_check_reuses_its_bodies() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"shared\"\n");
    w.write(
        "src/main.prvb",
        "fn value() -> u32 { 17u32 }\nfn main() -> u32 { if value() == 17u32 { 0u32 } else { 1u32 } }",
    );
    let check = success(w.run(&["check", "--timings"]));
    let (_, typed) = reuse_counts(&check, "typed-body");
    let build = success(w.run(&["build", "--backend", "c", "--timings", "-o", "app"]));
    assert_reuse(&build, "typed-body", typed, 0);
}

/// `--verify-incremental` checks every reused body again and finds it
/// the same (RFC 0056).
#[test]
fn verified_reuse_agrees_with_a_fresh_check() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"verified\"\n");
    w.write(
        "src/other.prvb",
        "pub struct P { pub x: u32 }\npub fn value(p: P) -> u32 { p.x }",
    );
    let main = |value: &str| {
        w.write(
            "src/main.prvb",
            format!(
                "mod other;\nfn main() -> u32 {{ if other::value(other::P {{ x: {value} }}) == 17u32 {{ 0u32 }} else {{ 1u32 }} }}"
            ),
        )
    };
    let check = || w.run(&["check", "--verify-incremental", "--timings"]);
    main("17u32");
    let cold = success(check());
    let (_, typed) = reuse_counts(&cold, "typed-body");
    main("(17u32)");
    assert_reuse(&success(check()), "typed-body", typed - 1, 1);
}

/// A body is checked again only when something it read changed: a header
/// edited elsewhere, even in a module it calls, leaves every body that did
/// not read that header reused (RFC 0056).
#[test]
fn an_edited_header_rechecks_only_its_readers() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"readers\"\n");
    let other = |text: &str| w.write("src/other.prvb", text);
    w.write(
        "src/main.prvb",
        "mod other;\nfn a() -> u32 { other::value(1u32) }\nfn b() -> u32 { 2u32 }\n\
         fn main() -> u32 { if a() == 17u32 && b() == 2u32 { 0u32 } else { 1u32 } }",
    );
    let check = || w.run(&["check", "--verify-incremental", "--timings"]);
    let value = "pub fn value(x: u32) -> u32 { x + 16u32 }\n";
    other(&format!("{value}pub fn unrelated() -> u32 {{ 1u32 }}"));
    let cold = success(check());
    let (_, typed) = reuse_counts(&cold, "typed-body");
    // its own header changed: only `unrelated` is checked again
    other(&format!("{value}pub fn unrelated(x: u32) -> u32 {{ x }}"));
    assert_reuse(&success(check()), "typed-body", typed - 1, 1);
    // new declarations are checked; nothing else is
    other(&format!(
        "{value}pub fn unrelated(x: u32) -> u32 {{ x }}\npub fn added() -> u32 {{ 3u32 }}"
    ));
    assert_reuse(&success(check()), "typed-body", typed, 1);
    // `value`'s header changed: it and its reader `a` are checked again
    other(
        "pub fn value(y: u32) -> u32 { y + 16u32 }\n\
         pub fn unrelated(x: u32) -> u32 { x }\npub fn added() -> u32 { 3u32 }",
    );
    assert_reuse(&success(check()), "typed-body", typed - 1, 2);
}

/// A test build adds its test module's items. Bodies outside the module
/// read none of them and are reused, and a later dev build reuses its own
/// entries: one identity keeps both (RFC 0056).
#[test]
fn a_test_build_reuses_every_body_outside_its_tests() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"tested\"\n");
    let lib = |twice: &str| {
        w.write(
            "src/lib.prvb",
            format!(
                "pub fn parse(x: u32) -> u32 {{ x + 1u32 }}\n\
                 pub fn twice(x: u32) -> u32 {{ {twice} }}\n\
                 #[cfg(test)] mod tests {{ use crate::parse;\n\
                 #[test] fn one() {{ assert(parse(1u32) == 2u32); }} }}\n"
            ),
        )
    };
    lib("parse(parse(x))");
    let dev = success(w.run(&["check", "--timings"]));
    let (_, typed) = reuse_counts(&dev, "typed-body");
    // the test and the function that runs it are checked, nothing else
    let test = success(w.run(&["test", "--no-run", "--timings"]));
    assert_reuse(&test, "typed-body", typed, 2);
    // the dev build's entries are still there
    lib("parse((parse(x)))");
    assert_reuse(
        &success(w.run(&["check", "--timings"])),
        "typed-body",
        typed - 1,
        1,
    );
}

/// The item store keeps every text's entry within its size budget, and
/// over it removes the least recently used: an entry this build used is
/// never removed (RFC 0056, R4).
#[test]
fn the_item_store_drops_its_least_recently_used_entries_over_budget() {
    for (budget, removed) in [(None, 0), (Some("1"), 1)] {
        let w = Workspace::new();
        fs::create_dir(w.0.join("src")).unwrap();
        w.write("Proverb.toml", "[package]\nname = \"budget\"\n");
        let lib = |twice: &str| {
            w.write(
                "src/lib.prvb",
                format!(
                    "pub fn parse(x: u32) -> u32 {{ x + 1u32 }}\n\
                     pub fn twice(x: u32) -> u32 {{ {twice} }}\n"
                ),
            )
        };
        let check = || {
            let mut command = w.command(&["check", "--timings"]);
            if let Some(budget) = budget {
                command.env("PROVERB_CACHE_BUDGET", budget);
            }
            command.output().unwrap()
        };
        lib("parse(parse(x))");
        let (_, typed) = reuse_counts(&success(check()), "typed-body");
        lib("parse((parse(x)))");
        assert_reuse(&success(check()), "typed-body", typed - 1, 1);
        // the first text of `twice` is still stored, unless the budget
        // removed it as the oldest entry
        lib("parse(parse(x))");
        assert_reuse(&success(check()), "typed-body", typed - removed, removed);
    }
}

#[test]
fn warm_source_replay_keeps_shifted_functions_and_other_module_signatures() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"replay\"\n");
    w.write("src/other.prvb", "pub fn value() -> u32 { 17u32 }");
    let revision = |body: &str| {
        w.write(
            "src/main.prvb",
            format!(
                "mod other;\nfn edited() -> u32 {{ {body} }}\n\
             fn shifted() -> u32 {{ other::value() }}\n\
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
    w.write("src/other.prvb", "pub fn value() -> u32 { 170u32 }");
    let cold = success(check());
    let (modules_already_cached, modules_recomputed) = reuse_counts(&cold, "module-signatures");
    w.write(
        "src/other.prvb",
        "pub fn value() -> u32 { let value = 170u32; value }",
    );
    // a module's signatures are filed by its text (RFC 0056): an edited
    // body collects its own module again, and only that one
    assert_reuse(
        &success(check()),
        "module-signatures",
        modules_already_cached + modules_recomputed - 1,
        1,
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
fn a_charter_proof_erases_after_specialization() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"charter_proof\"\n");
    w.write(
        "src/main.prvb",
        include_str!("../../elab/tests/charter-laws.prvb").replace(
            "fn main() -> u32 { 42 }",
            include_str!("../../elab/tests/deed-proof-runtime.prvb"),
        ),
    );
    for profile in ["dev", "release"] {
        let result = w.run(&["run", "--backend", "cranelift", "--profile", profile]);
        assert_eq!(result.status.code(), Some(42), "{}", text(&result));
    }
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
                 logic fn law(n: Nat) -> @(same(n) === n) {{ prove!(same(n) === unfold!(same(n))) }}\n\
                 fn proven(n: u32) -> (r: u32) gives(@(r === same(n))) {{\n\
                     rewrite same(n) => (n) using prove!(same(n) === unfold!(same(n))); n\n\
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
    let args = ["test", "--timings", "b", "--", "--list", "--exact"];
    let cold = success(w.run(&args));
    assert_eq!(cold.stdout, b"b: test\n");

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
        #[test(ignore = \"fixture\")] fn ignored() {}\n",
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
  printf 'P\n' >"$2"
  exit 0
fi
case "$1" in
  0) echo 'exited on stderr' >&2; exit 13 ;;
  1) echo 'hidden passing output'; printf 'P\n' >"$2" ;;
  2) echo 'reported on stdout'; printf '%8200s' '' ; echo 'hidden tail'
     echo 'reported on stderr' >&2; printf 'F\007\000\000\000' >"$2" ;;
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
fn deed_records_cross_crates_with_declared_field_visibility() {
    let w = Workspace::new();
    for path in ["app/src", "provider/src"] {
        fs::create_dir_all(w.0.join(path)).unwrap();
    }
    w.write(
        "app/Proverb.toml",
        "[package]\nname = \"app\"\n[dependencies]\nparcel = { path = \"../provider\" }\n",
    );
    w.write("provider/Proverb.toml", "[package]\nname = \"provider\"\n");
    let provider = include_str!("../../elab/tests/charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        r#"use std::perm::{Asset as Address, Deed as Inventory};

#[derive(!Discard)]
pub struct Packet {
    place: Address<Piece>,
    deed: Inventory<Piece>(place, Piece::empty()),
    value: u32,
}

pub fn new(value: u32) -> Packet {
    let (place, deed) = Inventory<Piece>::create(Piece::empty(), Piece::valid_empty());
    let packet = Packet { place, deed, value };
    packet
}

pub fn read(packet: Packet) -> u32 {
    let Packet { place, deed, value } = packet;
    let permission: Inventory<Piece>(place, Piece::empty()) = deed;
    let valid = Inventory<Piece>::validate(&permission);
    value
}"#,
    );
    let client = r#"use parcel::{Packet as Renamed, new, read};

fn relay(packet: Renamed) -> Renamed { packet }

fn main() -> u32 {
    let input = new(42);
    let output = relay(input);
    read(output)
}"#;
    w.write("provider/src/lib.prvb", &provider);
    w.write("app/src/main.prvb", client);
    success(w.run(&["check", "app"]));

    let unpacked = client.replace(
        "    read(output)",
        "    let Renamed { place, deed, value } = output;\n    value",
    );
    w.write("app/src/main.prvb", &unpacked);
    let rejected = w.run(&["check", "app"]);
    assert!(!rejected.status.success());
    let diagnostic = text(&rejected);
    assert!(
        diagnostic.contains("P0204") && diagnostic.contains("the field `deed` of `Packet`"),
        "{diagnostic}"
    );

    let public_provider = provider
        .replace("enum Piece", "pub enum Piece")
        .replace("    place: Address", "    pub place: Address")
        .replace("    deed: Inventory", "    pub deed: Inventory")
        .replace("    value: u32,", "    pub value: u32,");
    let constructed = unpacked
        .replace(
            "use parcel::{Packet as Renamed, new, read};",
            "use parcel::{Packet as Renamed, Piece};\nuse std::perm::{Charter, Deed};",
        )
        .replace(
            "    let input = new(42);",
            "    let (place, deed) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());\n    let input = Renamed { place, deed, value: 42 };",
        );
    w.write("provider/src/lib.prvb", public_provider);
    w.write("app/src/main.prvb", &constructed);
    success(w.run(&["check", "app"]));

    let stale = constructed.replace(
        "    let input = Renamed { place, deed, value: 42 };",
        "    let (other, other_deed) = Deed<Piece>::create(Piece::empty(), Piece::valid_empty());\n    let input = Renamed { place: other, deed, value: 42 };",
    );
    w.write("app/src/main.prvb", stale);
    let rejected = w.run(&["check", "app"]);
    assert!(!rejected.status.success());
    let diagnostic = text(&rejected);
    assert!(
        diagnostic.contains("P0312") && diagnostic.contains("the asset of `deed`"),
        "{diagnostic}"
    );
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
fn a_glob_is_one_error_that_names_what_the_module_uses() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"globs\"\n");
    // `mod.use.glob`: the error is at the `*`, and the names the module
    // uses from there are its help, not errors of their own
    w.write(
        "src/lib.prvb",
        "
        mod shapes { pub struct Circle {} pub fn unit() -> u32 { 1u32 } }
        use crate::shapes::*;
        fn paint() -> u32 { let c = Circle {}; unit() + unit() }
    ",
    );
    let glob = w.run(&["check"]);
    let shown = text(&glob);
    assert!(!glob.status.success(), "{shown}");
    assert_eq!(shown.matches("error[").count(), 1, "{shown}");
    assert!(
        shown.contains("glob imports are not supported")
            && shown.contains("use crate::shapes::{Circle, unit};"),
        "{shown}"
    );

    // whatever the path names, used or not, in a brace list or re-exported
    for source in [
        "use self::*;",
        "mod a { pub fn value() -> u32 { 1u32 } } pub use crate::a::*;",
        "mod a { pub enum Choice { Yes, No } } use crate::a::{Choice::*};",
        "mod a { pub fn value() -> u32 { 1u32 } } fn f() -> u32 { use crate::a::*; value() }",
    ] {
        w.write("src/lib.prvb", source);
        let glob = w.run(&["check"]);
        assert!(
            !glob.status.success() && text(&glob).contains("glob imports are not supported"),
            "{source}: {}",
            text(&glob)
        );
    }

    // named re-exports resolve in any order, each by following its path;
    // a cycle of them has nothing behind it
    w.write(
        "src/lib.prvb",
        "
        mod a { pub use crate::b::value; }
        mod b { pub use crate::c::value; }
        mod c { pub fn value() -> u32 { 1u32 } }
        use crate::a::value;
        fn one() -> u32 { value() }
    ",
    );
    success(w.run(&["check"]));
    w.write(
        "src/lib.prvb",
        "mod a { pub use crate::b::Thing; } mod b { pub use crate::a::Thing; }",
    );
    let cycle = w.run(&["check"]);
    assert!(
        !cycle.status.success() && text(&cycle).contains("cannot resolve `Thing` in this import")
    );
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
             let n = d.n(); use crate::values::A as _; n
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
    use super::answer;
    use std::test::{TestResult, expect};

    #[test]
    fn succeeds() { assert(answer() == 42u32); }

    #[test]
    fn fails() -> TestResult { expect(answer() == 3u32) }

    #[test(ignore)]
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

#[test]
fn a_source_file_is_a_single_file_package() {
    let w = Workspace::new();
    let script = "#!/usr/bin/env proverb\n---proverb\n[package]\nversion = \"0.1.0\"\n---\n\
                  mod inner { pub fn code() -> u32 { 7u32 } }\nfn main() -> u32 { inner::code() }\n";
    w.write("hello-world.prvb", script);
    let run = w.run(&["run", "hello-world.prvb"]);
    assert_eq!(run.status.code(), Some(7), "{}", text(&run));
    success(w.run(&["check", "--manifest-path", "hello-world.prvb"]));
    // The lock and the build output live in the cache, keyed by the file.
    let names = |dir: &PathBuf| {
        let mut names: Vec<_> = fs::read_dir(dir)
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .collect();
        names.sort();
        names
    };
    assert_eq!(names(&w.0), ["hello-world.prvb"]);
    let state = w.cache().join("scripts");
    let [entry] = names(&state).try_into().unwrap();
    assert!(entry.starts_with("hello-world-"), "{entry}");
    let lock = fs::read_to_string(state.join(&entry).join("Proverb.lock")).unwrap();
    assert!(lock.contains("name = \"hello_world\""), "{lock}");
    assert!(lock.contains("path = \"hello-world.prvb\""), "{lock}");
    assert!(state.join(&entry).join("target/dev/hello-world").is_file());
    w.write(
        "unit.prvb",
        "#[test]\nfn works() { let x = 1u32; }\nfn main() {}\n",
    );
    let tested = success(w.run(&["test", "--manifest-path", "unit.prvb"]));
    assert!(String::from_utf8_lossy(&tested.stdout).contains("test works ... ok"));
    assert_eq!(names(&w.0), ["hello-world.prvb", "unit.prvb"]);

    // Paths in the frontmatter are relative to the file's directory.
    fs::create_dir_all(w.0.join("tools/dep/src")).unwrap();
    w.write("tools/dep/Proverb.toml", "[package]\nname = \"dep\"\n");
    w.write("tools/dep/src/lib.prvb", "pub fn one() -> u32 { 1u32 }\n");
    w.write(
        "tools/use-dep.prvb",
        "---proverb\n[dependencies]\ndep = { path = \"dep\" }\n---\nfn main() -> u32 { dep::one() }\n",
    );
    let run = w.run(&["run", "tools/use-dep.prvb"]);
    assert_eq!(run.status.code(), Some(1), "{}", text(&run));

    for (source, message) in [
        (
            "---proverb\n[workspace]\n---\nfn main() {}\n",
            "a single-file package cannot set `workspace`",
        ),
        (
            "---proverb\n[package]\nautobins = true\n---\nfn main() {}\n",
            "a single-file package cannot set `package.autobins`",
        ),
        (
            "---proverb\n[[bin]]\nname = \"x\"\n---\nfn main() {}\n",
            "a single-file package cannot set `bin`",
        ),
        (
            "mod other;\nfn main() {}\n",
            "module `other` would load another file, but a single-file package is one file",
        ),
    ] {
        w.write("bad.prvb", source);
        let out = w.run(&["check", "bad.prvb"]);
        assert!(!out.status.success());
        assert!(text(&out).contains(message), "{}", text(&out));
    }
    w.write("1st.prvb", "fn main() {}\n");
    let out = w.run(&["check", "1st.prvb"]);
    assert!(
        text(&out).contains("\"1st\" needs a valid source target name"),
        "{}",
        text(&out)
    );
    let out = w.run(&["check", "hello-world.prvb", "1st.prvb"]);
    assert!(
        text(&out).contains("a command takes one single-file package"),
        "{}",
        text(&out)
    );
    let out = w.run(&["add", "dep", "--manifest-path", "hello-world.prvb"]);
    assert!(text(&out).contains("its frontmatter"), "{}", text(&out));
    let out = w.run(&["build", "hello-world.prvb", "--toolchain", "pinned"]);
    assert!(
        text(&out).contains("has no workspace toolchain file"),
        "{}",
        text(&out)
    );

    // A frontmatter belongs only to a single-file package.
    fs::create_dir_all(w.0.join("pkg/src")).unwrap();
    w.write("pkg/Proverb.toml", "[package]\nname = \"pkg\"\n");
    w.write("pkg/src/main.prvb", "---proverb\n---\nfn main() {}\n");
    let out = w.run(&["check", "pkg"]);
    assert!(
        text(&out)
            .contains("an embedded manifest is read only at the top of a single-file package"),
        "{}",
        text(&out)
    );
}

#[test]
fn a_standard_library_directory_replaces_the_built_in_one() {
    let w = Workspace::new();
    let std = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../std");
    w.write("main.prvb", "fn main() -> u32 { 3u32 }\n");
    let run = w.run(&["run", "--std", std, "main.prvb"]);
    assert_eq!(run.status.code(), Some(3), "{}", text(&run));
    fs::create_dir_all(w.0.join("app/src")).unwrap();
    w.write("app/Proverb.toml", "[package]\nname = \"app\"\n");
    w.write("app/src/main.prvb", "fn main() {}\n");
    success(w.run(&["check", "--std", std, "app"]));
    let out = w.run(&["check", "--std", "missing", "main.prvb"]);
    assert!(text(&out).contains("missing"), "{}", text(&out));
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn llvm_target_cpu_is_opt_in_and_preserved_in_ir() {
    let w = Workspace::new();
    w.write("cpu.prvb", "pub extern fn probe(x: u32) -> u32 { x }");
    let emit = |cpu: &str| {
        success(w.run(&[
            "build",
            "cpu.prvb",
            "--chapter13",
            "--profile",
            "release",
            "--emit=llvm-ir",
            "-o",
            "out.ll",
            "--target-cpu",
            cpu,
        ]));
        fs::read_to_string(w.0.join("out.ll")).unwrap()
    };
    for level in ["x86-64-v2", "x86-64-v3", "x86-64-v4"] {
        assert!(emit(level).contains(&format!(r#""target-cpu"="{level}""#)));
    }
    assert!(emit("native").contains("\"target-features\"="));
    let baseline = emit("x86-64");
    success(w.run(&[
        "build",
        "cpu.prvb",
        "--chapter13",
        "--profile",
        "release",
        "--emit=llvm-ir",
        "-o",
        "out.ll",
    ]));
    assert_eq!(baseline, fs::read_to_string(w.0.join("out.ll")).unwrap());
    for (backend, cpu) in [("cranelift", "native"), ("c", "native"), ("llvm", "bogus")] {
        let out = w.run(&[
            "build",
            "cpu.prvb",
            "--backend",
            backend,
            "--target-cpu",
            cpu,
        ]);
        assert!(!out.status.success());
        assert!(text(&out).contains("target"), "{}", text(&out));
    }
}

#[test]
fn chapter13_uses_the_selected_library_from_resolution_through_execution() {
    fn copy_sources(from: &std::path::Path, to: &std::path::Path) {
        fs::create_dir_all(to).unwrap();
        for entry in fs::read_dir(from).unwrap() {
            let e = entry.unwrap();
            let dest = to.join(e.file_name());
            if e.path().is_dir() {
                copy_sources(&e.path(), &dest);
            } else if e.path().extension().is_some_and(|ext| ext == "prvb") {
                fs::copy(e.path(), dest).unwrap();
            }
        }
    }
    let src = Workspace::new();
    let library = Workspace::new();
    copy_sources(
        &PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../std"),
        &library.0,
    );
    let ops = fs::read_to_string(library.0.join("ops/ops.prvb")).unwrap();
    src.write(
        "main.prvb",
        "use std::ops::revision; fn main() -> u32 { revision() }",
    );
    for expected in [17, 23] {
        library.write(
            "ops/ops.prvb",
            format!("{ops}\npub fn revision() -> u32 {{ {expected}u32 }}\n"),
        );
        let out = src.run(&[
            "run",
            "--chapter13",
            "--loose",
            "--backend",
            "c",
            "--std",
            library.0.to_str().unwrap(),
            ".",
        ]);
        assert_eq!(
            out.status.code(),
            Some(expected),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn chapter13_root_grants_are_exclusive_to_external_entry() {
    let w = Workspace::new();
    let main = "use std::perm::Abort; fn main() -> u32 needs(Abort) { 42u32 }";
    w.write("main.prvb", main);
    let run = w.run(&["run", "--chapter13", "--loose", "--backend", "c", "."]);
    assert_eq!(run.status.code(), Some(42), "{}", text(&run));
    let check = ["check", "--chapter13", "--executable", "--loose", "."];
    success(w.run(&check));
    w.write("main.prvb", main.replace("needs(Abort)", "needs(&Abort)"));
    let out = w.run(&check);
    assert_eq!(out.status.code(), Some(1));
    assert!(text(&out).contains("P0902"), "{}", text(&out));
    w.write(
        "main.prvb",
        format!("{main} fn other() -> u32 {{ main() }}"),
    );
    let out = w.run(&check);
    assert_eq!(out.status.code(), Some(1));
    assert!(!text(&out).contains("P0902"), "{}", text(&out));
}

#[test]
fn chapter13_reports_the_admitted_environment_and_actual_grants() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        "use std::perm::Abort; fn main() -> u32 needs(Abort) { 42u32 }",
    );
    let args = [
        "check",
        "--chapter13",
        "--loose",
        "--trust-report",
        "proofs.json",
        ".",
    ];
    success(w.run(&args));
    let read = || -> Value {
        serde_json::from_slice(&fs::read(w.0.join("proofs.json")).unwrap()).unwrap()
    };
    let report = read();
    assert_eq!(report["pipeline"], "chapter13");
    assert_eq!(report["scope"], "all-declarations");
    let digest = blake3::hash(&fs::read(w.0.join("main.prvb")).unwrap()).to_hex();
    assert!(report["inputs"].as_array().unwrap().iter().any(|file| {
        file["path"]
            .as_str()
            .is_some_and(|p| p.ends_with("main.prvb"))
            && file["blake3"] == digest.as_str()
    }));
    let assumptions = report["assumptions"].as_array().unwrap();
    assert!(!assumptions.is_empty());
    assert!(assumptions.iter().all(|a| {
        a["signature_json"]
            .as_str()
            .is_some_and(|s| s.starts_with('{'))
    }));
    assert_eq!(report["grants"], json!([]));
    w.write("proofs.json", "stale");
    let mut executable = args.to_vec();
    executable.insert(1, "--executable");
    success(w.run(&executable));
    let report = read();
    assert_eq!(report["grants"], json!([{"root":{"r":"abort"}}]));
    assert!(report["entry"].as_str().unwrap().ends_with("main"));
    let out = w.run(&[
        "check",
        "--chapter13",
        "--loose",
        "--trust-report",
        "main.prvb",
        ".",
    ]);
    assert_eq!(out.status.code(), Some(1));
    assert!(text(&out).contains("would overwrite an input"));
}

#[test]
fn chapter13_checks_generic_growth_before_choosing_a_profile() {
    let cases = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../litmus/gen-recursion");
    let w = Workspace::new();
    for file in fs::read_dir(cases).unwrap() {
        let path = file.unwrap().path();
        if path.extension().is_none_or(|ext| ext != "prvb") {
            continue;
        }
        w.write("main.prvb", fs::read(&path).unwrap());
        for profile in ["dev", "release"] {
            let out = w.run(&["check", "--loose", "--chapter13", "--profile", profile, "."]);
            if path.to_string_lossy().ends_with(".reject.prvb") {
                assert_eq!(
                    out.status.code(),
                    Some(1),
                    "{path:?} {profile}: {}",
                    text(&out)
                );
                assert!(
                    text(&out).contains("P0237"),
                    "{path:?} {profile}: {}",
                    text(&out)
                );
            } else {
                success(out);
            }
        }
    }
}

#[test]
fn chapter13_accounts_for_declarations_before_export() {
    let w = Workspace::new();
    let args = ["check", "--chapter13", "--loose", "."];
    for (src, code) in [
        ("fn unused() -> u32;", "P0115"),
        ("fn claim() -> u32 gives(@(false));", "P0115"),
        ("fn claim() -> u32; fn call() -> u32 { claim() }", "P0115"),
        ("fn later() -> u32 { .. }", "P0111"),
        (
            r#"use "cache.h" { fn reset_cache(); } fn f() { reset_cache(); }"#,
            "P0231",
        ),
    ] {
        w.write("main.prvb", format!("{src}\nfn main() {{}}"));
        let out = w.run(&args);
        assert!(
            out.status.code() == Some(1) && text(&out).contains(code),
            "{src}: {}",
            text(&out)
        );
    }
    w.write(
        "main.prvb",
        r#"use "cache.h" { fn unused(); } fn main() {}"#,
    );
    success(w.run(&args));
}

#[test]
fn chapter13_checks_unused_initializers() {
    let w = Workspace::new();
    let args = ["check", "--chapter13", "--loose", "."];
    for (src, code) in [
        ("const BAD: u32 = true;", "P0200"),
        ("static BAD: u32 = true;", "P0200"),
        ("const BAD: u32 = 4u32 / 0u32;", "P0300"),
        (
            "#[derive(!Discard)] struct Ticket {} static T: Ticket = Ticket {};",
            "P0227",
        ),
        ("static PENDING: u32 = 3u32;", "P0300"),
    ] {
        w.write("main.prvb", format!("{src}\nfn main() {{}}"));
        let out = w.run(&args);
        assert!(
            out.status.code() == Some(1) && text(&out).contains(code),
            "{src}: {}",
            text(&out)
        );
    }
    w.write(
        "main.prvb",
        "const X: u32 = 42u32; const Y: u32 = X; fn main() {}",
    );
    success(w.run(&args));
}

#[test]
fn chapter13_keeps_path_borrows_until_their_lexical_exit() {
    let w = Workspace::new();
    let pair = "struct Pair { x: u32, y: u32 }";
    let slot = "enum Slot { Empty, Full(u32) }";
    let args = ["check", "--chapter13", "--loose", "."];
    for (decl, src, accepted) in [
        (
            pair,
            "fn f(p: &mut Pair) -> u32 { let a = &p.x; p.y = 1; p.x = 2; a }",
            false,
        ),
        (
            pair,
            "fn f(p: &mut Pair) { let a = &mut p.x; let b = &mut p.x; a = 1; b = 2; }",
            false,
        ),
        (
            pair,
            "fn f(p: &mut Pair) -> u32 { let a = &p.x; p.y = 1; a }",
            true,
        ),
        (
            pair,
            "fn f(p: &mut Pair) -> u32 { { let a = &mut p.x; a = 1; } p.x }",
            true,
        ),
        (
            slot,
            "fn f(p: &mut Slot) { match &mut p { Slot::Empty => {}, Slot::Full(unused) => { p = Slot::Empty; } } }",
            false,
        ),
        (
            slot,
            "fn f(p: &mut Slot) { match &mut p { Slot::Empty => {}, Slot::Full(_) => { p = Slot::Empty; } } }",
            true,
        ),
    ] {
        w.write("main.prvb", format!("{decl}\n{src}"));
        let out = w.run(&args);
        if accepted {
            success(out);
        } else {
            assert!(
                out.status.code() == Some(1) && text(&out).contains("P0307"),
                "{src}: {}",
                text(&out)
            );
        }
    }
}

#[test]
fn chapter13_distinguishes_possible_assignment_from_definite_initialization() {
    let w = Workspace::new();
    for (body, allowed) in [
        ("let x; x = 1u32; x = 2u32; x", false),
        ("let mut x; x = 1u32; x = 2u32; x", true),
        ("let x; if flag { x = 1u32; } x = 2u32; x", false),
        ("let x; if flag { x = 1u32; } else { x = 2u32; } x", true),
        ("let x; loop { x = 1u32; if flag { break; } } x", false),
    ] {
        w.write("main.prvb", format!("fn f(flag: bool) -> u32 {{ {body} }}"));
        let out = w.run(&["check", "--chapter13", "--loose", "."]);
        if allowed {
            success(out);
        } else {
            assert!(
                out.status.code() == Some(1) && text(&out).contains("P0302"),
                "{body}: {}",
                text(&out)
            );
        }
    }
}

#[test]
fn chapter13_requires_consumption_before_automatic_field_cleanup() {
    let w = Workspace::new();
    let args = ["check", "--chapter13", "--loose", "."];
    let ticket = "#[derive(!Discard)] struct Ticket { id: u32 }";
    for body in [
        "fn lose(t: Ticket) {}",
        "struct Auto { t: Ticket } impl Drop for Auto { fn drop(&mut self) {} }",
    ] {
        w.write("main.prvb", format!("{ticket}\n{body}"));
        let out = w.run(&args);
        assert!(
            out.status.code() == Some(1) && text(&out).contains("P0311"),
            "{body}: {}",
            text(&out)
        );
    }
    w.write(
        "main.prvb",
        include_str!("../../../../litmus/values-drop/drop-wraps-linear.accept.prvb"),
    );
    success(w.run(&args));
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn partial_values_run_through_each_backend() {
    let w = Workspace::new();
    w.write(
        "staged.prvb",
        r#"
use std::partial::{Partible, Partial, Slot};
#[derive(Partible)]
pub struct Point { pub x: u32, pub y: u32 }
#[derive(Partible)]
pub struct Line { pub a: Point, pub b: Point }
fn main() -> u32 {
    let mut p: Partial<Line> = Line::uninit();
    p.a.x.write(4);
    p.b.x.write(3);
    p.b.y.write(9);
    let v = p.a.x.get();
    p.a.y.write(v);
    let w = p.finish();
    let q = w.open();
    let line = q.finish();
    let mut slots: Partial<[u32; 8]> = [Slot::Empty; 8];
    slots[2].write(line.a.y);
    let x = slots[2].take();
    slots[2].write(x);
    slots[2].get_mut() = 9;
    slots[2].get()
}
"#,
    );
    for backend in ["c", "cranelift", "llvm"] {
        success(w.run(&[
            "build",
            "staged.prvb",
            "--chapter13",
            "--backend",
            backend,
            "--profile",
            "release",
            "-o",
            "staged",
        ]));
        let status = Command::new(w.0.join("staged")).status().unwrap();
        assert_eq!(status.code(), Some(9), "{backend}");
    }
}

#[test]
fn partial_values_require_the_current_tag_for_every_use() {
    let w = Workspace::new();
    for body in [
        "s.take()",
        "s.get()",
        "s.finish()",
        "s.write(1); s.write(2); s.take()",
        "s.write(3); let _old = s.take(); s.get()",
        "s.write(3); s = Slot::Empty; s.get()",
    ] {
        w.write(
            "slot.prvb",
            format!(
                "use std::partial::Slot;
fn main() -> u32 {{ let mut s: Slot<u32> = Slot::Empty; {body} }}"
            ),
        );
        let out = w.run(&["check", "slot.prvb", "--chapter13"]);
        assert!(
            !out.status.success() && text(&out).contains("P0312"),
            "{body}: {}",
            text(&out)
        );
    }
    w.write(
        "hole.prvb",
        r#"
use std::partial::{Partial,Partible};
#[derive(Partible)]
pub struct Point { pub x: u32, pub y: u32 }
fn main() -> u32 {
    let mut p: Partial<Point> = Point::uninit();
    p.x.write(7);
    let v = p.finish();
    v.x
}
"#,
    );
    let out = w.run(&["check", "hole.prvb", "--chapter13"]);
    assert!(
        !out.status.success() && text(&out).contains("P0312"),
        "{}",
        text(&out)
    );
}

#[test]
fn empty_tag_disposes_no_linear_payload() {
    let w = Workspace::new();
    let prefix = r#"
use std::partial::Slot;
#[derive(!Discard)]
pub struct Ticket { pub number: u32 }
"#;
    w.write(
        "linear_slot.prvb",
        format!(
            "{prefix}
pub fn exchange(x: Ticket) -> Ticket {{
    let mut s: Slot<Ticket> = Slot::Empty;
    s.write(x);
    s.take()
}}"
        ),
    );
    success(w.run(&["check", "linear_slot.prvb", "--chapter13"]));
    w.write(
        "linear_slot.prvb",
        format!(
            "{prefix}
pub fn lose(x: Ticket) {{
    let mut s: Slot<Ticket> = Slot::Empty;
    s.write(x);
}}"
        ),
    );
    let out = w.run(&["check", "linear_slot.prvb", "--chapter13"]);
    assert!(
        !out.status.success()
            && text(&out).contains("P0311")
            && text(&out).contains("a linear payload may be discarded here")
            && text(&out).contains("let mut s: Slot<Ticket>"),
        "{}",
        text(&out)
    );
}

#[test]
fn partial_values_do_not_expose_private_construction() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"sealed\"\n");
    w.write(
        "src/owner.prvb",
        r#"
use std::partial::Partible;
#[derive(Partible)]
pub struct Seal { key: u32 }
"#,
    );
    w.write(
        "src/main.prvb",
        r#"
mod owner;
fn main() -> u32 {
    let mut p = owner::Seal::uninit();
    p.key.write(7);
    let _v = p.finish();
    1
}
"#,
    );
    let out = w.run(&["check", "--chapter13"]);
    let why = text(&out);
    assert!(
        !out.status.success()
            && why.matches("P0204").count() == 2
            && why.contains("field `key`")
            && why.contains("method `finish`"),
        "{why}"
    );
}

#[test]
fn partial_values_reject_a_hand_written_lookalike() {
    let w = Workspace::new();
    w.write(
        "forged.prvb",
        r#"
use std::partial::{Slot, Partible};
pub struct Seal { key: u32 }
pub struct Replica { pub key: Slot<u32> }
impl Partible for Seal { type Partial = Replica; }
"#,
    );
    let out = w.run(&["check", "forged.prvb", "--chapter13"]);
    assert!(
        !out.status.success()
            && text(&out)
                .contains("this is not the partial representation of the implementing type"),
        "{}",
        text(&out)
    );
}

#[test]
fn partial_values_can_finish_a_product_with_a_tuple_field() {
    let w = Workspace::new();
    w.write(
        "bounds.prvb",
        r#"
use std::partial::{Partible, Partial};
#[derive(Partible)]
pub struct Packet { pub bounds: (u32, u32) }
fn main() -> u32 {
    let mut p: Partial<Packet> = Packet::uninit();
    p.bounds.0.write(2);
    p.bounds.1.write(8);
    let q = p.finish();
    let r = q.open();
    r.bounds.1.get()
}
"#,
    );
    success(w.run(&["check", "bounds.prvb", "--chapter13"]));
}

#[test]
fn partial_values_in_an_array_are_distinct_at_each_index_and_field() {
    let w = Workspace::new();
    let program = r#"
use std::partial::{Partible, Partial};
#[derive(Partible)]
pub struct Point { pub x: u32, pub y: u32 }
fn main() -> u32 {
    let mut p: Partial<[Point; 2]> = [Point::uninit(), Point::uninit()];
    p[1].x.write(7);
    p[1].x.get_mut() = 9;
    p[1].x.get()
}
"#;
    w.write("points.prvb", program);
    success(w.run(&["check", "points.prvb", "--chapter13"]));
    for read in ["p[0].x.get()", "p[1].y.get()"] {
        w.write("points.prvb", program.replace("p[1].x.get()", read));
        let out = w.run(&["check", "points.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success() && why.contains("P0312") && why.contains(read),
            "{why}"
        );
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn partial_values_convert_only_the_declared_pair() {
    let w = Workspace::new();
    let program = r#"
use std::partial::{Partible, Partial, Slot, finish, open};
#[derive(Partible)]
struct Point { x: u32, y: u32 }
fn main() -> u32 {
    let mut p: Partial<Point> = Point::uninit();
    p.x.write(2);
    p.y.write(6);
    let q = finish<Partial<Point>, Point>(p);
    let r = open<Partial<Point>, Point>(q);
    let x = open<Slot<u32>, u32>(r.y.get());
    let y = finish<Slot<u32>, u32>(x);
    finish<u32, u32>(open<u32, u32>(y))
}
"#;
    w.write("pair.prvb", program);
    for backend in ["c", "cranelift", "llvm"] {
        success(w.run(&[
            "build",
            "pair.prvb",
            "--chapter13",
            "--backend",
            backend,
            "--profile",
            "release",
            "-o",
            "pair",
        ]));
        let status = Command::new(w.0.join("pair")).status().unwrap();
        assert_eq!(status.code(), Some(6), "{backend}");
    }
    for (bad, code, detail) in [
        (
            program.replace("p.y.write(6);", ""),
            "P0312",
            "finish<Partial<Point>, Point>(p)",
        ),
        (
            program.replace("finish<Slot<u32>, u32>", "finish<Slot<Slot<u32>>, u32>"),
            "P0225",
            "no conversion to `u32`",
        ),
        (
            program.replace(
                "finish<Partial<Point>, Point>",
                "finish<Point, Partial<Point>>",
            ),
            "P0225",
            "no conversion to `Partial<Point>`",
        ),
    ] {
        w.write("pair.prvb", bad);
        let out = w.run(&["check", "pair.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success() && why.contains(code) && why.contains(detail),
            "{why}"
        );
    }
}

#[test]
fn partial_values_reject_a_lookalike_even_with_a_finish_method() {
    let w = Workspace::new();
    w.write(
        "forged.prvb",
        r#"
use std::partial::{Partible, finish};
#[derive(Partible)]
struct Point { x: u32, y: u32 }
struct Other { x: u32, y: u32 }
impl Other {
    fn finish(self) -> Point { Point { x: self.x, y: self.y } }
}
fn f(v: Other) -> Point { finish<Other, Point>(v) }
"#,
    );
    let out = w.run(&["check", "forged.prvb", "--chapter13"]);
    let why = text(&out);
    assert!(
        !out.status.success()
            && why.contains("P0225")
            && why.contains("no conversion to `Point` from `Other`"),
        "{why}"
    );
}

#[test]
fn partial_values_free_conversions_preserve_private_constructors() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"sealed\"\n");
    w.write(
        "src/owner.prvb",
        r#"
use std::partial::Partible;
#[derive(Partible)]
pub struct Seal { key: u32 }
"#,
    );
    w.write(
        "src/main.prvb",
        r#"
mod owner;
use std::partial::{Partial, finish, open};
fn unseal(x: owner::Seal) -> Partial<owner::Seal> {
    open<Partial<owner::Seal>, owner::Seal>(x)
}
fn forge(x: Partial<owner::Seal>) -> owner::Seal {
    finish<Partial<owner::Seal>, owner::Seal>(x)
}
"#,
    );
    let out = w.run(&["check", "--chapter13"]);
    let why = text(&out);
    assert!(
        !out.status.success()
            && why.matches("P0204").count() == 2
            && why.contains("method `finish`")
            && why.contains("method `open`"),
        "{why}"
    );
}

#[test]
fn partial_values_array_field_preserves_disjoint_writes() {
    let w = Workspace::new();
    let program = r#"
use std::partial::{Partible, Partial};
#[derive(Partible)]
pub struct Packet { pub data: [u32; 2] }
fn main() -> u32 {
    let mut p: Partial<Packet> = Packet::uninit();
    p.data[1].write(4);
    p.data[0].write(3);
    let q = p.finish();
    let r = q.open();
    r.data[1].get()
}
"#;
    w.write("packet.prvb", program);
    success(w.run(&["check", "packet.prvb", "--chapter13"]));
    for (bad, site) in [
        (program.replace("p.data[0].write(3);", ""), "p.finish()"),
        (
            program.replace("p.data[0].write(3);", "p.data[1].write(3);"),
            "p.data[1].write(3)",
        ),
        (
            program.replace("p.data[0].write(3);", "let _x = p.data[0].get();"),
            "p.data[0].get()",
        ),
    ] {
        w.write("packet.prvb", bad);
        let out = w.run(&["check", "packet.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success() && why.contains("P0312") && why.contains(site),
            "{why}"
        );
    }
}

#[test]
fn partial_values_array_fields_can_be_empty_or_contain_copyable_products() {
    let w = Workspace::new();
    let program = r#"
use std::partial::{Partible, Partial};
#[derive(Copy, Partible)]
pub struct Point { pub x: u32 }
#[derive(Partible)]
pub struct Path { pub points: [Point; 1] }
fn main() -> u32 {
    let mut p: Partial<Path> = Path::uninit();
    p.points[0].x.write(7);
    let q = p.finish();
    let r = q.open();
    r.points[0].x.get()
}
"#;
    w.write("nested.prvb", program);
    success(w.run(&["check", "nested.prvb", "--chapter13"]));
    w.write(
        "empty.prvb",
        r#"
use std::partial::Partible;
#[derive(Partible)]
pub struct Empty { pub data: [u32; 0] }
fn f() -> Empty {
    let x = Empty::uninit().finish();
    x.open().finish()
}
"#,
    );
    success(w.run(&["check", "empty.prvb", "--chapter13"]));
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn partial_values_standalone_arrays_and_mixed_tuples() {
    let w = Workspace::new();
    let program = r#"
use std::partial::{Slot, Partial, finish, open};
fn main() -> u32 {
    let mut p: Partial<[u32; 2]> = [Slot::Empty; 2];
    p[1].write(5);
    p[0].write(3);
    let xs = finish<Partial<[u32; 2]>, [u32; 2]>(p);
    let mut q = open<[Slot<u32>; 2], [u32; 2]>(xs);
    let a = q[1].take();
    let pair = (Slot::Full(a), 2u32);
    let x = finish<(Slot<u32>, u32), (u32, u32)>(pair);
    let y = open<Partial<(u32, u32)>, (u32, u32)>(x);
    y.0.get().wrapping_add(y.1.get())
}
"#;
    w.write("standalone.prvb", program);
    for profile in ["dev", "release"] {
        for backend in ["c", "cranelift", "llvm"] {
            success(w.run(&[
                "build",
                "standalone.prvb",
                "--chapter13",
                "--backend",
                backend,
                "--profile",
                profile,
                "-o",
                "standalone",
            ]));
            let status = Command::new(w.0.join("standalone")).status().unwrap();
            assert_eq!(status.code(), Some(7), "{profile} {backend}");
        }
    }
    for invalid in [
        program.replace("p[0].write(3);", ""),
        program.replace("p[0].write(3);", "p[0].write(3); let _x = p[0].take();"),
    ] {
        w.write("standalone.prvb", invalid);
        let out = w.run(&["check", "standalone.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success()
                && why.contains("P0312")
                && why.contains("finish<Partial<[u32; 2]>, [u32; 2]>(p)"),
            "{why}"
        );
    }
}

#[test]
fn partial_values_require_matching_shapes_and_standard_slots() {
    let w = Workspace::new();
    for program in [
        r#"
use std::partial::finish;
#[derive(Copy)]
struct Slot<T: Copy> { pub data: T }
impl<T: Copy> Slot<T> { pub fn finish(self) -> T { self.data } }
fn attack(p: [Slot<u32>; 2]) -> [u32; 2] { finish<[Slot<u32>; 2], [u32; 2]>(p) }
"#,
        r#"
use std::partial::{Slot, finish};
fn f(p: [Slot<u32>; 1]) -> [u32; 2] { finish<[Slot<u32>; 1], [u32; 2]>(p) }
"#,
        r#"
use std::partial::{Slot, finish};
fn f(p: [Slot<Slot<u32>>; 1]) -> [u32; 1] { finish<[Slot<Slot<u32>>; 1], [u32; 1]>(p) }
"#,
    ] {
        w.write("bad.prvb", program);
        let out = w.run(&["check", "bad.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success()
                && why.contains("P0225")
                && why.contains("no conversion to")
                && why.contains("matching tuples or arrays"),
            "{why}"
        );
    }
}

#[test]
fn partial_values_convert_empty_arrays_without_warnings() {
    let w = Workspace::new();
    w.write(
        "empty.prvb",
        r#"
use std::partial::{Slot, Partial, finish, open};
fn main() -> u32 {
    let a: [Slot<u32>; 0] = [];
    let x = finish<Partial<[u32; 0]>, [u32; 0]>(a);
    let _p = open<[Slot<u32>; 0], [u32; 0]>(x);
    5
}
"#,
    );
    let out = w.run(&["check", "empty.prvb", "--chapter13"]);
    assert!(!text(&out).contains("warning["), "{}", text(&out));
    success(out);
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn partial_values_consuming_map_preserves_step_order() {
    let w = Workspace::new();
    let program = r#"
use std::partial::{Slot, Partial, finish, open};
fn step(state: &mut u32, x: u32) -> u32 {
    state = state.wrapping_mul(10).wrapping_add(x);
    state
}
fn map_pair(xs: [u32; 2], state: &mut u32) -> [u32; 2] {
    let mut src = open<Partial<[u32; 2]>, [u32; 2]>(xs);
    let mut dst: [Slot<u32>; 2] = [Slot::Empty; 2];
    dst[0].write(step(&mut state, src[0].take()));
    dst[1].write(step(&mut state, src[1].take()));
    finish<[Slot<u32>; 2], [u32; 2]>(dst)
}
fn main() -> u32 {
    let mut count = 0u32;
    let ys = map_pair([2, 7], &mut count);
    count.wrapping_add(ys[0]).wrapping_add(ys[1])
}
"#;
    w.write("ordered.prvb", program);
    success(w.run(&[
        "build",
        "ordered.prvb",
        "--chapter13",
        "--backend",
        "llvm",
        "--profile",
        "release",
        "-o",
        "ordered",
    ]));
    let status = Command::new(w.0.join("ordered")).status().unwrap();
    // Each step appends a digit to the state. The two outputs are 2 and 27.
    assert_eq!(status.code(), Some(27 + 2 + 27));
    w.write(
        "ordered.prvb",
        program.replace("src[1].take()", "src[0].take()"),
    );
    let out = w.run(&["check", "ordered.prvb", "--chapter13"]);
    let why = text(&out);
    assert!(
        !out.status.success() && why.contains("P0312") && why.contains("src[0].take()"),
        "{why}"
    );
}

#[test]
fn partial_values_aggregates_preserve_payloads_and_linearity() {
    let w = Workspace::new();
    let points = r#"
use std::partial::{Partial, Partible, finish, open};
#[derive(Copy, Partible)]
pub struct Point { pub x: u32, pub y: u32 }
fn main() -> u32 {
    let mut p: Partial<[Point; 1]> = [Point::uninit()];
    p[0].x.write(3);
    p[0].y.write(4);
    let xs = finish<Partial<[Point; 1]>, [Point; 1]>(p);
    let q = open<Partial<[Point; 1]>, [Point; 1]>(xs);
    q[0].x.get().wrapping_add(q[0].y.get())
}
"#;
    w.write("points.prvb", points);
    success(w.run(&["check", "points.prvb", "--chapter13"]));
    w.write("points.prvb", points.replace("p[0].y.write(4);", ""));
    let out = w.run(&["check", "points.prvb", "--chapter13"]);
    let why = text(&out);
    assert!(
        !out.status.success()
            && why.contains("P0312")
            && why.contains("finish<Partial<[Point; 1]>"),
        "{why}"
    );

    let tickets = r#"
use std::partial::{Slot, finish, open};
#[derive(!Discard)]
struct Ticket { pub x: u32 }
fn main() -> u32 {
    let t = Ticket { x: 3 };
    let a = open<(Slot<Ticket>, u32), (Ticket, u32)>((t, 4));
    let pair = finish<(Slot<Ticket>, u32), (Ticket, u32)>(a);
    let Ticket { x } = pair.0;
    x.wrapping_add(pair.1)
}
"#;
    w.write("tickets.prvb", tickets);
    success(w.run(&["check", "tickets.prvb", "--chapter13"]));
    w.write(
        "tickets.prvb",
        tickets.replace("let Ticket { x } = pair.0;", "let x = 0u32;"),
    );
    let out = w.run(&["check", "tickets.prvb", "--chapter13"]);
    let why = text(&out);
    assert!(!out.status.success() && why.contains("P0311"), "{why}");

    w.write(
        "array.prvb",
        r#"
use std::partial::{Slot, open};
#[derive(!Discard)]
struct Ticket { pub x: u32 }
fn f(a: [Ticket; 2]) -> [Slot<Ticket>; 2] { open<[Slot<Ticket>; 2], [Ticket; 2]>(a) }
"#,
    );
    success(w.run(&["check", "array.prvb", "--chapter13"]));
}

#[test]
fn partial_values_symbolic_write_requires_bounds_and_separation() {
    let w = Workspace::new();
    let src = r#"
use std::partial::Slot;
pub fn put(a: &mut [Slot<u32>; 4], i: usize, j: usize, x: u32)
    needs(@(i < 4usize), @(j < 4usize), @(i !== j), @(matches!(a[i], Slot::Empty)))
    gives(@(matches!(final!(a)[i], Slot::Full(_))),
          @(final!(a)[i] === Slot::Full(x)),
          @(final!(a)[j] === a[j]))
{ a[i].write(x); }
"#;
    w.write("symbolic.prvb", src);
    success(w.run(&["check", "symbolic.prvb", "--chapter13"]));
    for missing in [
        "@(i !== j), ",
        "@(i < 4usize), ",
        "@(j < 4usize), ",
        ", @(matches!(a[i], Slot::Empty))",
    ] {
        w.write("symbolic.prvb", src.replace(missing, ""));
        let out = w.run(&["check", "symbolic.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success() && why.contains("P0312") && why.contains("symbolic.prvb"),
            "{missing} {why}"
        );
    }
}

#[test]
fn partial_values_generic_products_and_nested_companions() {
    let w = Workspace::new();
    let generic = r#"
use std::partial::{Partible, Partial, open, finish};
#[derive(Partible)]
pub struct Packet<T: ?Discard> { pub x: T, pub count: u32 }
fn main() -> u32 {
    let mut s: Partial<Packet<u32>> = Packet<u32>::uninit();
    s.x.write(7);
    s.count.write(3);
    let p = s.finish();
    let a = open<Partial<Packet<u32>>, Packet<u32>>(p);
    let b = finish<Partial<Packet<u32>>, Packet<u32>>(a);
    b.x.wrapping_add(b.count)
}
"#;
    let nested = r#"
use std::partial::{Partible, Partial};
#[derive(Partible)]
pub struct Packet<T: Copy> { pub x: T, pub count: u32 }
#[derive(Partible)]
pub struct Envelope<T: Copy> { pub packet: Packet<T>, pub seq: u32 }
fn main() -> u32 {
    let mut s: Partial<Envelope<u32>> = Envelope<u32>::uninit();
    s.packet.x.write(7);
    s.packet.count.write(3);
    s.seq.write(1);
    let p = s.finish();
    p.packet.x.wrapping_add(p.packet.count).wrapping_add(p.seq)
}
"#;
    for (source, missing) in [
        (generic, "s.count.write(3);"),
        (nested, "s.packet.x.write(7);"),
    ] {
        w.write("packets.prvb", source);
        success(w.run(&["check", "packets.prvb", "--chapter13"]));
        w.write("packets.prvb", source.replace(missing, ""));
        let out = w.run(&["check", "packets.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success() && why.contains("P0312") && why.contains("s.finish()"),
            "{why}"
        );
    }
}

#[test]
fn partial_values_cross_module_generic_products_and_opaque_leaves() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"packets\"\n");
    w.write(
        "src/owner.prvb",
        r#"use std::partial::Partible;
#[derive(Partible)]
pub struct Pair<T: Copy> { pub x: T, pub y: T }
pub struct Private { x: u32 }
pub fn sealed(x: u32) -> Private { Private { x } }
pub fn get(p: Private) -> u32 { p.x }
"#,
    );
    let program = r#"mod owner;
use std::partial::{Partial, open, finish};
fn main() -> u32 {
    let p: owner::Pair<u32> = owner::Pair { x: 7, y: 9 };
    let mut s: Partial<owner::Pair<u32>> = open<Partial<owner::Pair<u32>>, owner::Pair<u32>>(p);
    let x = s.x.take();
    s.x.write(x.wrapping_add(1));
    let q = finish<Partial<owner::Pair<u32>>, owner::Pair<u32>>(s);
    let r: Partial<owner::Private> = open<Partial<owner::Private>, owner::Private>(owner::sealed(q.x));
    let t = finish<Partial<owner::Private>, owner::Private>(r);
    owner::get(t).wrapping_add(q.y)
}
"#;
    w.write("src/main.prvb", program);
    success(w.run(&[
        "build",
        "--chapter13",
        "--profile",
        "release",
        "--backend",
        "cranelift",
        "-o",
        "packets",
    ]));
    let status = Command::new(w.0.join("packets")).status().unwrap();
    assert_eq!(status.code(), Some(17));
    for (bad, error) in [
        (program.replace("owner::get(t)", "t.x"), "P0204"),
        (
            program.replace("s.x.write(x.wrapping_add(1));", "let _gone = x;"),
            "P0312",
        ),
    ] {
        w.write("src/main.prvb", bad);
        let out = w.run(&["check", "--chapter13"]);
        let why = text(&out);
        assert!(!out.status.success() && why.contains(error), "{why}");
    }
}

#[test]
fn partial_values_nested_public_dependency_companions() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    fs::create_dir_all(w.0.join("lib/src")).unwrap();
    fs::create_dir_all(w.0.join("facade/src")).unwrap();
    w.write("lib/Proverb.toml", "[package]\nname = \"shape\"\n");
    let owner = r#"use std::partial::Partible;
#[derive(Partible)]
pub struct Pair<T: Copy> { pub x: T, pub y: T }
"#;
    w.write("lib/src/lib.prvb", owner);
    let program = r#"
use std::partial::{Partible, Partial, finish};
#[derive(Partible)]
struct Packet<T: Copy> { pair: owner::Pair<T>, z: u32 }
fn main() -> u32 {
    let mut p: Partial<Packet<u32>> = Packet::uninit();
    p.pair.x.write(6);
    p.pair.y.write(12);
    p.z.write(1);
    let a = p.finish();
    let mut b = a.open();
    let x = b.pair.x.take();
    b.pair.x.write(x.wrapping_add(1));
    let q = finish<Partial<Packet<u32>>, Packet<u32>>(b);
    q.pair.x.wrapping_add(q.pair.y).wrapping_add(q.z)
}
"#;
    w.write(
        "Proverb.toml",
        r#"[package]
name = "packets"
[dependencies]
owner = { path = "lib" }
"#,
    );
    w.write("src/main.prvb", program);
    success(w.run(&[
        "build",
        "--chapter13",
        "--profile",
        "release",
        "--backend",
        "llvm",
        "-o",
        "packet",
    ]));
    assert_eq!(
        Command::new(w.0.join("packet")).status().unwrap().code(),
        Some(20)
    );
    w.write(
        "facade/Proverb.toml",
        r#"[package]
name = "public_api"
[dependencies]
payload = { path = "../lib", public = true }
"#,
    );
    w.write(
        "facade/src/lib.prvb",
        "pub use payload::Pair as Coordinates;\n",
    );
    w.write(
        "Proverb.toml",
        r#"[package]
name = "packets"
[dependencies]
owner = { path = "facade" }
"#,
    );
    let via = program.replace("owner::Pair", "owner::Coordinates");
    w.write("src/main.prvb", &via);
    success(w.run(&["check", "--chapter13"]));
    w.write("src/main.prvb", via.replace("p.pair.y.write(12);", ""));
    let out = w.run(&["check", "--chapter13"]);
    let why = text(&out);
    assert!(!out.status.success() && why.contains("P0312"), "{why}");
    // Publishing the type does not publish a private constructor. Also
    // check that a cached expansion cannot outlive the changed owner.
    w.write("src/main.prvb", &via);
    w.write("lib/src/lib.prvb", owner.replace("pub y:", "y:"));
    let out = w.run(&["check", "--chapter13"]);
    let why = text(&out);
    assert!(
        !out.status.success() && (why.contains("P0204") || why.contains("P0225")),
        "{why}"
    );
}

#[test]
fn partial_values_nested_public_child_companions() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"packets\"\n");
    let owner = r#"use std::partial::Partible;
#[derive(Partible)]
pub struct Pair<T: Copy> { pub x: T, pub y: T }
"#;
    w.write("src/owner.prvb", owner);
    let program = r#"mod owner;
use std::partial::{Partible, Partial, finish};
#[derive(Partible)]
struct Packet<T: Copy> { pair: owner::Pair<T>, z: u32 }
fn main() -> u32 {
    let mut p: Partial<Packet<u32>> = Packet::uninit();
    p.pair.x.write(6);
    p.pair.y.write(12);
    p.z.write(1);
    let a = p.finish();
    let mut b = a.open();
    let x = b.pair.x.take();
    b.pair.x.write(x.wrapping_add(1));
    let q = finish<Partial<Packet<u32>>, Packet<u32>>(b);
    q.pair.x.wrapping_add(q.pair.y).wrapping_add(q.z)
}
"#;
    w.write("src/main.prvb", program);
    for backend in ["llvm", "cranelift"] {
        success(w.run(&[
            "build",
            "--chapter13",
            "--profile",
            "release",
            "--backend",
            backend,
            "-o",
            "packet",
        ]));
        let status = Command::new(w.0.join("packet")).status().unwrap();
        assert_eq!(status.code(), Some(20), "{backend}");
    }
    // Derive using all three spellings after reloading the same file.
    // The owner still decides which fields can participate.
    let imported = |use_item: &str, path: &str| {
        program
            .replace("owner::Pair<T>", path)
            .replace("mod owner;", &format!("mod owner;\n{use_item}"))
    };
    for (use_item, path) in [
        ("use owner::Pair;", "Pair<T>"),
        ("use owner as child;", "child::Pair<T>"),
        ("use owner::{Pair as Coords};", "Coords<T>"),
    ] {
        w.write("src/main.prvb", imported(use_item, path));
        success(w.run(&["check", "--chapter13"]));
    }
    let renamed = imported("use owner::{Pair as Coords};", "Coords<T>");
    for source in [program, &renamed] {
        w.write("src/main.prvb", source.replace("p.pair.y.write(12);", ""));
        let out = w.run(&["check", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success() && why.contains("P0312") && why.contains("p.finish()"),
            "{why}"
        );
    }
    // A re-load must not reuse a previously visible field.
    w.write("src/owner.prvb", owner.replace("pub y: T", "y: T"));
    for source in [program, &renamed] {
        w.write("src/main.prvb", source);
        let out = w.run(&["check", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success() && why.contains("P0203") && why.contains("p.pair.x.write"),
            "{why}"
        );
    }
}

#[test]
fn partial_values_aliases_preserve_resolved_shape() {
    let w = Workspace::new();
    let src = r#"
use std::partial::{Slot, finish, open};
type Raw = [u32; 2];
type Alias = Raw;
type Builder = [Slot<u32>; 2];
fn main() -> u32 {
    let xs: Alias = [4, 9];
    let p = open<Builder, Alias>(xs);
    let ys = finish<Builder, Alias>(p);
    ys[1]
}
"#;
    w.write("aliases.prvb", src);
    success(w.run(&["check", "aliases.prvb", "--chapter13"]));
    w.write(
        "aliases.prvb",
        src.replace("[Slot<u32>; 2]", "[Slot<u32>; 3]"),
    );
    let out = w.run(&["check", "aliases.prvb", "--chapter13"]);
    let why = text(&out);
    assert!(!out.status.success() && why.contains("P0225"), "{why}");
}

#[test]
fn partial_values_parameterized_aliases_bind_arguments_at_each_use() {
    let w = Workspace::new();
    // The two applications of Raw have identical bodies and distinct
    // arguments. The first component is unchanged, the second is opened.
    let src = r#"
use std::partial::{Slot, finish, open};
type Raw<A, B> = (A, [B; 2]);
type Whole<B, A> = Raw<A, B>;
type Builder<B, A> = Raw<A, Slot<B>>;
fn main() -> u32 {
    let xs: Whole<u32, u8> = (6, [4, 9]);
    let mut p = open<Builder<u32, u8>, Whole<u32, u8>>(xs);
    let x = p.1[0].take();
    p.1[0].write(x.wrapping_add(1));
    let ys = finish<Builder<u32, u8>, Whole<u32, u8>>(p);
    (ys.0 as u32).wrapping_add(ys.1[0]).wrapping_add(ys.1[1])
}
"#;
    w.write("aliases.prvb", src);
    success(w.run(&["check", "aliases.prvb", "--chapter13"]));
    for (bad, code) in [
        (src.replace("Raw<A, Slot<B>>", "(A, [Slot<B>; 3])"), "P0225"),
        (src.replace("Raw<A, Slot<B>>", "Raw<A, Slot<A>>"), "P0225"),
        (
            src.replace("p.1[0].write(x.wrapping_add(1));", "")
                .replace("let x =", "let _x ="),
            "P0312",
        ),
    ] {
        w.write("aliases.prvb", bad);
        let out = w.run(&["check", "aliases.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(!out.status.success() && why.contains(code), "{why}");
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn partial_values_derive_through_nested_aliases() {
    let w = Workspace::new();
    let program = r#"use std::partial::{Partible, Partial};
pub type Duo<X> = Pair<X>;
pub type Row<V> = [V; 2];
pub type Data<U, V> = (Duo<V>, Row<U>);
#[derive(Partible)]
pub struct Pair<T: Copy> { pub x: T, pub y: T }
#[derive(Partible)]
pub struct Packet<T: Copy> { pub data: Data<u32, T> }
fn main() -> u32 {
    let mut s: Partial<Packet<u8>> = Packet<u8>::uninit();
    s.data.0.x.write(7);
    s.data.0.y.write(3);
    s.data.1[0].write(1);
    s.data.1[1].write(8);
    let p = s.finish().open().finish();
    (p.data.0.x as u32).wrapping_add(p.data.1[1])
}
"#;
    w.write("packet.prvb", program);
    for backend in ["llvm", "cranelift"] {
        success(w.run(&[
            "build",
            "packet.prvb",
            "--chapter13",
            "--profile",
            "release",
            "--backend",
            backend,
            "-o",
            "packet",
        ]));
        let status = Command::new(w.0.join("packet")).status().unwrap();
        assert_eq!(status.code(), Some(15), "{backend}");
    }
    for missing in ["s.data.0.x.write(7);", "s.data.1[1].write(8);"] {
        w.write("packet.prvb", program.replace(missing, ""));
        let out = w.run(&["check", "packet.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success() && why.contains("P0312") && why.contains("s.finish()"),
            "{why}"
        );
    }
}

#[test]
fn partial_values_derive_through_a_facade() {
    let w = Workspace::new();
    fs::create_dir_all(w.0.join("src/owner")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"packets\"\n");
    let pair = r#"use std::partial::Partible;
#[derive(Partible)]
pub struct Pair<T: Copy> { pub x: T, pub y: T }
"#;
    let facade = "mod inner;\npub use inner::Pair as Position;\n";
    let program = r#"mod owner;
use std::partial::{Partible, Partial};
use owner::Position;
#[derive(Partible)]
struct Packet<T: Copy> { pair: Position<T> }
fn main() -> u32 {
    let mut p: Partial<Packet<u32>> = Packet::uninit();
    p.pair.x.write(6);
    p.pair.y.write(12);
    let q = p.finish();
    q.pair.x.wrapping_add(q.pair.y)
}
"#;
    w.write("src/owner/inner.prvb", pair);
    w.write("src/owner.prvb", facade);
    w.write("src/main.prvb", program);
    success(w.run(&["check", "--chapter13"]));
    for (owner, entry, code) in [
        (
            pair.to_string(),
            program.replace("p.pair.y.write(12);", ""),
            "P0312",
        ),
        (
            pair.to_string(),
            program.replace("use owner::Position;", "use owner::*;"),
            "P0113",
        ),
        (
            pair.replace("pub y: T", "y: T"),
            program.to_string(),
            "P0203",
        ),
    ] {
        w.write("src/owner/inner.prvb", owner);
        w.write("src/main.prvb", entry);
        let out = w.run(&["check", "--chapter13"]);
        let why = text(&out);
        assert!(!out.status.success() && why.contains(code), "{why}");
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn partial_values_generic_product_array_restores_sibling_fields() {
    let w = Workspace::new();
    let program = r#"use std::partial::{Partible, Partial, open, finish};
#[derive(Partible)]
pub struct Pair<T: Copy> { pub x: T, pub y: T }
type Row<T> = [Pair<T>; 2];
fn main() -> u32 {
    let row: Row<u32> = [Pair { x: 5, y: 4 }, Pair { x: 6, y: 8 }];
    let mut p = open<Partial<Row<u32>>, Row<u32>>(row);
    let x = p[0].x.take();
    p[0].x.write(x.wrapping_add(1));
    let q = finish<Partial<Row<u32>>, Row<u32>>(p);
    q[0].x.wrapping_add(q[1].y)
}
"#;
    w.write("rows.prvb", program);
    for backend in ["llvm", "cranelift"] {
        success(w.run(&[
            "build",
            "rows.prvb",
            "--chapter13",
            "--profile",
            "release",
            "--backend",
            backend,
            "-o",
            "rows",
        ]));
        let status = Command::new(w.0.join("rows")).status().unwrap();
        assert_eq!(status.code(), Some(14), "{backend}");
    }
    for (bad, code) in [
        (
            program
                .replace("p[0].x.write(x.wrapping_add(1));", "")
                .replace("let x =", "let _x ="),
            "P0312",
        ),
        (program.replace("p[0].x.write", "p[0].y.write"), "P0312"),
        (
            program.replace(
                "finish<Partial<Row<u32>>, Row<u32>>",
                "finish<Partial<Row<u8>>, Row<u32>>",
            ),
            "P0225",
        ),
    ] {
        w.write("rows.prvb", bad);
        let out = w.run(&["check", "rows.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(!out.status.success() && why.contains(code), "{why}");
    }
}

#[test]
fn partial_values_overwrite_only_after_empty_cleanup() {
    let w = Workspace::new();
    let program = r#"use std::partial::Slot;
#[derive(!Discard)]
pub struct Ticket { pub n: u32 }
pub fn f(t: Ticket) -> Ticket {
    let mut a: [[Slot<Ticket>; 2]; 2] = [[Slot::Empty; 2], [Slot::Empty; 2]];
    a = [[Slot::Empty; 2], [Slot::Empty; 2]];
    a[1][1].write(t);
    a[1][1].take()
}
"#;
    let borrowed = r#"use std::partial::Slot;
pub fn reset<T: ?Discard>(a: &mut [Slot<T>; 2])
    needs(@(matches!(a[0], Slot::Empty)), @(matches!(a[1], Slot::Empty)))
    gives(@(matches!(final!(a)[0], Slot::Empty)), @(matches!(final!(a)[1], Slot::Empty)))
{ a = [Slot::Empty; 2]; }
"#;
    for (good, bad) in [
        (
            program,
            program.replace("    a =", "    a[0][1].write(Ticket { n: 3 });\n    a ="),
        ),
        (
            borrowed,
            borrowed.replace(
                "matches!(a[1], Slot::Empty)",
                "matches!(a[1], Slot::Full(_))",
            ),
        ),
    ] {
        w.write("empty.prvb", good);
        success(w.run(&["check", "empty.prvb", "--chapter13"]));
        w.write("empty.prvb", bad);
        let out = w.run(&["check", "empty.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success() && why.contains("P0311") && why.contains("a ="),
            "{why}"
        );
    }
}

#[test]
fn partial_values_const_lengths_preserve_layout_and_ownership() {
    let w = Workspace::new();
    let lengths = r#"pub struct Holding<T: Copy, const N: usize> { arr: [T; N] }
pub fn materialize<T: Copy, const M: usize>(a: [T; M]) -> Holding<T,M> {
    Holding { arr: a }
}
pub fn keep<const N: usize>(a: [u32; N]) -> [u32; N] { a }
pub fn pass<const M: usize>(a: [u32; M]) -> [u32; M] { keep<M>(a) }
pub fn repeat<const N: usize>(v: u32) -> [u32; N] { [v; N] }
fn bump(x: &mut u32) -> u32 { x = x.wrapping_add(1); x }
fn main() -> u32 {
    let mut count = 0u32;
    let _a: [u32; 0] = keep<0>(repeat<0>(bump(&mut count)));
    let b = keep<2>([7u32, 9u32]);
    let c = pass([1u32, 2u32, 3u32]);
    let d: Holding<u32, 2> = materialize(repeat<2>(4));
    b[1].wrapping_add(c[2]).wrapping_add(d.arr[1]).wrapping_add(count)
}
"#;
    let slots = r#"use std::partial::Slot;
pub fn clear<T: ?Discard, const N: usize>() {
    let _a: [Slot<T>; N] = [Slot::Empty; N];
}
#[derive(!Discard)]
pub struct Ticket { pub x: u32 }
fn main() -> u32 {
    clear<Ticket, 0>();
    clear<Ticket, 2>();
    clear<Ticket, 2048>();
    4
}
"#;
    let values = r#"pub type Row<T, const N: usize> = [T; N];
pub fn count<const N: usize>() -> (r: usize)
    gives(@(r === N))
{ N }
pub fn size<const N: usize>(a: &Row<u32, N>) -> (r: usize)
    gives(@(r === N))
{ a.len() }
pub fn both<const M: usize>(a: &Row<u32, M>) -> (r: usize)
    gives(@(r === M))
{ let _x = size(&a); count<M>() }
fn main() -> u32 {
    let a: Row<u32, 2> = [3u32; 2];
    if both(&a) == 2usize { 2 } else { 0 }
}
"#;
    let step = r#"pub fn next<const N: usize>(i: usize) -> usize
    needs(@(i < N))
{ i + 1 }
fn main() -> u32 { if next<2>(1) == 2usize { 2 } else { 0 } }
"#;
    // A zero-length member has no C field. The body at N=0 must
    // still compile, even when a subscript in it cannot execute.
    let indexed = r#"struct Buffer<const N: usize> { data: [u32; N], next: usize }
fn write<const N: usize>(b: &mut Buffer<N>, x: u32)
    needs(@(b.next < N))
{ let i = b.next; b.data[i] = x; }
fn first<const N: usize>(x: u32) -> u32 {
    let mut b = Buffer { data: [0u32; N], next: 0 };
    let i = b.next;
    if i < N {
        write(&mut b, x);
        return b.data[i];
    }
    0
}
fn main() -> u32 { first<0>(7).wrapping_add(first<2>(12)) }
"#;
    for (program, expected) in [
        (lengths, 17),
        (slots, 4),
        (values, 2),
        (step, 2),
        (indexed, 12),
    ] {
        w.write("capacities.prvb", program);
        for backend in ["llvm", "cranelift", "c"] {
            success(w.run(&[
                "build",
                "capacities.prvb",
                "--chapter13",
                "--profile",
                "release",
                "--backend",
                backend,
                "-o",
                "test-const",
            ]));
            assert_eq!(
                Command::new(w.0.join("test-const"))
                    .status()
                    .unwrap()
                    .code(),
                Some(expected),
                "{backend}"
            );
        }
    }
    for (bad, code) in [
        (lengths.replace("keep<2>", "keep<3>"), "P0200"),
        (lengths.replace("keep<2>", "keep<2u8>"), "P0200"),
        (values.replace("r === M", "r === 2usize"), "P0312"),
        (step.replace("i < N", "i <= N"), "P0312"),
        (lengths.replace("keep<M>", "keep<2>"), "P0200"),
        (
            lengths.replace("Holding<u32, 2>", "Holding<u32, 0>"),
            "P0200",
        ),
        (
            slots
                .split("fn main")
                .next()
                .unwrap()
                .replace("usize>()", "usize>(x: T)")
                .replace("Slot::Empty; N", "Slot::Full(x); N"),
            "P0225",
        ),
    ] {
        w.write("capacities.prvb", bad);
        let out = w.run(&["check", "capacities.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(!out.status.success() && why.contains(code), "{why}");
    }
}

#[test]
fn partial_values_empty_generic_products_preserve_evidence_until_cleanup() {
    let w = Workspace::new();
    let source = r#"use std::partial::Slot;

pub struct Empty<T: ?Discard, const N: usize> {
    data: [Slot<T>; N],
    empty: @(forall |j: Nat| j < N ==> matches!(data[j], Slot::Empty)),
}
pub struct Outer<T: ?Discard, const N: usize> {
    inner: Empty<T, N>,
    count: usize,
}

pub fn end<T: ?Discard, const N: usize>(_value: Empty<T, N>) {}
pub fn nested<T: ?Discard, const N: usize>(_value: Outer<T, N>) {}
pub fn pair<T: ?Discard, const N: usize>(_value: (Empty<T, N>, Empty<T, N>)) {}
"#;
    w.write("empty.prvb", source);
    success(w.run(&["check", "empty.prvb", "--chapter13"]));
    for bad in [
        source.replace("j < N ==>", "1usize <= j && j < N ==>"),
        source.replace("    data:", "    other: [Slot<T>; N],\n    data:"),
        source.replace("    data:", "    ticket: T,\n    data:"),
        source.replace("pub struct ", "#[derive(!Discard)]\npub struct "),
    ] {
        w.write("empty.prvb", bad);
        let out = w.run(&["check", "empty.prvb", "--chapter13"]);
        assert!(
            !out.status.success() && text(&out).contains("P0311"),
            "{}",
            text(&out)
        );
    }
}

#[test]
fn partial_values_empty_generic_grid_checks_every_row_and_column() {
    let w = Workspace::new();
    let source = r#"use std::partial::Slot;
pub struct Grid<T: ?Discard, const M: usize, const N: usize> {
    data: [[Slot<T>; M]; N],
    empty: @(forall |i: Nat| i < N ==> forall |j: Nat| j < M ==> matches!(data[i][j], Slot::Empty)),
}
pub fn clear<T: ?Discard, const M: usize, const N: usize>(_grid: Grid<T, M, N>) {}
"#;
    w.write("grid.prvb", source);
    success(w.run(&["check", "grid.prvb", "--chapter13"]));
    for bad in [
        source.replace("i < N", "1usize <= i && i < N"),
        source.replace("j < M", "1usize <= j && j < M"),
        source.replace("    data:", "    other: [[Slot<T>; M]; N],\n    data:"),
    ] {
        w.write("grid.prvb", bad);
        let out = w.run(&["check", "grid.prvb", "--chapter13"]);
        assert!(
            !out.status.success() && text(&out).contains("P0311"),
            "{}",
            text(&out)
        );
    }
}

#[test]
fn partial_values_empty_generic_builder_can_end_at_zero_length() {
    let w = Workspace::new();
    let program = r#"use std::partial::Filling;
#[derive(!Discard)]
pub struct Ticket { pub x: u32 }
pub fn clear<T: ?Discard, const N: usize>(b: Filling<T, N>)
    needs(@(b.len === 0usize))
{}
fn empty<T: ?Discard, const N: usize>() {
    let _b: Filling<T, N> = Filling::new();
}
fn main() -> u32 {
    empty<Ticket, 0>();
    empty<Ticket, 2048>();
    12
}
"#;
    w.write("builder.prvb", program);
    for backend in ["llvm", "cranelift", "c"] {
        success(w.run(&[
            "build",
            "builder.prvb",
            "--chapter13",
            "--profile",
            "release",
            "--backend",
            backend,
            "-o",
            "builder",
        ]));
        assert_eq!(
            Command::new(w.0.join("builder")).status().unwrap().code(),
            Some(12),
            "{backend}"
        );
    }
    w.write(
        "builder.prvb",
        program.replace("    needs(@(b.len === 0usize))", ""),
    );
    let out = w.run(&["check", "builder.prvb", "--chapter13"]);
    assert!(
        !out.status.success() && text(&out).contains("P0311"),
        "{}",
        text(&out)
    );
}

#[test]
fn partial_values_nested_slot_arrays_require_current_evidence() {
    let w = Workspace::new();
    w.write(
        "nested.prvb",
        r#"use std::partial::Slot;
pub fn clear<T: ?Discard, const M: usize, const N: usize>(a: [[Slot<T>; M]; N])
    needs(@(forall |i: Nat| i < N ==> forall |j: Nat| j < M ==> matches!(a[i][j], Slot::Empty)))
{}
"#,
    );
    success(w.run(&["check", "nested.prvb", "--chapter13"]));
    for bad in [
        r#"use std::partial::Slot;
pub fn clear<T: ?Discard, const M: usize, const N: usize>(
    _a: [[Slot<T>; M]; N], b: &[[Slot<T>; M]; N],
)
    needs(@(forall |i: Nat| i < N ==> forall |j: Nat| j < M ==> matches!(b[i][j], Slot::Empty)))
{}
"#,
        r#"use std::partial::Slot;
pub fn fill_one<T: ?Discard, const M: usize, const N: usize>(
    a: [[Slot<T>; M]; N], i: usize, j: usize, x: T,
)
    needs(@(i < N), @(j < M), @(matches!(a[i][j], Slot::Empty)),
          @(forall |r: Nat| r < N ==> forall |c: Nat| c < M ==> matches!(a[r][c], Slot::Empty)))
{
    let mut b = a;
    b[i][j].write(x);
}
"#,
    ] {
        w.write("nested.prvb", bad);
        let out = w.run(&["check", "nested.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(!out.status.success() && why.contains("P0311"), "{why}");
    }
}

#[test]
fn partial_values_filling_checks_capacity_and_prefix_access() {
    let w = Workspace::new();
    let read = include_str!("../../../../perf/partial/grow.prvb");
    let program = format!("{read}\nfn main() -> u32 {{ grow(12) }}\n");
    w.write("prefix.prvb", program);
    for backend in ["llvm", "cranelift", "c"] {
        success(w.run(&[
            "build",
            "prefix.prvb",
            "--chapter13",
            "--profile",
            "release",
            "--backend",
            backend,
            "-o",
            "prefix",
        ]));
        assert_eq!(
            Command::new(w.0.join("prefix")).status().unwrap().code(),
            Some(12),
            "{backend}"
        );
    }
    for bad in [
        r#"use std::partial::Filling;

fn main() -> u32 {
    let b: Filling<u32, 2> = Filling::new();
    let a = b.complete(); a[0]
}
"#
        .to_owned(),
        r#"use std::partial::Filling;

fn main() -> u32 {
    let mut b: Filling<u32, 0> = Filling::new();
    b.push(1);
    0
}
"#
        .to_owned(),
        read.replace("a.get(0)", "a.get(1)"),
    ] {
        w.write("prefix.prvb", bad);
        let out = w.run(&["check", "prefix.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(!out.status.success() && why.contains("P0312"), "{why}");
    }
}

#[test]
fn partial_values_filling_checks_preserved_payloads() {
    let w = Workspace::new();
    let program = r#"use std::partial::Filling;
pub fn check(first: u32, second: u32) -> (v: u32)
    gives(@(v === first))
{
    let mut a: Filling<u32, 2> = Filling::new();
    a.push(first);
    a.push(second);
    a.get(0)
}
fn main() -> u32 { check(12, 17) }
"#;
    for source in [
        program.to_string(),
        program.replace("a.get(0)", "let values = a.complete(); values[0]"),
    ] {
        w.write("preserve.prvb", source);
        success(w.run(&["check", "preserve.prvb", "--chapter13"]));
    }
    for bad in [
        program.replace("v === first", "v === second"),
        program.replace("a.push(second);", "").replace(
            "a.get(0)",
            "let mut b: Filling<u32, 1> = Filling::new(); b.push(second); b.get(0)",
        ),
    ] {
        w.write("preserve.prvb", bad);
        let out = w.run(&["check", "preserve.prvb", "--chapter13"]);
        assert!(
            !out.status.success() && text(&out).contains("P0312"),
            "{}",
            text(&out)
        );
    }
}

#[test]
fn partial_values_saved_models_survive_moves_and_keep_their_version() {
    let w = Workspace::new();
    // Check the public model at every index while the supplying array
    // has already been moved into its partial representation.
    w.write(
        "snapshot.prvb",
        r#"use std::partial::{open, Slot};
pub fn slot<T: ?Discard, const N: usize>(values: [T; N]) -> [Slot<T>; N] {
    let before = model!(values);
    let a = open<[Slot<T>; N], [T; N]>(values);
    let _r: @(forall |j: Nat| j < N ==> a[j] === Slot::Full(before[j])) = _;
    a
}
fn main() -> u32 { 12 }
"#,
    );
    success(w.run(&["check", "snapshot.prvb", "--chapter13"]));
    let swap = r#"pub fn swap(a: &mut [u32; 2], x: u32) -> (out: u32)
    gives(@(out === a[0]), @(final!(a)[0] === x))
{
    let before = model!(a);
    let v = a[0];
    a[0] = x;
    let _correct: @(v === before[0]) = _;
    v
}
fn main() -> u32 {
    let mut a: [u32;2] = [12, 14];
    swap(&mut a, 8)
}
"#;
    w.write("snapshot.prvb", swap);
    for backend in ["llvm", "cranelift", "c"] {
        success(w.run(&[
            "build",
            "snapshot.prvb",
            "--chapter13",
            "--profile",
            "release",
            "--backend",
            backend,
            "-o",
            "snapshot",
        ]));
        assert_eq!(
            Command::new(w.0.join("snapshot")).status().unwrap().code(),
            Some(12),
            "{backend}"
        );
    }
    for bad in [
        swap.replace("v === before", "a[0] === before"),
        swap.replace("before[0]", "before[2]"),
        r#"pub fn wrong(a: [u32; 2], b: [u32; 2]) {
    let first = model!(a);
    let second = model!(b);
    let _eq: @(first[0] === second[0]) = _;
}
fn main() -> u32 { 0 }
"#
        .to_string(),
    ] {
        w.write("snapshot.prvb", bad);
        let out = w.run(&["check", "snapshot.prvb", "--chapter13"]);
        assert!(
            !out.status.success() && text(&out).contains("P0312"),
            "{}",
            text(&out)
        );
    }
}

#[test]
fn partial_values_model_capture_requires_a_whole_value() {
    let w = Workspace::new();
    for (bad, code) in [
        (
            r#"pub struct Item { pub n: u32 }
pub struct Pair { pub l: Item, pub r: Item }
fn main() -> u32 {
    let mut p = Pair { l: Item { n: 12 }, r: Item { n: 5 } };
    let x = p.l;
    let _before = model!(p);
    p.l = x;
    p.l.n
}
"#,
            "P0304",
        ),
        (
            r#"pub struct Item { pub n: u32 }
fn main() -> u32 {
    let x = Item { n: 12 };
    let y = x;
    let _before = model!(x);
    y.n
}
"#,
            "P0310",
        ),
    ] {
        w.write("late.prvb", bad);
        let out = w.run(&["check", "late.prvb", "--chapter13"]);
        assert!(
            !out.status.success() && text(&out).contains(code),
            "{}",
            text(&out)
        );
    }
}

#[test]
fn partial_values_saved_models_keep_dynamic_indices() {
    let w = Workspace::new();
    let source = r#"pub fn read(a: &[u32; 4], i: usize) -> u32
    needs(@(i < 4usize))
{
    let before = model!(a);
    let out = a[i];
    let _p: @(out === before[i]) = _;
    out
}
fn main() -> u32 { let a: [u32;4] = [1, 12, 3, 4]; read(&a, 1) }
"#;
    w.write("index.prvb", source);
    success(w.run(&["check", "index.prvb", "--chapter13"]));
    w.write("index.prvb", source.replace("before[i]", "before[0]"));
    let out = w.run(&["check", "index.prvb", "--chapter13"]);
    assert!(
        !out.status.success() && text(&out).contains("P0312"),
        "{}",
        text(&out)
    );
}

#[test]
fn partial_values_frame_requires_coverage_at_the_read_index() {
    let w = Workspace::new();
    let source = r#"use std::partial::Slot;
pub fn read<T: ?Discard, const N: usize>(a: &[Slot<T>;N], b: &[Slot<T>;N], i: usize, n: usize, x: &T)
    needs(@(i < n), @(i < N),
          @(forall |j: Nat| j < n && j < N ==> a[j] === Slot::Full(x)),
          @(forall |j: Nat| j < n && j < N ==> b[j] === a[j]))
    gives(@(b[i] === Slot::Full(x)))
{}
fn main() -> u32 { 0 }
"#;
    w.write("frame.prvb", source);
    success(w.run(&["check", "frame.prvb", "--chapter13"]));
    for bad in [
        source.replace("b[j] === a[j]", "b[j] === b[j]"),
        source.replace("j < n && j < N ==> b[j]", "j < i && j < N ==> b[j]"),
    ] {
        w.write("frame.prvb", bad);
        let out = w.run(&["check", "frame.prvb", "--chapter13"]);
        assert!(
            !out.status.success() && text(&out).contains("P0312"),
            "{}",
            text(&out)
        );
    }
}

#[test]
fn partial_values_empty_prefix_requires_an_impossible_index() {
    let w = Workspace::new();
    let program = r#"use std::partial::Slot;
pub fn prefix<T: ?Discard, const N: usize>(a: &[Slot<T>; N], i: usize, x: &T)
    needs(@(i === 0usize))
    gives(@(forall |j: Nat| j < i && j < N ==> a[j] === Slot::Full(x)))
{}
fn main() -> u32 { 0 }
"#;
    w.write("empty.prvb", program);
    success(w.run(&["check", "empty.prvb", "--chapter13"]));
    w.write(
        "empty.prvb",
        program.replace("i === 0usize", "i === 1usize"),
    );
    let out = w.run(&["check", "empty.prvb", "--chapter13"]);
    assert!(
        !out.status.success() && text(&out).contains("P0312"),
        "{}",
        text(&out)
    );
}

#[test]
fn partial_values_indexed_take_retains_its_payload_model() {
    let w = Workspace::new();
    let source = r#"use std::partial::Slot;

pub fn extract<T: ?Discard, const N: usize>(values: &[T; N], a: &mut [Slot<T>; N], i: usize) -> (v: T)
    needs(@(i < N),
          @(forall |j: Nat| i <= j && j < N ==> matches!(a[j], Slot::Full(_))),
          @(forall |j: Nat| i <= j && j < N ==> a[j] === Slot::Full(values[j])))
    gives(@(v === values[i]))
{
    a[i].take()
}
"#;
    w.write("read.prvb", source);
    success(w.run(&["check", "read.prvb", "--chapter13"]));
    // Knowing the tag alone never implies a payload equation.
    w.write("read.prvb",source.replace(
        "Slot::Full(_))),\n          @(forall |j: Nat| i <= j && j < N ==> a[j] === Slot::Full(values[j]))",
        "Slot::Full(_)))"));
    let out = w.run(&["check", "read.prvb", "--chapter13"]);
    assert!(
        !out.status.success() && text(&out).contains("P0312"),
        "{}",
        text(&out)
    );
}

#[test]
fn partial_values_map_preserves_the_step_at_each_index() {
    let w = Workspace::new();
    let caller = r#"use std::partial::{MapStep, map};

pub fn checked_map<T: ?Discard, U: ?Discard, S: MapStep<T, U>, const N: usize>(
    values: [T; N], step: &S, i: usize, k: usize
) -> (out: [U; N])
    needs(@(i < N), @(k < N))
    gives(@(out[i] === S::result(values[i])))
{ map<T, U, S, N>(values, &step) }
"#;
    w.write("client.prvb", caller);
    success(w.run(&["check", "client.prvb", "--chapter13"]));
    w.write("client.prvb", caller.replace("values[i]", "values[k]"));
    let out = w.run(&["check", "client.prvb", "--chapter13"]);
    assert!(
        !out.status.success() && text(&out).contains("P0312"),
        "{}",
        text(&out)
    );
}

#[test]
fn partial_values_map_requires_the_right_input_and_step() {
    let w = Workspace::new();
    let store = r#"use std::partial::{Slot, MapStep};

pub fn install<T: ?Discard, U: ?Discard, S: MapStep<T, U>, const N: usize>(
    values: &[T; N], other: &[T; N], a: &mut [Slot<U>; N], i: usize, y: U, _s: &S
)
    needs(@(i < N),
          @(y === S::result(values[i])),
          @(matches!(a[i], Slot::Empty)),
          @(forall |j: Nat| j < i && j < N ==> a[j] === Slot::Full(S::result(values[j]))))
    gives(@(forall |j: Nat| j < i + 1 && j < N ==> final!(a)[j] === Slot::Full(S::result(values[j]))))
{ a[i].write(y); }
"#;
    w.write("store.prvb", store);
    success(w.run(&["check", "store.prvb", "--chapter13"]));
    for bad in [
        store.replace("result(values[i])", "result(other[i])"),
        store.replace("          @(y === S::result(values[i])),\n", ""),
    ] {
        w.write("store.prvb", bad);
        let out = w.run(&["check", "store.prvb", "--chapter13"]);
        assert!(
            !out.status.success() && text(&out).contains("P0312"),
            "{}",
            text(&out)
        );
    }
}

#[test]
fn partial_values_const_slot_arrays_preserve_exact_elements() {
    let w = Workspace::new();
    let symbolic = r#"use std::partial::{Slot, open, finish};

pub fn split<T: ?Discard, const N: usize>(a: [T; N]) -> (r: [Slot<T>; N])
    gives(@(forall |j: Nat| j < N ==> matches!(r[j], Slot::Full(_))),
          @(forall |j: Nat| j < N ==> r[j] === Slot::Full(a[j])))
{ open<[Slot<T>; N], [T; N]>(a) }

pub fn join<T: ?Discard, const N: usize>(a: [Slot<T>; N]) -> (r: [T; N])
    needs(@(forall |j: Nat| j < N ==> matches!(a[j], Slot::Full(_))))
    gives(@(forall |j: Nat| j < N ==> a[j] === Slot::Full(r[j])))
{ finish<[Slot<T>; N], [T; N]>(a) }

pub fn pass<T: ?Discard, const N: usize>(a: [T; N]) -> [T; N] {
    finish<[Slot<T>; N], [T; N]>(open<[Slot<T>; N], [T; N]>(a))
}

#[derive(!Discard)]
pub struct Ticket { pub x: u32 }

fn main() -> u32 {
    let _empty = pass([0u32; 0]);
    let a = pass([Ticket { x: 1 }, Ticket { x: 2 }]);
    let b = join(split(a));
    let mut slots = open<[Slot<Ticket>; 2], [Ticket; 2]>(b);
    let Ticket { x: first } = slots[0].take();
    let Ticket { x: second } = slots[1].take();
    first.wrapping_mul(10).wrapping_add(second)
}
"#;
    let large = r#"use std::partial::{Slot, open, finish};
fn main() -> u32 {
    let a = [7u32; 2048];
    let mut b = open<[Slot<u32>; 2048], [u32; 2048]>(a);
    let _x = b[2047].take();
    b[2047].write(5);
    let c = finish<[Slot<u32>; 2048], [u32; 2048]>(b);
    a[2047].wrapping_add(c[2047])
}
"#;
    for program in [symbolic, large] {
        w.write("convert.prvb", program);
        for backend in ["llvm", "cranelift", "c"] {
            success(w.run(&[
                "build",
                "convert.prvb",
                "--chapter13",
                "--profile",
                "release",
                "--backend",
                backend,
                "-o",
                "convert",
            ]));
            assert_eq!(
                Command::new(w.0.join("convert")).status().unwrap().code(),
                Some(12),
                "{backend}"
            );
        }
    }
    for (bad, code) in [
        (
            r#"use std::partial::{Slot, finish};
pub fn gap<T: ?Discard, const N: usize>(a: [Slot<T>; N]) -> [T; N] {
    finish<[Slot<T>; N], [T; N]>(a)
}
"#,
            "P0312",
        ),
        (
            r#"use std::partial::{Slot, finish};
pub fn gap<const N: usize>(a: [Slot<u32>; N], i: usize) -> [u32; N]
    needs(@(i < N), @(forall |j: Nat| j < N ==> matches!(a[j], Slot::Full(_))))
{
    let mut data = a;
    let _x = data[i].take();
    finish<[Slot<u32>; N], [u32; N]>(data)
}
"#,
            "P0312",
        ),
        (
            r#"use std::partial::{Slot, open, finish};

pub fn split<T: Copy, const N: usize>(a: [T; N], b: [T; N]) -> (r: [Slot<T>; N])
    gives(@(forall |j: Nat| j < N ==> matches!(r[j], Slot::Full(_))),
          @(forall |j: Nat| j < N ==> r[j] === Slot::Full(b[j])))
{ open<[Slot<T>; N], [T; N]>(a) }

"#,
            "P0312",
        ),
        (
            r#"use std::partial::{Slot, open};
pub fn wrong<T: ?Discard, const N: usize, const M: usize>(a: [T; N]) -> [Slot<T>; M] {
    open<[Slot<T>; M], [T; N]>(a)
}
"#,
            "P0225",
        ),
        (
            r#"use std::partial::open;
pub union Slot<T: ?Discard> { Empty, Full(T) }
pub fn wrong<T: ?Discard, const N: usize>(a: [T; N]) -> [Slot<T>; N] {
    open<[Slot<T>; N], [T; N]>(a)
}
"#,
            "P0225",
        ),
    ] {
        w.write("convert.prvb", bad);
        let out = w.run(&["check", "convert.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(!out.status.success() && why.contains(code), "{why}");
    }
}

#[test]
fn partial_values_require_a_whole_input_to_open() {
    let w = Workspace::new();
    let source = r#"use std::partial::{Partible, Partial};
#[derive(Partible)]
pub struct Item { pub n: u32 }
#[derive(Partible)]
pub struct Pair { pub left: Item, pub right: Item }
fn main() -> u32 {
    let mut p = Pair { left: Item { n: 7 }, right: Item { n: 5 } };
    let a = p.left;
    let b: Partial<Item> = p.right.open();
    p.right = b.finish();
    p.left = a;
    let q: Partial<Pair> = p.open();
    let r = q.finish();
    r.left.n.wrapping_add(r.right.n)
}
"#;
    w.write("pair.prvb", source);
    success(w.run(&["check", "pair.prvb", "--chapter13"]));
    let missing = source
        .replace("let a =", "let _a =")
        .replace("    p.left = a;\n", "");
    let nested = missing
        .replace(
            "fn main()",
            "pub struct Outer { pub pair: Pair }\nfn main()",
        )
        .replace("let mut p = Pair", "let mut outer = Outer { pair: Pair")
        .replace("n: 5 } };", "n: 5 } } };")
        .replace("p.", "outer.pair.");
    let via = missing
        .replace(
            "fn main()",
            "fn as_slot<T>(x: T) -> std::partial::Slot<T> { std::partial::open<T>(x) }\nfn main()",
        )
        .replace("let q: Partial<Pair> = p.open();", "let q = as_slot(p);");
    let abstract_call = |text: &str| {
        text.replace(
            "fn main()",
            r#"fn staged<T: Partible>(x: T) -> T {
    let p = std::partial::open<Partial<T>, T>(x);
    std::partial::finish<Partial<T>, T>(p)
}
fn main()"#,
        )
        .replace("let q: Partial<Pair> = p.open();", "let q = staged(p);")
        .replace("let r = q.finish();", "let r = q;")
    };
    w.write("pair.prvb", abstract_call(source));
    success(w.run(&["check", "pair.prvb", "--chapter13"]));
    for (bad, field) in [
        (missing.clone(), "p.left"),
        (
            missing.replace("p.open()", "std::partial::open<Partial<Pair>, Pair>(p)"),
            "p.left",
        ),
        (
            missing.replace(
                "let q: Partial<Pair> = p.open();",
                "let q = std::partial::open<Pair>(p);",
            ),
            "p.left",
        ),
        (via, "p.left"),
        (abstract_call(&missing), "p.left"),
        (nested, "outer.pair.left"),
    ] {
        w.write("pair.prvb", bad);
        let out = w.run(&["check", "pair.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success()
                && why.contains("P0304")
                && why.contains(&format!("Restore `{field}` before using the whole value")),
            "{why}"
        );
    }
}

#[test]
fn partial_values_open_places_keep_enclosing_drop_and_linear_obligations() {
    let w = Workspace::new();
    let destructor = r#"#[derive(!Discard)]
pub struct Ticket { pub n: u32 }
pub struct AutoTicket { pub t: Ticket }
impl Drop for AutoTicket {
    fn drop(&mut self) { let Ticket { n: _n } = self.t; }
}
pub fn test(a: AutoTicket) -> Ticket { a.t }
"#;
    let linear = r#"#[derive(!Discard)]
pub struct Ticket { pub n: u32 }
#[derive(!Discard)]
pub struct Wrap { pub t: Ticket }
pub fn test(a: &mut Wrap, b: Wrap) -> Ticket {
    let t = a.t;
    a = b;
    t
}
"#;
    for bad in [destructor, linear] {
        w.write("ticket.prvb", bad);
        let out = w.run(&["check", "ticket.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success()
                && why.contains("P0304")
                && why.contains("a field is still moved out"),
            "{why}"
        );
    }
}

#[test]
fn partial_values_check_arguments_of_generic_companions_and_opaque_leaves() {
    let w = Workspace::new();
    let mixed = r#"use std::partial::{Partible, Partial, open, finish};
#[derive(Partible)]
pub struct Duo<T: Copy> { pub a: T, pub b: T }
type Two<A, B> = (Duo<A>, Duo<B>);
fn through<A: Copy, B: Copy>(a: Two<A,B>) -> Two<A,B> {
    let p: Partial<Two<A,B>> = open<Partial<Two<A,B>>, Two<A,B>>(a);
    finish<Partial<Two<A,B>>, Two<A,B>>(p)
}
fn main() -> u32 { let answer = through((Duo { a: 27u32, b: 4u32 }, Duo { a: 9u8, b: 1u8 })); answer.0.a }
"#;
    let opaque = r#"use std::partial::{Partible, Partial, Slot, open, finish};
pub struct Opaque<T: Copy> { pub x: T }
impl<T: Copy> Partible for Opaque<T> { type Partial = Slot<Opaque<T>>; }
fn through<T: Copy>(a: Opaque<T>) -> Opaque<T> {
    let p: Partial<Opaque<T>> = open<Partial<Opaque<T>>, Opaque<T>>(a);
    finish<Partial<Opaque<T>>, Opaque<T>>(p)
}
fn main() -> u32 { let answer = through(Opaque { x: 27u32 }); answer.x }
"#;
    for (good, bad) in [
        (
            mixed,
            mixed.replace("finish<Partial<Two<A,B>>", "finish<Partial<Two<B,A>>"),
        ),
        (
            opaque,
            opaque.replace(
                "type Partial = Slot<Opaque<T>>",
                "type Partial = Slot<Opaque<u8>>",
            ),
        ),
    ] {
        w.write("generic.prvb", good);
        success(w.run(&["check", "generic.prvb", "--chapter13"]));
        w.write("generic.prvb", bad);
        let out = w.run(&["check", "generic.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(!out.status.success() && why.contains("P0225"), "{why}");
    }
}

#[test]
fn partial_values_full_views_restore_the_final_payload_and_same_storage() {
    let w = Workspace::new();
    for program in [
        r#"
use std::partial::{Partible, Partial, get, get_mut, open, finish};
#[derive(Partible)]
pub struct Pair {pub x: u32, pub y: u32}
fn loan<T: ?Discard + Partible>(x: T) -> T {
    let mut s = open<Partial<T>, T>(x);
    { let _b = &get<Partial<T>, T>(&s); }
    { let _b = &mut get_mut<Partial<T>, T>(&mut s); }
    finish<Partial<T>, T>(s)
}
fn main() -> u32 {
    let p = loan(Pair { x: 7, y: 5 });
    loan(p.x).wrapping_add(p.y)
}
"#,
        r#"
use std::partial::{Partible, Partial, get_mut, open, finish};
#[derive(Partible)]
pub struct Pair {pub x: u32, pub y: u32}
fn change<T: Partible>(x: T, y: T) -> (z: T)
    gives(@(z === y))
{
    let mut s = open<Partial<T>, T>(x);
    get_mut<Partial<T>, T>(&mut s) = y;
    finish<Partial<T>, T>(s)
}
fn main() -> u32 {
    let p = change(Pair { x: 2, y: 4 }, Pair { x: 7, y: 5 });
    change(1u32, p.x).wrapping_add(p.y)
}
"#,
        r#"
use std::partial::{Partible, Partial, Slot, get, get_mut, open, finish};
#[derive(!Discard)]
pub struct Ticket { pub x: u32 }
impl Partible for Ticket { type Partial = Slot<Ticket>; }
fn loan<T: ?Discard + Partible>(x: T) -> T {
    let mut s = open<Partial<T>, T>(x);
    { let _b = &get<Partial<T>, T>(&s); }
    { let _b = &mut get_mut<Partial<T>, T>(&mut s); }
    finish<Partial<T>, T>(s)
}
fn main() -> u32 {
    let Ticket { x } = loan(Ticket { x: 12 });
    x
}
"#,
        r#"
use std::partial::{Slot, get_mut};
fn change(s: &mut [Slot<u32>], i: usize) -> u32
    needs(@(i < s.len()), @(forall |k: Nat| k < s.len() ==> matches!(s[k], Slot::Full(_))))
    gives(@(final!(s).len() === s.len()),
          @(forall |k: Nat| k < final!(s).len() ==> matches!(final!(s)[k], Slot::Full(_))),
          @(final!(s)[i] === Slot::Full(12)))
{
    { let a = &mut get_mut<[Slot<u32>], [u32]>(&mut s); a[i] = 12; }
    s[i].get()
}
fn main() -> u32 {
    let mut s = [Slot::Full(4u32), Slot::Full(7u32), Slot::Full(9u32)];
    change(&mut s[1..3], 1)
}
"#,
        r#"
use std::partial::{Slot, get, get_mut};
pub fn touch(s: &mut [Slot<u32>]) -> u32
    needs(@(s.len() > 0), @(forall |i: Nat| i < s.len() ==> matches!(s[i], Slot::Full(_))))
    gives(@(forall |i: Nat| i < final!(s).len() ==> matches!(final!(s)[i], Slot::Full(_))))
{
    get_mut<[Slot<u32>], [u32]>(&mut s)[0] = 12;
    get<[Slot<u32>], [u32]>(&s)[0]
}
fn main() -> u32 {
    let mut s = [Slot::Full(6u32); 2];
    touch(&mut s[0..2])
}
"#,
        r#"
use std::partial::{Slot, get};
pub fn read(s: &[Slot<u32>]) -> u32
    needs(@(s.len() > 0), @(forall |i: Nat| i < s.len() ==> matches!(s[i], Slot::Full(_))))
{ get<[Slot<u32>], [u32]>(&s)[0] }
fn main() -> u32 {
    let s = [Slot::Full(12u32);2];
    read(&s[0..2])
}
"#,
        r#"
use std::partial::{Slot, get};
fn main() -> u32 {
    let s: [Slot<u32>; 0] = [];
    let a = &get<[Slot<u32>], [u32]>(&s[0..0]);
    if a.len() == 0 { 12 } else { 0 }
}
"#,
        r#"
fn main() -> u32 {
    let mut s = [3u32, 4, 6];
    { let a = &mut s[1..3]; a[0] = 12; }
    s[1]
}
"#,
        r#"
use std::partial::{Partible, Partial, get_mut};
#[derive(Partible)]
pub struct Packet { pub data: [u32; 2] }
fn main() -> u32 {
    let mut s = Packet { data: [3, 4] }.open();
    get_mut<Partial<Packet>, Packet>(&mut s).data[1] = 12;
    let v = s.finish(); v.data[1]
}
"#,
        r#"
use std::partial::{Partible, Partial, get_mut};
#[derive(Partible)]
pub struct Packet { pub data: [u32; 2] }
fn main() -> u32 {
    let mut s = Packet::uninit();
    s.data[0].write(3);
    s.data[1].write(7);
    get_mut<Partial<Packet>, Packet>(&mut s).data[1] = 12;
    let v = s.finish(); v.data[1]
}
"#,
        r#"
use std::partial::{Slot, get};
fn main() -> u32 {
    let s = [Slot::Full(12u32), Slot::Full(7u32)];
    get<[Slot<u32>; 2], [u32; 2]>(&s)[0]
}
"#,
        r#"
use std::partial::{Slot, get, get_mut, open, finish};
fn change(s: &mut [Slot<u32>; 2])
    needs(@(forall |j: Nat| j < 2 ==> matches!(s[j], Slot::Full(_))))
    gives(@(forall |j: Nat| j < 2 ==> matches!(final!(s)[j], Slot::Full(_))),
          @(final!(s)[1] === Slot::Full(12)))
{
    let x = get<[Slot<u32>; 2], [u32; 2]>(&s)[0];
    get_mut<[Slot<u32>; 2], [u32; 2]>(&mut s) = [x,12];
}
fn main() -> u32 {
    let mut s = open<[Slot<u32>; 2], [u32; 2]>([7,8]);
    change(&mut s);
    let a = finish<[Slot<u32>; 2], [u32; 2]>(s);
    a[1]
}
"#,
        r#"
use std::partial::{Slot, Partible, Partial, get, get_mut};
#[derive(Partible)]
pub struct Pair { pub x: u32, pub y: u32 }

fn change(s: &mut Partial<Pair>)
    needs(@(matches!(s.x, Slot::Full(_))), @(matches!(s.y, Slot::Full(_))))
    gives(@(matches!(final!(s).x, Slot::Full(_))), @(matches!(final!(s).y, Slot::Full(_))),
          @(final!(s).y === Slot::Full(12)))
{
    get_mut<Partial<Pair>, Pair>(&mut s).y = 12;
}
fn main() -> u32 {
    let mut s = Pair { x: 7, y: 1 }.open();
    change(&mut s);
    get<Partial<Pair>, Pair>(&s).y
}
"#,
        r#"
use std::partial::{Partible, Partial, get, get_mut};
#[derive(Partible)]
pub struct Pair<T> { pub x: T, pub y: T }
#[derive(Partible)]
pub struct Line<T> { pub a: Pair<T>, pub b: Pair<T> }
fn main() -> u32 {
    let mut s = Line { a: Pair { x: 5u32, y: 3u32 }, b: Pair { x: 8u32, y: 4u32 } }.open();
    let a = get<Partial<Line<u32>>, Line<u32>>(&s).b.x;
    get_mut<Partial<Line<u32>>, Line<u32>>(&mut s).a.y = a;
    let r = s.finish();
    r.a.y.wrapping_add(r.b.y)
}
"#,
        r#"
use std::partial::{Slot, get, get_mut};
type A = (Slot<u32>, Slot<u32>);
type B = (u32, u32);
fn main() -> u32 {
    let mut s = (Slot::Full(7u32),Slot::Full(5u32));
    let _a = get<A, B>(&s).0;
    get_mut<A, B>(&mut s).1 = 12;
    s.1.get()
}
"#,
        r#"
use std::partial::{Slot, get, get_mut};
fn main() -> u32 {
    let mut s = [Slot::Full(7u32); 2];
    get_mut<[Slot<u32>; 2], [u32; 2]>(&mut s)[0] = 12;
    get<[Slot<u32>; 2], [u32; 2]>(&s)[0]
}
"#,
        r#"
use std::partial::{Slot, get_mut, get, open, finish};
#[derive(!Discard)]
pub struct Ticket { pub x: u32 }
fn demo<T: ?Discard, const N: usize>(a: [T; N]) -> [T; N] {
    let mut s = open<[Slot<T>; N], [T; N]>(a);
    { let _p = &get<[Slot<T>; N], [T; N]>(&s); }
    { let _p = &mut get_mut<[Slot<T>; N], [T; N]>(&mut s); }
    finish<[Slot<T>; N], [T; N]>(s)
}
fn main() -> u32 {
    let t = demo([Ticket { x: 12u32 }]);
    let mut s = open<[Slot<Ticket>; 1], [Ticket; 1]>(t);
    let Ticket { x } = s[0].take();
    x
}
"#,
        r#"
use std::partial::{Slot, get_mut, get, open, finish};
fn demo<T: ?Discard, const N: usize>(a: [T; N]) -> [T; N] {
    let mut s = open<[Slot<T>; N], [T; N]>(a);
    { let _p = &get<[Slot<T>; N], [T; N]>(&s); }
    { let _p = &mut get_mut<[Slot<T>; N], [T; N]>(&mut s); }
    finish<[Slot<T>; N], [T; N]>(s)
}
fn main() -> u32 {
    let _t: [u32; 0] = demo([]);
    12
}
"#,
        r#"
use std::partial::{Slot, get, get_mut};
fn main() -> u32 {
    let mut s = Slot::Full(7u32);
    get_mut(&mut s) = 12;
    get(&s)
}
"#,
    ] {
        w.write("borrow.prvb", program);
        for profile in ["release", "dev"] {
            for backend in ["llvm", "cranelift", "c"] {
                success(w.run(&[
                    "build",
                    "borrow.prvb",
                    "--chapter13",
                    "--backend",
                    backend,
                    "--profile",
                    profile,
                    "-o",
                    "borrow",
                ]));
                assert_eq!(
                    Command::new(w.0.join("borrow")).status().unwrap().code(),
                    Some(12),
                    "{backend} {profile} {program}"
                );
            }
        }
    }
}

#[test]
fn partial_values_full_views_preserve_an_untouched_element_inside_the_loan() {
    let w = Workspace::new();
    let program = r#"use std::partial::{Slot, get_mut};
fn main() -> u32 {
    let mut s = [Slot::Full(3u32), Slot::Full(4u32), Slot::Full(6u32), Slot::Full(2u32)];
    { let a = &mut get_mut<[Slot<u32>], [u32]>(&mut s[1..3]); a[1] = 11; }
    let _p: @(s[1] === Slot::Full(4)) = _;
    12
}
"#;
    w.write("inside.prvb", program);
    success(w.run(&["check", "inside.prvb", "--chapter13"]));
    w.write("inside.prvb", program.replace("Full(4)", "Full(11)"));
    let out = w.run(&["check", "inside.prvb", "--chapter13"]);
    assert!(
        !out.status.success() && text(&out).contains("P0312"),
        "{}",
        text(&out)
    );
}

#[test]
fn partial_values_full_views_preserve_both_sides_of_a_mutable_range() {
    let w = Workspace::new();
    let program = r#"use std::partial::{Slot, get_mut};
fn main() -> u32 {
    let mut s = [Slot::Full(3u32), Slot::Full(4u32), Slot::Full(6u32), Slot::Full(2u32)];
    { let a = &mut get_mut<[Slot<u32>], [u32]>(&mut s[1..3]); a[0] = 7; }
    let _p0: @(s[0] === Slot::Full(3)) = _;
    let _p1: @(s[1] === Slot::Full(7)) = _;
    let _p3: @(s[3] === Slot::Full(2)) = _;
    s[0].get().wrapping_add(s[1].get()).wrapping_add(s[3].get())
}
"#;
    w.write("splice.prvb", program);
    for backend in ["llvm", "cranelift", "c"] {
        success(w.run(&[
            "build",
            "splice.prvb",
            "--chapter13",
            "--profile",
            "release",
            "--backend",
            backend,
            "-o",
            "splice",
        ]));
        assert_eq!(
            Command::new(w.0.join("splice")).status().unwrap().code(),
            Some(12),
            "{backend}"
        );
    }
    for (old, wrong) in [
        ("s[1] === Slot::Full(7)", "s[1] === Slot::Full(4)"),
        ("s[0] === Slot::Full(3)", "s[0] === Slot::Full(7)"),
        ("s[3] === Slot::Full(2)", "s[3] === Slot::Full(7)"),
    ] {
        assert!(program.contains(old));
        w.write("splice.prvb", program.replace(old, wrong));
        let out = w.run(&["check", "splice.prvb", "--chapter13"]);
        assert!(
            !out.status.success() && text(&out).contains("P0312"),
            "{}",
            text(&out)
        );
    }
}

#[test]
fn partial_values_full_views_require_the_right_pair_mode_and_snapshot() {
    let w = Workspace::new();
    for (program, code, detail) in [
        (
            r#"
use std::partial::{Partible, Partial, get};
pub fn unknown<T: Partible>(s: &Partial<T>) {
    let _b = &get<Partial<T>, T>(&s);
}
fn main() -> u32 { 12 }
"#,
            "P0312",
            "no fact",
        ),
        (
            r#"
use std::partial::{Partible, Partial, get_mut, open, finish};
#[derive(Partible)]
pub struct Pair {pub x: u32, pub y: u32}
fn change<T: Partible>(x: T, y: T) -> (z: T)
    gives(@(z === x))
{
    let mut s = open<Partial<T>, T>(x);
    get_mut<Partial<T>, T>(&mut s) = y;
    finish<Partial<T>, T>(s)
}
fn main() -> u32 {
    let p = change(Pair { x: 2, y: 4 }, Pair { x: 7, y: 5 });
    change(1u32, p.x).wrapping_add(p.y)
}
"#,
            "P0312",
            "no fact",
        ),
        (
            r#"
use std::partial::{Slot, get_mut};
fn change(s: &mut [Slot<u32>], i: usize) -> u32
    needs(@(i < s.len()), @(forall |k: Nat| k < s.len() ==> matches!(s[k], Slot::Full(_))))
    gives(@(final!(s).len() === s.len()),
          @(forall |k: Nat| k < final!(s).len() ==> matches!(final!(s)[k], Slot::Full(_))),
          @(final!(s)[i] === Slot::Full(11)))
{
    { let a = &mut get_mut<[Slot<u32>], [u32]>(&mut s); a[i] = 12; }
    s[i].get()
}
fn main() -> u32 {
    let mut s = [Slot::Full(4u32), Slot::Full(7u32), Slot::Full(9u32)];
    change(&mut s[1..3], 1)
}
"#,
            "P0312",
            "no fact",
        ),
        (
            r#"
use std::partial::{Slot, get};
pub fn read(s: &[Slot<u32>], i: usize) -> u32
    needs(@(forall |k: Nat| k < s.len() ==> matches!(s[k], Slot::Full(_))))
{ get<[Slot<u32>], [u32]>(&s)[i] }
fn main() -> u32 { 12 }
"#,
            "P0312",
            "no fact",
        ),
        (
            r#"
use std::partial::{Slot, get, get_mut};
pub fn touch(s: &mut [Slot<u32>])
{
    { let _p = &get<[Slot<u32>], [u32]>(&s); }
    { let _p = &mut get_mut<[Slot<u32>], [u32]>(&mut s); }
}
fn main() -> u32 { 12 }
"#,
            "P0312",
            "no fact",
        ),
        (
            r#"
use std::partial::{Slot, get};
fn main() -> u32 {
    let s = [Slot::Full(7u32), Slot::Empty, Slot::Full(1u32)];
    get<[Slot<u32>], [u32]>(&s[1..3])[0]
}
"#,
            "P0312",
            "no fact",
        ),
        (
            r#"
use std::partial::{Slot,get_mut};
pub fn read(s: &mut [Slot<u32>]) -> u32
    needs(@(s.len() > 0), @(forall |i: Nat| i < s.len() ==> matches!(s[i], Slot::Full(_))))
{
    let _a = &mut get_mut<[Slot<u32>], [u32]>(&mut s);
    s[0].get()
}
fn main() -> u32 { 12 }
"#,
            "P0307",
            "held by &mut",
        ),
        (
            r#"
use std::partial::{Slot, get};
fn main() -> u32 {
    let s = [Slot::Full(7u32),Slot::Full(12u32),Slot::Full(1u32)];
    get<[Slot<u32>], [u64]>(&s[1..3])[0]
}
"#,
            "P0225",
            "these types do not form a checked view",
        ),
        (
            r#"
use std::partial::{Partible, Partial, get_mut};
#[derive(Partible)]
pub struct Packet { pub data: [u32; 2] }
fn main() -> u32 {
    let mut s = Packet::uninit();
    s.data[0].write(3);
    get_mut<Partial<Packet>, Packet>(&mut s).data[1] = 12;
    3
}
"#,
            "P0312",
            "no fact",
        ),
        (
            r#"
use std::partial::{Slot, get, get_mut, open, finish};
fn change(s: &mut [Slot<u32>; 2])
    needs(@(forall |j: Nat| j < 2 ==> matches!(s[j], Slot::Full(_))))
    gives(@(forall |j: Nat| j < 2 ==> matches!(final!(s)[j], Slot::Full(_))),
          @(final!(s)[1] === Slot::Full(11)))
{
    let x = get<[Slot<u32>; 2], [u32; 2]>(&s)[0];
    get_mut<[Slot<u32>; 2], [u32; 2]>(&mut s) = [x,12];
}
fn main() -> u32 {
    let mut s = open<[Slot<u32>; 2], [u32; 2]>([7,8]);
    change(&mut s);
    let a = finish<[Slot<u32>; 2], [u32; 2]>(s);
    a[1]
}
"#,
            "P0312",
            "no fact",
        ),
        (
            r#"
use std::partial::{Slot, Partible, Partial, get, get_mut};
#[derive(Partible)]
pub struct Pair { pub x: u32, pub y: u32 }

fn change(s: &mut Partial<Pair>)
    needs(@(matches!(s.x, Slot::Full(_))), @(matches!(s.y, Slot::Full(_))))
    gives(@(matches!(final!(s).x, Slot::Full(_))), @(matches!(final!(s).y, Slot::Full(_))),
          @(final!(s).y === Slot::Full(11)))
{
    { let b = &mut get_mut<Partial<Pair>, Pair>(&mut s); b.y = 12; }
}
fn main() -> u32 {
    let mut s = Pair { x: 7, y: 1 }.open();
    change(&mut s);
    get<Partial<Pair>, Pair>(&s).y
}
"#,
            "P0312",
            "no fact",
        ),
        (
            r#"
use std::partial::{Slot, get};
fn main() -> u32 {
    let s: [Slot<u32>; 2] = [Slot::Empty; 2];
    get<[Slot<u32>; 2], [u32; 2]>(&s)[0]
}
"#,
            "P0312",
            "no fact",
        ),
        (
            r#"
use std::partial::{Partible, Partial, get};
#[derive(Partible)]
pub struct Entry { pub x: u32, pub y: u32 }
fn main() -> u32 {
    let mut p = Entry::uninit();
    p.x.write(3);
    get<Partial<Entry>, Entry>(&p).x
}
"#,
            "P0312",
            "no fact",
        ),
        (
            r#"
use std::partial::{Slot, get_mut};
fn main() -> u32 {
    let mut s = [Slot::Full(1u32); 2];
    let b = &mut get_mut<[Slot<u32>; 2], [u32; 2]>(&mut s);
    s[0].take();
    b[0]
}
"#,
            "P0307",
            "held",
        ),
        (
            r#"
use std::partial::{Partible, Partial, get};
#[derive(Partible)]
pub struct Entry { pub x: u32, pub y: u32 }
fn main() -> u32 {
    let mut p = Entry {x: 4, y: 5}.open();
    let alias = &get<Partial<Entry>, Entry>(&p);
    let _x = p.x.take();
    alias.x
}
"#,
            "P0307",
            "held",
        ),
        (
            r#"
use std::partial::{Slot, get_mut};
fn main() -> u32 {
    let mut s = [3u32; 2];
    get_mut<[u32; 2], [Slot<u32>; 2]>(&mut s)
    [1].get()
}
"#,
            "P0225",
            "these types do not form a checked view",
        ),
    ] {
        w.write("invalid.prvb", program);
        let out = w.run(&["check", "invalid.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success()
                && why.contains(code)
                && why.contains(detail)
                && !why.contains("P0900"),
            "{why}\n{program}"
        );
    }
}

#[test]
fn partial_values_full_views_preserve_the_defining_scope() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"sealed\"\n");
    w.write(
        "src/owner.prvb",
        r#"
use std::partial::Partible;
#[derive(Partible)]
pub struct Seal { key: u32 }
"#,
    );
    w.write(
        "src/main.prvb",
        r#"
mod owner;
use std::partial::{Partial, get_mut};
fn forge(x: &mut Partial<owner::Seal>, s: owner::Seal) {
    get_mut<Partial<owner::Seal>, owner::Seal>(&mut x) = s;
}
"#,
    );
    let out = w.run(&["check", "--chapter13"]);
    let why = text(&out);
    assert!(
        !out.status.success()
            && why.contains("P0225")
            && why.contains("visible here")
            && !why.contains("P0900"),
        "{why}"
    );
}

#[test]
fn partial_values_abstract_partible_converts_without_an_associated_equality() {
    let w = Workspace::new();
    let nested = r#"use std::partial::{Partible,Partial,Slot,open,finish};

#[derive(Partible)]
pub struct Pair<T> { pub x: T, pub y: u32 }
#[derive(Partible)]
pub struct Packet { pub data: [Pair<u32>; 2], pub count: (u32,u32) }
pub struct Opaque { pub x: u32 }
impl Partible for Opaque { type Partial = Slot<Opaque>; }

pub fn round<T: ?Discard + Partible>(x: T) -> (v: T)
    gives(@(v === x))
{
    let p: Partial<T> = open<Partial<T>, T>(x);
    finish<Partial<T>, T>(p)
}
pub fn via<T: ?Discard + Partible>(x: T) -> (v: T)
    gives(@(v === x))
{ round<T>(x) }

fn main() -> u32 {
    let c = via(Packet {
        data: [Pair { x: 3, y: 0 }, Pair { x: 1, y: 2 }],
        count: (3, 5),
    });
    let a = round(Opaque { x: 4 });
    c.data[0].x.wrapping_add(a.x).wrapping_add(via(5u32))
}
"#;
    let linear = r#"use std::partial::{Partible, Partial, Slot, open, finish};
#[derive(!Discard)]
pub struct Ticket { pub x: u32 }
impl Partible for Ticket { type Partial = Slot<Ticket>; }
pub fn round<T: ?Discard + Partible>(x: T) -> (v: T)
    gives(@(v === x))
{
    let p = open<Partial<T>, T>(x);
    finish<Partial<T>, T>(p)
}
fn main() -> u32 {
    let a = round(Ticket { x: 12 });
    let value = a.x;
    let Ticket {x: _} = a;
    value
}
"#;
    // Even a shared body needs the slot layout when its payload has a
    // destructor. There is no runtime tag on which to dispatch a drop.
    let destructor = r#"use std::partial::{Partible, Partial, Slot, open, finish};

#[derive(!Discard)]
pub struct Ticket { pub n: u32 }
pub struct Holder { pub t: Ticket }
impl Drop for Holder {
    fn drop(&mut self) { let Ticket { n: _n } = self.t; }
}
impl Partible for Holder { type Partial = Slot<Holder>; }

pub fn round<T: ?Discard + Partible>(v: T) -> (w: T)
    gives(@(v === w))
{
    let s = open<Partial<T>, T>(v);
    finish<Partial<T>, T>(s)
}

fn main() -> u32 {
    let h = round(Holder { t: Ticket { n: 12 } });
    h.t.n
}
"#;
    for program in [nested, linear, destructor] {
        w.write("abstract.prvb", program);
        for mode in ["dev", "release"] {
            for backend in ["llvm", "cranelift", "c"] {
                success(w.run(&[
                    "build",
                    "abstract.prvb",
                    "--chapter13",
                    "--profile",
                    mode,
                    "--backend",
                    backend,
                    "-o",
                    "program",
                ]));
                assert_eq!(
                    Command::new(w.0.join("program")).status().unwrap().code(),
                    Some(12),
                    "{backend} {mode}"
                );
            }
        }
    }
}

#[test]
fn partial_values_full_contract_requires_the_final_snapshot() {
    let w = Workspace::new();
    let source = r#"use std::partial::{Partible, Partial, Slot, open, finish};
pub fn replace<T: ?Discard + Partible>(p: &mut Partial<T>, y: T) -> T
    needs(@(T::full(p)))
    gives(@(T::full(final!(p))))
{
    let old = finish<Partial<T>, T>(p);
    p = open<Partial<T>, T>(y);
    old
}
fn main() -> u32 {
    let mut p = Slot::Full(8);
    let _old = replace<u32>(&mut p, 12);
    p.finish()
}
"#;
    for case in [
        source.to_string(),
        source.replace("+ Partible>", "+ Partible<Partial = Slot<T>>>"),
    ] {
        w.write("mutable.prvb", case);
        success(w.run(&["check", "mutable.prvb", "--chapter13"]));
    }
    for case in [
        source.replace("gives(@(T::full(final!(p))))", ""),
        source
            .replace("?Discard + Partible", "Partible")
            .replace("p = open<Partial<T>, T>(y);", "p = T::uninit();"),
    ] {
        w.write("mutable.prvb", case);
        let out = w.run(&["check", "mutable.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success() && why.contains("P0312") && !why.contains("P0900"),
            "{why}"
        );
    }
}

#[test]
fn partial_values_full_contract_tracks_the_supplied_companion() {
    let w = Workspace::new();
    let linear = r#"use std::partial::{Partible, Partial, Slot, open, finish};
#[derive(!Discard)]
pub struct Ticket { pub x: u32 }
impl Partible for Ticket { type Partial = Slot<Ticket>; }
pub fn close<T: ?Discard + Partible>(p: Partial<T>) -> T
    needs(@(T::full(p)))
{ finish<Partial<T>, T>(p) }
pub fn start<U: ?Discard + Partible>(x: U) -> (p: Partial<U>)
    gives(@(U::full(p)))
{ open<Partial<U>, U>(x) }
fn main() -> u32 {
    let p = start<Ticket>(Ticket { x: 12 });
    let Ticket { x } = close<Ticket>(p);
    x
}
"#;
    let record = r#"use std::partial::{Partible, Partial, finish};

pub fn close<T: ?Discard + Partible>(p: Partial<T>) -> T
    needs(@(T::full(p)))
{ finish<Partial<T>, T>(p) }

pub fn relay<U: ?Discard + Partible>(p: Partial<U>) -> U
    needs(@(U::full(p)))
{ close<U>(p) }
#[derive(Partible)]
pub struct Packet { pub left: u32, pub right: [u32; 2] }
fn main() -> u32 {
    let mut p = Packet::uninit();
    p.left.write(12);
    p.right[0].write(4);
    p.right[1].write(5);
    let value = relay<Packet>(p);
    value.left
}
"#;
    for source in [linear, record] {
        w.write("contract.prvb", source);
        for profile in ["release", "dev"] {
            for backend in ["llvm", "cranelift", "c"] {
                success(w.run(&[
                    "build",
                    "contract.prvb",
                    "--chapter13",
                    "--profile",
                    profile,
                    "--backend",
                    backend,
                    "-o",
                    "contract",
                ]));
                assert_eq!(
                    Command::new(w.0.join("contract")).status().unwrap().code(),
                    Some(12),
                    "{backend} {profile}"
                );
            }
        }
    }
    for (bad, code) in [
        (record.replace("p.right[1].write(5);", ""), "P0312"),
        (record.replace("needs(@(U::full(p)))", ""), "P0312"),
        (linear.replace("gives(@(U::full(p)))", ""), "P0312"),
        (
            linear.replace(
                "let p = start<Ticket>(Ticket { x: 12 });",
                "let p = Ticket::uninit();",
            ),
            "P0312",
        ),
        (
            linear.replace(
                "let p = start<Ticket>(Ticket { x: 12 });",
                "let mut p = start<Ticket>(Ticket { x: 12 }); let Ticket { x: _old } = p.take();",
            ),
            "P0312",
        ),
        (linear.replace("T::full(p)", "T::full(p, p)"), "P0203"),
        (linear.replace("T::full(p)", "T::full<u32>(p)"), "P0203"),
        (
            linear.replace("{ finish<", "{ let _test = T::full(p); finish<"),
            "P0203",
        ),
        (
            r#"use std::partial::{Partible, Partial, finish, Slot};

pub fn close<T: ?Discard + Partible, U: ?Discard + Partible>(p: Partial<T>) -> T
    needs(@(U::full(p)))
{ finish<Partial<T>, T>(p) }

fn main() -> u32 { close<u32,u32>(Slot::Full(12)) }
"#
            .to_string(),
            "P0200",
        ),
    ] {
        w.write("contract.prvb", bad);
        let out = w.run(&["check", "contract.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success() && why.contains(code) && !why.contains("P0900"),
            "{why}"
        );
    }
}

#[test]
fn partial_values_concrete_uninit_preserves_method_selection() {
    let w = Workspace::new();
    let source = r#"use std::partial::{Partial, Slot};
#[derive(!Discard)]
pub struct Ticket<T> { pub x: T }
pub struct Custom { pub x: u32 }
impl Custom { pub fn uninit() -> u32 { 12 } }
fn main() -> u32 {
    let mut a: Partial<u32> = u32::uninit();
    let mut b = bool::uninit();
    let mut p: Slot<Ticket<u32>> = Ticket<u32>::uninit();
    a.write(Custom::uninit());
    b.write(true);
    p.write(Ticket { x: a.take() });
    let Ticket { x } = p.take();
    if b.take() { x } else { 0 }
}
"#;
    w.write("leaf.prvb", source);
    for backend in ["llvm", "cranelift", "c"] {
        success(w.run(&[
            "build",
            "leaf.prvb",
            "--chapter13",
            "--profile",
            "release",
            "--backend",
            backend,
            "-o",
            "leaf",
        ]));
        assert_eq!(
            Command::new(w.0.join("leaf")).status().unwrap().code(),
            Some(12),
            "{backend}"
        );
    }
    w.write(
        "leaf.prvb",
        source.replace("Ticket<u32>::uninit()", "Ticket::uninit()"),
    );
    success(w.run(&["check", "leaf.prvb", "--chapter13"]));
    for (bad, code) in [
        (
            source.replace("Slot<Ticket<u32>>", "Slot<Ticket<u8>>"),
            "P0200",
        ),
        (source.replace("u32::uninit()", "u32::uninit(1)"), "P0203"),
        (
            source.replace("u32::uninit()", "u32::uninit<u32>()"),
            "P0203",
        ),
        (source.replace("a.write(Custom::uninit());", ""), "P0312"),
        (
            r#"use std::partial::Partial;
mod owner {
    pub struct Wrapped { x: u32 }
    impl Wrapped { fn uninit() -> u32 { 1 } }
}
fn main() -> u32 {
    let _x: Partial<owner::Wrapped> = owner::Wrapped::uninit();
    12
}
"#
            .to_string(),
            "P0204",
        ),
    ] {
        w.write("leaf.prvb", bad);
        let out = w.run(&["check", "leaf.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success() && why.contains(code) && !why.contains("P0900"),
            "{why}"
        );
    }
}

#[test]
fn partial_values_empty_companions_under_a_bound() {
    let w = Workspace::new();
    let source = r#"use std::partial::{Partible, Partial, Slot, open, finish};

#[derive(!Discard)]
pub struct Ticket { pub x: u32 }
impl Partible for Ticket { type Partial = Slot<Ticket>; }

#[derive(Partible)]
pub struct Packet { pub left: u32, pub right: [u32; 2] }

pub fn via<T: ?Discard + Partible>(x: T) -> (out: T)
    gives(@(out === x))
{
    let mut p: Partial<T> = T::uninit();
    let _other = T::uninit();
    p = open<Partial<T>, T>(x);
    finish<Partial<T>, T>(p)
}

pub fn vacant<T: ?Discard + Partible<Partial = Slot<T>>>() -> (p: Partial<T>)
    gives(@(matches!(p, Slot::Empty)))
{ T::uninit() }

fn main() -> u32 {
    let mut a = vacant<Ticket>();
    let packet = via(Packet { left: 12, right: [3, 4] });
    a.write(Ticket { x: packet.left });
    let Ticket { x } = via(a.take());
    x
}
"#;
    w.write("empty.prvb", source);
    for mode in ["dev", "release"] {
        for backend in ["llvm", "cranelift", "c"] {
            success(w.run(&[
                "build",
                "empty.prvb",
                "--chapter13",
                "--profile",
                mode,
                "--backend",
                backend,
                "-o",
                "program",
            ]));
            assert_eq!(
                Command::new(w.0.join("program")).status().unwrap().code(),
                Some(12),
                "{backend} {mode}"
            );
        }
    }
    for (bad, code) in [
        (
            source.replace("let _other = T::uninit();", "let _other = T::uninit(x);"),
            "P0203",
        ),
        (
            source.replace(
                "let _other = T::uninit();",
                "let _other = T::uninit<u32>();",
            ),
            "P0203",
        ),
        (
            source.replace("gives(@(matches!(p, Slot::Empty)))", ""),
            "P0312",
        ),
        (
            r#"use std::partial::{Partible, Partial, finish};
pub fn bad<T: ?Discard + Partible>() -> T {
    let p: Partial<T> = T::uninit();
    finish<Partial<T>, T>(p)
}
fn main() -> u32 { bad<u32>() }
"#
            .to_string(),
            "P0312",
        ),
        (
            r#"use std::partial::{Partible, Partial, open};
pub fn bad<T: ?Discard + Partible>(x: T) {
    let _a: Partial<T> = T::uninit();
    let _b = open<Partial<T>, T>(x);
}
fn main() -> u32 { bad<u32>(10); 12 }
"#
            .to_string(),
            "P0311",
        ),
    ] {
        w.write("empty.prvb", bad);
        let out = w.run(&["check", "empty.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success() && why.contains(code) && !why.contains("P0900"),
            "{why}"
        );
    }
}

#[test]
fn partial_values_abstract_partible_needs_the_exact_snapshot() {
    let w = Workspace::new();
    let bad = [
        (
            r#"use std::partial::{Partible, Partial, Slot, open};
#[derive(!Discard)]
pub struct Ticket { pub n: u32 }
pub struct Holder { pub t: Ticket }
impl Drop for Holder {
    fn drop(&mut self) { let Ticket { n: _n } = self.t; }
}
impl Partible for Holder { type Partial = Slot<Holder>; }
pub fn leak(x: Holder) { let _p = open<Partial<Holder>, Holder>(x); }
"#,
            "P0311",
        ),
        (
            r#"use std::partial::{Partible, Partial, open, finish};
pub fn wrong<T: Partible, U: Partible>(x: T) -> Partial<U> {
    open<Partial<U>, T>(x)
}
"#,
            "P0225",
        ),
        (
            r#"use std::partial::{Partible, Partial, open, finish};
pub fn wrong<T: Partible>(x: T, p: Partial<T>) -> (T, Partial<T>) {
    let b = open<Partial<T>, T>(x);
    let a = finish<Partial<T>, T>(p);
    (a,b)
}
"#,
            "P0312",
        ),
        (
            r#"use std::partial::{Partible, Partial, open, finish};
pub fn wrong<T: Partible>(x: T, p: Partial<T>) -> (T, Partial<T>) {
    let mut q = open<Partial<T>, T>(x);
    let b = q;
    q = p;
    let a = finish<Partial<T>, T>(q);
    (a,b)
}
"#,
            "P0312",
        ),
        (
            r#"use std::partial::{Partible, Partial, Slot, open, finish};
#[derive(!Discard)]
pub struct Ticket { pub x: u32 }
impl Partible for Ticket { type Partial = Slot<Ticket>; }
pub fn round<T: ?Discard + Partible>(x: T, y: &T) -> (v: T)
    gives(@(v === y))
{
    let p = open<Partial<T>, T>(x);
    finish<Partial<T>, T>(p)
}
"#,
            "P0312",
        ),
    ];
    for (program, code) in bad {
        w.write("bad.prvb", program);
        let out = w.run(&["check", "bad.prvb", "--chapter13"]);
        assert!(
            !out.status.success() && text(&out).contains(code),
            "{}",
            text(&out)
        );
    }
}

#[test]
fn partial_values_floating_point_evidence_uses_opaque_snapshots() {
    let w = Workspace::new();
    let program = r#"use std::partial::{Partible, Partial, Slot, open, finish};
pub fn round<T: Partible>(x: T) -> (out: T)
    gives(@(out === x))
{
    let s = open<Partial<T>, T>(x);
    finish<Partial<T>, T>(s)
}
pub fn small(x: f32) -> (y: f32) gives(@(y === x)) { round(x) }
pub fn large(x: f64) -> (y: f64) gives(@(y === x)) { round(x) }
fn main() -> u32 {
    let _left: Partial<f32> = Slot::Empty;
    let _right: Partial<f64> = Slot::Empty;
    12
}
"#;
    w.write("float.prvb", program);
    success(w.run(&["check", "float.prvb", "--chapter13"]));
    let product = r#"use std::partial::{Partible, Partial};
#[derive(Partible)]
pub struct Coordinates { pub x: f32, pub y: f64 }
pub fn restore(x: f32, y: f64) -> Coordinates {
    let mut p: Partial<Coordinates> = Coordinates::uninit();
    p.x.write(x);
    p.y.write(y);
    p.finish()
}
fn main() -> u32 { let _p = Coordinates::uninit(); 12 }
"#;
    w.write("float.prvb", product);
    success(w.run(&["check", "float.prvb", "--chapter13"]));
    for (bad, code) in [
        (
            program
                .replace("small(x: f32)", "small(other: f32, x: f32)")
                .replacen("{ round(x) }", "{ round(other) }", 1),
            "P0312",
        ),
        (product.replace("p.y.write(y);", ""), "P0312"),
        (
            r#"use std::partial::{Partible, Slot};
fn only<T: Partible<Partial = Slot<f32>>>(x: T) -> T { x }
pub fn wrong(x: f64) -> f64 { only(x) }
"#
            .to_string(),
            "P0225",
        ),
    ] {
        w.write("float.prvb", bad);
        let out = w.run(&["check", "float.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success() && why.contains(code) && !why.contains("P0900"),
            "{why}"
        );
    }
}

#[test]
fn partial_values_primitive_evidence_for_generic_calls() {
    let w = Workspace::new();
    let program = r#"use std::partial::{Slot, Partial, Partible, open, finish};
pub fn round<T: Partible<Partial = Slot<T>>>(v: T) -> T {
    let p: Partial<T> = open<Partial<T>, T>(v);
    finish<Partial<T>, T>(p)
}
pub fn pass<T: Partible>(v: Partial<T>) -> Partial<T> { v }
fn main() -> u32 {
    let _x = pass<u32>(Slot::Full(92u32));
    let _b = round(true);
    let _c = round('a');
    let _n = round(10usize);
    let _i8 = round(1i8);
    let _i16 = round(1i16);
    let _i32 = round(1i32);
    let _i64 = round(1i64);
    let _i128 = round(1i128);
    let _isize = round(1isize);
    let _u8 = round(1u8);
    let _u16 = round(1u16);
    let _u64 = round(1u64);
    let _u128 = round(1u128);
    round(12u32)
}
"#;
    w.write("primitive.prvb", program);
    for backend in ["llvm", "cranelift", "c"] {
        success(w.run(&[
            "build",
            "primitive.prvb",
            "--chapter13",
            "--profile",
            "release",
            "--backend",
            backend,
            "-o",
            "primitive",
        ]));
        assert_eq!(
            Command::new(w.0.join("primitive")).status().unwrap().code(),
            Some(12),
            "{backend}"
        );
    }
    w.write(
        "primitive.prvb",
        program.replace("Partial = Slot<T>", "Partial = Slot<bool>"),
    );
    let out = w.run(&["check", "primitive.prvb", "--chapter13"]);
    assert!(
        !out.status.success() && text(&out).contains("P0225"),
        "{}",
        text(&out)
    );
}

#[test]
fn partial_values_resolve_associated_equalities_after_call_substitution() {
    let w = Workspace::new();
    let leaf = r#"use std::partial::{Partible, Partial, Slot, open, finish};

pub struct Duo<T: Copy> { pub a: T, pub b: T }
impl<T: Copy> Partible for Duo<T> { type Partial = Slot<Duo<T>>; }
fn through<T: Partible<Partial = Slot<T>>>(a: T) -> T {
    let p: Partial<T> = open<Partial<T>, T>(a);
    finish<Partial<T>, T>(p)
}
fn main() -> u32 { let answer = through(Duo { a: 27u32, b: 4u32 }); answer.a }
"#;
    let product = r#"use std::partial::Partible;
#[derive(Partible)]
pub struct Duo<T: Copy> { pub a: T, pub b: T }
fn pass<T: Partible<Partial = PartialDuo<u32>>>(a: T) -> T { a }
fn main() -> u32 { let answer = pass(Duo { a: 27u32, b: 4u32 }); answer.a }
"#;
    for good in [leaf, product] {
        w.write("equal.prvb", good);
        success(w.run(&["check", "equal.prvb", "--chapter13"]));
    }
    // The generic product has exactly one representation. An equality
    // written by a caller cannot replace it or change its argument.
    for bad in [
        leaf.replace(
            "impl<T: Copy> Partible for Duo<T> { type Partial = Slot<Duo<T>>; }",
            "",
        )
        .replace("pub struct Duo", "#[derive(Partible)]\npub struct Duo"),
        product.replace("PartialDuo<u32>", "PartialDuo<u8>"),
    ] {
        w.write("equal.prvb", bad);
        let out = w.run(&["check", "equal.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success() && why.contains("P0225") && why.contains("PartialDuo"),
            "{why}"
        );
    }
}

#[test]
fn partial_values_require_the_actual_implementation_bounds() {
    let w = Workspace::new();
    w.write("bound.prvb", r#"use std::partial::{Partible, Slot};
pub struct Item { pub n: u32 }
pub struct Duo<T> { pub a: T, pub b: T }
impl<T: Copy> Partible for Duo<T> { type Partial = Slot<Duo<T>>; }
fn pass<T: Partible<Partial = Slot<T>>>(a: T) -> T { a }
fn main() -> u32 { let answer = pass(Duo { a: Item { n: 27u32 }, b: Item { n: 4u32 } }); answer.a.n }
"#);
    let out = w.run(&["check", "bound.prvb", "--chapter13"]);
    let why = text(&out);
    assert!(
        !out.status.success() && why.contains("P0225") && why.contains("Duo<Item>"),
        "{why}"
    );
}

#[test]
fn partial_values_cannot_supply_discard_through_an_unknown_union_tag() {
    let w = Workspace::new();
    let declarations = r#"use std::partial::Slot;
pub struct Auto {}
impl Drop for Auto { fn drop(&mut self) {} }
#[derive(!Discard)]
pub struct Linear {}
fn discard<T>(_x: T) {}
"#;
    for good in [
        "pub fn ok(x: Slot<u32>) { discard(x); }",
        "pub fn ok<T: Copy>(x: Slot<T>) { discard(x); }",
        "pub fn ok(x: Auto) { discard(x); }",
    ] {
        w.write("class.prvb", format!("{declarations}{good}"));
        success(w.run(&["check", "class.prvb", "--chapter13"]));
    }
    for bad in [
        "pub fn bad<T>(x: Slot<T>) { discard(x); }",
        "pub fn bad(x: Slot<Linear>) { discard(x); }",
        "pub fn bad(x: Slot<Auto>) { discard(x); }",
        "pub fn bad(x: (u32, Slot<Auto>)) { discard(x); }",
        "pub fn bad(x: [Slot<Auto>; 2]) { discard(x); }",
    ] {
        w.write("class.prvb", format!("{declarations}{bad}"));
        let out = w.run(&["check", "class.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success() && why.contains("P0225") && why.contains("Discard"),
            "{bad}: {why}"
        );
    }
}

#[test]
fn partial_values_require_every_linear_element_to_be_consumed() {
    let w = Workspace::new();
    let src = r#"
use std::partial::Slot;
#[derive(!Discard)]
pub struct Ticket { pub x: u32 }
pub fn f(t: Ticket) -> Ticket {
    let mut a: [Slot<Ticket>; 2] = [Slot::Empty; 2];
    a[0].write(t);
    a[0].take()
}
"#;
    w.write("exchange.prvb", src);
    success(w.run(&["check", "exchange.prvb", "--chapter13"]));
    for mutation in [
        src.replace("a[0].take()", "Ticket { x: 0 }"),
        src.replace("a[0].take()", "a[1].take()"),
        src.replace("a[0].take()", "let x = a[0].take(); a[0].take()"),
        src.replace("a[0].take()", "a[0].write(Ticket { x: 0 }); a[0].take()"),
    ] {
        w.write("exchange.prvb", mutation);
        let out = w.run(&["check", "exchange.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success() && (why.contains("P0311") || why.contains("P0312")),
            "{why}"
        );
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn partial_values_linear_array_round_trip() {
    let w = Workspace::new();
    let src = r#"
use std::partial::{Slot, open, finish};
#[derive(!Discard)]
struct Ticket { pub x: u32 }
fn main() -> u32 {
    let a = [Ticket { x: 5 }, Ticket { x: 9 }];
    let mut s = open<[Slot<Ticket>; 2], [Ticket; 2]>(a);
    let x = s[1].take();
    let y = s[0].take();
    s[1].write(y);
    s[0].write(x);
    let t = finish<[Slot<Ticket>; 2], [Ticket; 2]>(s);
    let mut q = open<[Slot<Ticket>; 2], [Ticket; 2]>(t);
    let Ticket { x: first } = q[0].take();
    let Ticket { x: second } = q[1].take();
    first.wrapping_mul(10).wrapping_add(second)
}
"#;
    w.write("tokens.prvb", src);
    for backend in ["c", "cranelift", "llvm"] {
        for profile in ["dev", "release"] {
            success(w.run(&[
                "build",
                "tokens.prvb",
                "--chapter13",
                "--backend",
                backend,
                "--profile",
                profile,
                "-o",
                "tokens",
            ]));
            let status = Command::new(w.0.join("tokens")).status().unwrap();
            assert_eq!(status.code(), Some(95), "{backend} {profile}");
        }
    }
    // Consume x separately so the missing write is caught by finish.
    w.write(
        "tokens.prvb",
        src.replace("s[0].write(x);", "let Ticket { x: _spent } = x;"),
    );
    let out = w.run(&["check", "tokens.prvb", "--chapter13"]);
    let why = text(&out);
    assert!(!out.status.success() && why.contains("P0312"), "{why}");
}

#[test]
fn partial_values_recursive_empty_cleanup_preserves_linear_obligations() {
    let w = Workspace::new();
    let nested = r#"use std::partial::Slot;
#[derive(!Discard)]
pub struct Ticket { pub n: u32 }
pub fn exchange(t: Ticket) -> Ticket {
    let mut a: [[Slot<Ticket>; 2]; 2] = [[Slot::Empty; 2], [Slot::Empty; 2]];
    a[0][1].write(t);
    a[0][1].take()
}
"#;
    let zst = r#"use std::partial::Slot;
#[derive(!Discard)]
pub struct Z { }
pub fn exchange(t: Z) -> Z {
    let mut a: [Slot<Z>; 2] = [Slot::Empty; 2];
    a[1].write(t);
    a[1].take()
}
"#;
    for program in [nested, zst] {
        w.write("linear.prvb", program);
        success(w.run(&["check", "linear.prvb", "--chapter13"]));
    }
    for (program, error) in [
        (
            nested.replace("a[0][1].take()", "Ticket { n: 42 }"),
            "P0311",
        ),
        (zst.replace("a[1].take()", "a[0].take()"), "P0312"),
    ] {
        w.write("linear.prvb", program);
        let out = w.run(&["check", "linear.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(!out.status.success() && why.contains(error), "{why}");
    }
}

#[test]
fn partial_values_large_empty_disposal_checks_the_exact_snapshot() {
    let w = Workspace::new();
    let all = r#"use std::partial::Slot;
pub fn consume<T: ?Discard>(a: [Slot<T>; 2048], b: &[Slot<T>; 2048])
    needs(@(forall |j: Nat| j < 2048 ==> matches!(a[j], Slot::Empty)))
{}
"#;
    w.write("end.prvb", all);
    success(w.run(&["check", "end.prvb", "--chapter13"]));
    for bad in [
        all.replace("a[j]", "b[j]"),
        all.replace("j < 2048", "j < 2047"),
        all.replace("Slot::Empty", "Slot::Full(_)"),
        all.replace("b: &", "x: T, b: &")
            .replace("{}", "{ let mut data = a; data[0].write(x); }"),
    ] {
        w.write("end.prvb", bad);
        let out = w.run(&["check", "end.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success()
                && why.contains("P0311")
                && why.contains("still needs to be consumed"),
            "{why}"
        );
    }
}

#[test]
fn partial_values_large_repeated_empty_slots_are_checked_as_a_whole() {
    let w = Workspace::new();
    let construction = r#"use std::partial::Slot;
#[derive(!Discard)]
pub struct Ticket { pub n: u32 }
pub fn empty<T: ?Discard>() {
    let _xs: [Slot<T>; 1000000] = [Slot::Empty; 1000000];
    let _rows: [[Slot<T>; 2]; 2048] = [[Slot::Empty; 2]; 2048];
}
pub fn test() {
    let mut a: [Slot<Ticket>; 2048] = [Slot::Empty; 2048];
    a = [Slot::Empty; 2048];
}
fn main() -> u32 { test(); 42 }
"#;
    w.write("empty.prvb", construction);
    success(w.run(&["check", "empty.prvb", "--chapter13"]));
    for backend in ["cranelift", "llvm", "c"] {
        success(w.run(&[
            "build",
            "empty.prvb",
            "--chapter13",
            "--backend",
            backend,
            "--profile",
            "release",
            "-o",
            "empty",
        ]));
        assert_eq!(
            Command::new(w.0.join("empty")).status().unwrap().code(),
            Some(42)
        );
    }
    for bad in [
        construction.replace(
            "    a = [Slot::Empty; 2048];",
            "    a = [Slot::Full(Ticket { n: 1 }); 2048];",
        ),
        construction.replace(
            "    a = [Slot::Empty; 2048];",
            "    let x: Slot<Ticket> = Slot::Empty; a = [x; 2048];",
        ),
    ] {
        w.write("empty.prvb", bad);
        let out = w.run(&["check", "empty.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success()
                && why.contains("P0225")
                && why.contains("repeating this value requires Copy"),
            "{why}"
        );
    }
    for bad in [
        construction.replace("    a =", "    a[2].write(Ticket { n: 1 });\n    a ="),
        construction.replace(
            "    a = [Slot::Empty; 2048];",
            "    a[5].write(Ticket { n: 2 });",
        ),
        construction
            .replace("    a = [Slot::Empty; 2048];", "")
            .replace(
                "pub fn test() {",
                "pub fn unknown(a: [Slot<Ticket>; 2048]) {}\npub fn test() {",
            ),
    ] {
        w.write("empty.prvb", bad);
        let out = w.run(&["check", "empty.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(!out.status.success() && why.contains("P0311"), "{why}");
    }
}

#[test]
fn partial_values_array_decomposition_cannot_be_requested_by_name() {
    let w = Workspace::new();
    w.write(
        "forged.prvb",
        r#"use std::partial::Slot;
#[derive(!Discard)]
pub struct Ticket { pub n: u32 }
pub fn __partial_open_a2_s(xs: [Ticket; 2]) -> [Slot<Ticket>; 2] {
    [Slot::Full(xs[0]), Slot::Full(xs[1])]
}
"#,
    );
    let out = w.run(&["check", "forged.prvb", "--chapter13"]);
    let why = text(&out);
    assert!(
        !out.status.success() && why.contains("moving out of this place"),
        "{why}"
    );
}

#[test]
fn partial_values_dependent_snapshots_keep_the_proof_with_the_data() {
    let w = Workspace::new();
    let source = r#"
pub struct Bounded { len: usize, small: @(len <= 4usize), spare: usize }
pub fn new() -> (b: Bounded) gives(@(b.len === 0usize)) {
    Bounded { len: 0, small: _, spare: 0 }
}
pub fn read(b: &Bounded, len: usize) -> (r: usize) gives(@(r <= 4usize)) {
    b.len
}
pub fn set(b: &mut Bounded) { b.spare = 5; }
"#;
    w.write("bounded.prvb", source);
    success(w.run(&["check", "bounded.prvb", "--chapter13"]));
    for bad in [
        source
            .replace("len: 0,", "len: 5,")
            .replace("=== 0usize", "=== 5usize"),
        source.replace("=== 0usize", "=== 1usize"),
        source.replace("    b.len", "    len"),
    ] {
        w.write("bounded.prvb", bad);
        let out = w.run(&["check", "bounded.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(!out.status.success() && why.contains("P0312"), "{why}");
    }
    // No postcondition forces the new value to be used. The write
    // itself has to reject a stale proof, including through a call.
    for bad in [
        source.replace("b.spare = 5", "b.len = 5"),
        source.replace("b.spare = 5", "overwrite(&mut b.len)")
            + "\nfn overwrite(x: &mut usize) { x = 5; }\n",
    ] {
        w.write("bounded.prvb", bad);
        let out = w.run(&["check", "bounded.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success() && why.contains("P0313") && why.contains("stale"),
            "{why}"
        );
    }
}

#[test]
fn partial_values_repaired_field_preserves_final_tag_and_linear_payload() {
    let w = Workspace::new();
    let program = r#"
use std::partial::Slot;
pub struct Boxed<T: ?Discard> { slot: Slot<T>, x: usize, small: @(x <= 4usize) }
pub fn put<T: ?Discard>(b: &mut Boxed<T>, t: T)
    needs(@(matches!(b.slot, Slot::Empty)))
    gives(@(matches!(final!(b).slot, Slot::Full(_))), @(final!(b).slot === Slot::Full(t)))
{
    b.slot.write(t);
    b.x = 1;
    b.small = _;
}
#[derive(!Discard)]
pub struct Ticket { pub n: u32 }
fn main() -> u32 {
    let mut b: Boxed<Ticket> = Boxed { slot: Slot::Empty, x: 0, small: _ };
    put(&mut b, Ticket { n: 12 });
    let Ticket { n: x } = b.slot.take();
    x
}
"#;
    w.write("ticket.prvb", program);
    for backend in ["llvm", "cranelift", "c"] {
        success(w.run(&[
            "build",
            "ticket.prvb",
            "--chapter13",
            "--profile",
            "release",
            "--backend",
            backend,
            "-o",
            "ticket",
        ]));
        assert_eq!(
            Command::new(w.0.join("ticket")).status().unwrap().code(),
            Some(12),
            "{backend}"
        );
    }
    for (bad, code) in [
        (
            program.replace(
                "matches!(final!(b).slot, Slot::Full(_))",
                "matches!(final!(b).slot, Slot::Empty)",
            ),
            "P0312",
        ),
        (program.replace("b.x = 1;", "b.x = 5;"), "P0312"),
        (
            program.replace("    let Ticket { n: x } = b.slot.take();\n    x", "    12"),
            "P0311",
        ),
    ] {
        w.write("ticket.prvb", bad);
        let out = w.run(&["check", "ticket.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(!out.status.success() && why.contains(code), "{why}");
    }
}

#[test]
fn partial_values_repair_preserves_the_enclosing_obligation() {
    let w = Workspace::new();
    let linear = r#"
#[derive(!Discard)]
pub struct Limited { pub n: u32, pub small: @(n <= 4u32) }
pub fn set(b: &mut Limited) {
    b.n = 3;
    b.small = _;
}
fn main() -> u32 {
    let mut b = Limited { n: 1, small: _ };
    set(&mut b);
    let Limited { n: x, .. } = b;
    x
}
"#;
    let destructor = r#"
#[derive(!Discard)]
pub struct Ticket { pub x: u32 }
pub struct Limited { pub t: Ticket, pub n: u32, pub small: @(n <= 4u32) }
impl Drop for Limited {
    fn drop(&mut self) { let Ticket { x: _x } = self.t; }
}
pub fn set(b: &mut Limited) {
    b.n = 3;
    b.small = _;
}
fn main() -> u32 {
    let mut b = Limited { t: Ticket { x: 9 }, n: 1, small: _ };
    set(&mut b);
    b.t.x.wrapping_add(b.n)
}
"#;
    for (program, expected) in [(linear, 3), (destructor, 12)] {
        w.write("repack.prvb", program);
        for backend in ["llvm", "cranelift", "c"] {
            success(w.run(&[
                "build",
                "repack.prvb",
                "--chapter13",
                "--profile",
                "release",
                "--backend",
                backend,
                "-o",
                "repack",
            ]));
            assert_eq!(
                Command::new(w.0.join("repack")).status().unwrap().code(),
                Some(expected),
                "{backend}"
            );
        }
    }
    for (bad, code) in [
        (
            linear.replace("let Limited { n: x, .. } = b;\n    x", "b.n"),
            "P0311",
        ),
        (destructor.replace("b.n = 3;", "b.n = 5;"), "P0312"),
    ] {
        w.write("repack.prvb", bad);
        let out = w.run(&["check", "repack.prvb", "--chapter13"]);
        assert!(
            !out.status.success() && text(&out).contains(code),
            "{}",
            text(&out)
        );
    }
}

#[test]
fn partial_values_repair_starts_with_an_owned_result() {
    let w = Workspace::new();
    let program = r#"use std::partial::Slot;
pub struct Ready { pub item: Slot<u32>, pub full: @(matches!(item, Slot::Full(_))) }
pub fn swap(b: &mut Ready, v: u32) -> u32 {
    let old = b.item.take();
    b.item.write(v);
    b.full = _;
    old
}
fn main() -> u32 {
    let mut b = Ready { item: Slot::Full(5), full: _ };
    let v = swap(&mut b, 7);
    v.wrapping_add(b.item.get())
}
"#;
    w.write("repair-take.prvb", program);
    for backend in ["llvm", "cranelift", "c"] {
        success(w.run(&[
            "build",
            "repair-take.prvb",
            "--chapter13",
            "--profile",
            "release",
            "--backend",
            backend,
            "-o",
            "repair-take",
        ]));
        assert_eq!(
            Command::new(w.0.join("repair-take"))
                .status()
                .unwrap()
                .code(),
            Some(12),
            "{backend}"
        );
    }
    w.write("repair-take.prvb", program.replace("b.item.write(v);", ""));
    let out = w.run(&["check", "repair-take.prvb", "--chapter13"]);
    assert!(
        !out.status.success() && text(&out).contains("P0312"),
        "{}",
        text(&out)
    );
}

#[test]
fn partial_values_repair_each_continuing_branch_after_a_borrow() {
    let w = Workspace::new();
    let program = r#"pub struct Bounded { pub len: usize, pub fits: @(len <= 4usize) }
fn watch(b: &Bounded) -> bool { b.len == 0usize }
pub fn change(b: &mut Bounded, choose: bool) {
    b.len = 10;
    let _n = { let seen = &b.len; seen };
    if choose { b.len = 3; } else { b.len = 4; }
    b.fits = _;
}
fn main() -> u32 {
    let mut b = Bounded { len: 0, fits: _ };
    change(&mut b, true);
    let x = b.len as u32;
    change(&mut b, false);
    x.wrapping_mul(10).wrapping_add(b.len as u32)
}
"#;
    w.write("repair.prvb", program);
    for backend in ["llvm", "cranelift", "c"] {
        success(w.run(&[
            "build",
            "repair.prvb",
            "--chapter13",
            "--profile",
            "release",
            "--backend",
            backend,
            "-o",
            "repair",
        ]));
        assert_eq!(
            Command::new(w.0.join("repair")).status().unwrap().code(),
            Some(34),
            "{backend}"
        );
    }

    for (bad, code) in [
        (program.replace("b.len = 4;", "b.len = 5;"), "P0312"),
        (program.replace("b.len = 4;", "return;"), "P0304"),
        (
            program.replace("b.len = 4;", "let _x = watch(&b); b.len = 4;"),
            "P0304",
        ),
        // Naming the field outside the inner block keeps it borrowed.
        (
            program.replace(
                "let _n = { let seen = &b.len; seen };",
                "let seen = &b.len; let _n = seen;",
            ),
            "P0307",
        ),
    ] {
        w.write("repair.prvb", bad);
        let out = w.run(&["check", "repair.prvb", "--chapter13"]);
        assert!(
            !out.status.success() && text(&out).contains(code),
            "{}",
            text(&out)
        );
    }
}

#[test]
fn partial_values_repair_uses_the_final_value_of_a_field_loan() {
    let w = Workspace::new();
    let program = r#"pub struct Bounded { pub len: usize, pub fits: @(len <= 4usize) }
pub fn set(b: &mut Bounded) {
    b.len = 10;
    { let x = &mut b.len; x = 2; }
    b.fits = _;
}
"#;
    w.write("loan.prvb", program);
    success(w.run(&["check", "loan.prvb", "--chapter13"]));
    w.write("loan.prvb", program.replace("x = 2;", "x = 5;"));
    let out = w.run(&["check", "loan.prvb", "--chapter13"]);
    assert!(
        !out.status.success() && text(&out).contains("P0312"),
        "{}",
        text(&out)
    );
}

#[test]
fn partial_values_repair_opens_the_record_after_the_condition() {
    let w = Workspace::new();
    let program = r#"pub struct Bounded { pub len: usize, pub fits: @(len <= 4usize) }
fn ready(b: &Bounded) -> bool { b.len == 0usize }
pub fn set(b: &mut Bounded) {
    if ready(&b) { b.len = 3; } else { b.len = 4; }
    b.fits = _;
}
"#;
    for good in [
        program.to_string(),
        program.replace("b.len = 4;", "return;"),
        program.replace("b.len = 3;", "let _old = ready(&b);"),
        program
            .replace("b.len = 3;", "let _old = ready(&b);")
            .replace("b.len = 4;", ""),
    ] {
        w.write("arm.prvb", good);
        success(w.run(&["check", "arm.prvb", "--chapter13"]));
    }
    w.write("arm.prvb", program.replace("b.len = 3;", "b.len = 5;"));
    let out = w.run(&["check", "arm.prvb", "--chapter13"]);
    assert!(
        !out.status.success() && text(&out).contains("P0312"),
        "{}",
        text(&out)
    );
}

#[test]
fn partial_values_repair_keeps_local_computations_in_order() {
    let w = Workspace::new();
    let program = r#"
pub struct Bounded { pub len: usize, pub full: @(len <= 4usize) }
fn step(count: &mut u32, n: usize) -> (result: usize)
    gives(@(result === n)) { count = count.wrapping_add(1); n }
pub fn set(b: &mut Bounded, count: &mut u32) -> usize {
    b.len = 3;
    let x = step(&mut count, b.len);
    b.len = x;
    b.full = _;
    x
}
fn main() -> u32 {
    let mut b = Bounded { len: 0, full: _ };
    let mut count: u32 = 0;
    let x = set(&mut b, &mut count);
    if x == 3usize && b.len == 3usize { count.wrapping_add(6) } else { 0 }
}
"#;
    w.write("repair-let.prvb", program);
    for backend in ["llvm", "cranelift", "c"] {
        success(w.run(&[
            "build",
            "repair-let.prvb",
            "--chapter13",
            "--profile",
            "release",
            "--backend",
            backend,
            "-o",
            "repair-let",
        ]));
        assert_eq!(
            Command::new(w.0.join("repair-let"))
                .status()
                .unwrap()
                .code(),
            Some(7),
            "{backend}"
        );
    }
    w.write(
        "repair-let.prvb",
        program.replace("b.len = x;", "b.len = 5;"),
    );
    let out = w.run(&["check", "repair-let.prvb", "--chapter13"]);
    assert!(
        !out.status.success() && text(&out).contains("P0312"),
        "{}",
        text(&out)
    );
}

#[test]
fn partial_values_repair_checks_the_new_values_and_preserves_independent_proofs() {
    let w = Workspace::new();
    let program = r#"
pub struct Bounds {
    pub a: usize,
    pub b: usize,
    pub small: @(a <= 4usize),
    pub big: @(b >= 2usize),
}
pub fn set(x: &mut Bounds) { x.a = 3; x.small = _; }
fn main() -> u32 {
    let mut x = Bounds { a: 0, b: 4, small: _, big: _ };
    set(&mut x);
    x.b = 2;
    x.big = _;
    (x.a as u32).wrapping_add(x.b as u32)
}
"#;
    w.write("repair.prvb", program);
    for backend in ["llvm", "cranelift", "c"] {
        success(w.run(&[
            "build",
            "repair.prvb",
            "--chapter13",
            "--profile",
            "release",
            "--backend",
            backend,
            "-o",
            "repair",
        ]));
        assert_eq!(
            Command::new(w.0.join("repair")).status().unwrap().code(),
            Some(5),
            "{backend}"
        );
    }
    for (bad, code, message) in [
        (
            program.replace("x.a = 3;", "x.a = 5;"),
            "P0312",
            "no fact in scope",
        ),
        (
            program.replace("x.a = 3;", "x.a = 3; x.b = 0;"),
            "P0313",
            "stale",
        ),
        (program.replace("x.small = _;", ""), "P0313", "stale"),
        // A whole use cannot observe the original proof after a write.
        (
            program
                .replace(
                    "pub fn set",
                    "fn read(x: &Bounds) -> usize { x.a }\npub fn set",
                )
                .replace("x.a = 3;", "x.a = 3; let _n = read(&x);"),
            "P0313",
            "stale",
        ),
    ] {
        w.write("repair.prvb", bad);
        let out = w.run(&["check", "repair.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success() && why.contains(code) && why.contains(message),
            "{why}"
        );
    }
}

#[test]
fn partial_values_builder_carries_its_own_prefix() {
    let w = Workspace::new();
    let source = include_str!("../../../../perf/partial/stored-prefix.prvb");
    w.write("stored-prefix.prvb", source);
    for backend in ["llvm", "cranelift"] {
        success(w.run(&[
            "build",
            "stored-prefix.prvb",
            "--chapter13",
            "--profile",
            "release",
            "--backend",
            backend,
            "-o",
            "filling",
        ]));
        let status = Command::new(w.0.join("filling")).status().unwrap();
        assert_eq!(status.code(), Some(31), "{backend}");
    }
    let (builder, _) = source.split_once("fn main").unwrap();
    // Isolate the invariant check from the postcondition about the new
    // element. A skipped write fails even if the caller never reads it.
    let missed = builder
        .replace(
            ",\n              @(final!(self).data[self.len] === Slot::Full(x))",
            "",
        )
        .replace("data[i] = Slot::Full(x);", "let _unused = x;");
    let early = format!(
        "{builder}fn main() -> u32 {{
        let b: Filling<u32> = Filling::new();
        let xs = b.complete();
        xs[0]
    }}"
    );
    for bad in [missed, early] {
        w.write("stored-prefix.prvb", bad);
        let out = w.run(&["check", "stored-prefix.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(!out.status.success() && why.contains("P0312"), "{why}");
    }
}

#[test]
fn partial_values_stored_invariants_cover_empty_suffix_and_zero_capacity() {
    let w = Workspace::new();
    let source = include_str!("../../../../perf/partial/stored-invariants.prvb");
    // Separating the constructor isolates the suffix obligation. At
    // length zero the prefix is vacuous for either initializer.
    let (ctor, rest) = source.split_once("    pub fn push").unwrap();
    let (_, finish) = rest.split_once("    pub fn complete").unwrap();
    let (complete, _) = finish.split_once("fn main").unwrap();
    let ctor_only = format!("{ctor}}}\n");
    w.write("init.prvb", &ctor_only);
    success(w.run(&["check", "init.prvb", "--chapter13"]));
    let invalid = ctor_only
        .replace("fn new()", "fn invalid(x: T)")
        .replace("[Slot::Empty; 4]", "[Slot::Full(x); 4]");
    w.write("init.prvb", invalid);
    let out = w.run(&["check", "init.prvb", "--chapter13"]);
    let why = text(&out);
    assert!(!out.status.success() && why.contains("P0312"), "{why}");
    let zero = format!(
        "{ctor}    pub fn complete{complete}
fn main() -> u32 {{
    let b: Filling<u32> = Filling::new();
    let _data = b.complete();
    7
}}"
    )
    .replace('4', "0");
    w.write("zero.prvb", zero);
    success(w.run(&["check", "zero.prvb", "--chapter13"]));
}

#[test]
fn partial_values_quantified_proof_field_checks_the_bound() {
    let w = Workspace::new();
    let example = r#"
struct Bounded { n: usize, small: @(forall |j: Nat| j < n ==> j < 4) }
fn main() -> u32 {
    let _b = Bounded { n: 4, small: _ };
    7
}
"#;
    w.write("field.prvb", example);
    success(w.run(&["check", "field.prvb", "--chapter13"]));
    w.write("field.prvb", example.replace("n: 4", "n: 5"));
    let out = w.run(&["check", "field.prvb", "--chapter13"]);
    let why = text(&out);
    assert!(!out.status.success() && why.contains("P0312"), "{why}");
}

#[test]
fn partial_values_quantified_field_requires_bounds_and_contents() {
    let w = Workspace::new();
    let example = r#"
use std::partial::Slot;
struct Blank {
    data: [Slot<u32>; 4],
    empty: @(forall |j: Nat| j < 4 ==> matches!(data[j], Slot::Empty)),
}
fn main() -> u32 {
    let _b = Blank { data: [Slot::Empty; 4], empty: _ };
    0
}
"#;
    w.write("blank.prvb", example);
    success(w.run(&["check", "blank.prvb", "--chapter13"]));
    for bad in [
        example.replace("j < 4", "j < 5"),
        example.replace("Slot::Empty))", "Slot::Full(_)))"),
    ] {
        w.write("blank.prvb", bad);
        let out = w.run(&["check", "blank.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(!out.status.success() && why.contains("P0312"), "{why}");
    }
}

#[test]
fn partial_values_loop_checks_bounds_at_entry_and_after_each_write() {
    let w = Workspace::new();
    let source = include_str!("../../../../perf/partial/prefix-loop.prvb");
    w.write("prefix.prvb", source);
    for backend in ["llvm", "cranelift", "c"] {
        success(w.run(&[
            "build",
            "prefix.prvb",
            "--chapter13",
            "--profile",
            "release",
            "--backend",
            backend,
            "-o",
            "prefix",
        ]));
        let status = Command::new(w.0.join("prefix")).status().unwrap();
        assert_eq!(status.code(), Some(31), "{backend}");
    }
    for (bad, site) in [
        (source.replace("data[i].write(i as u32);", ""), "full = _"),
        (
            source.replace("i = i + 1;", "data[i].write(8); i = i + 1;"),
            "data[i].write(8)",
        ),
        (source.replace("j < 4 ==>", "j < 5 ==>"), "let mut empty"),
        (source.replace("j < i ==>", "j < i + 1 ==>"), "let mut full"),
    ] {
        w.write("prefix.prvb", bad);
        let out = w.run(&["check", "prefix.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success() && why.contains("P0312") && why.contains(site),
            "{why}"
        );
    }
}

#[test]
fn partial_values_wrapping_arithmetic_does_not_hide_the_prefix() {
    let w = Workspace::new();
    let source = include_str!("../../../../perf/partial/prefix-loop.prvb")
        .replace("fn main()", "fn fill(x: u32)")
        .replace(
            "data[i].write(i as u32);",
            "let v = x.wrapping_add(i as u32); data[i].write(v);",
        )
        + "\nfn main() -> u32 { fill(4294967295u32) }\n";
    w.write("wrap.prvb", &source);
    for backend in ["llvm", "cranelift"] {
        success(w.run(&[
            "build",
            "wrap.prvb",
            "--chapter13",
            "--profile",
            "release",
            "--backend",
            backend,
            "-o",
            "wrap",
        ]));
        // The stored values are [MAX, 0, 1, 2]. The checksum uses indices 3 and 1.
        let status = Command::new(w.0.join("wrap")).status().unwrap();
        assert_eq!(status.code(), Some(20), "{backend}");
    }
    let skipped = source
        .replace("data[i].write(v);", "")
        .replace("let v =", "let _v =");
    w.write("wrap.prvb", skipped);
    let out = w.run(&["check", "wrap.prvb", "--chapter13"]);
    let why = text(&out);
    assert!(
        !out.status.success() && why.contains("P0312") && why.contains("full = _"),
        "{why}"
    );
}

#[test]
fn partial_values_copy_arrays_remain_independent_after_a_loop() {
    let w = Workspace::new();
    let source = include_str!("../../../../perf/partial/prefix-loop.prvb");
    let (before, _) = source.split_once("    ys[3].wrapping_mul").unwrap();
    // The source is Copy. Whichever array is updated, the other must
    // keep the old value 3. A shared stack slot would give 198.
    for (start, write) in [
        (before.to_owned(), "data[3] = Slot::Full(99);"),
        (before.replace("let ys =", "let mut ys ="), "ys[3] = 99;"),
    ] {
        let example = format!("{start}    {write}\n    ys[3].wrapping_add(data[3].finish())\n}}\n");
        w.write("independent.prvb", example);
        success(w.run(&[
            "build",
            "independent.prvb",
            "--chapter13",
            "--profile",
            "release",
            "--backend",
            "cranelift",
            "-o",
            "independent",
        ]));
        let status = Command::new(w.0.join("independent")).status().unwrap();
        assert_eq!(status.code(), Some(102), "{write}");
    }
}

#[test]
fn partial_values_copy_builder_can_leave_the_suffix_unspecified() {
    let w = Workspace::new();
    let source = include_str!("../../../../perf/partial/copy-prefix.prvb");
    w.write("copy.prvb", source);
    for backend in ["cranelift", "llvm"] {
        success(w.run(&[
            "build",
            "copy.prvb",
            "--chapter13",
            "--profile",
            "release",
            "--backend",
            backend,
            "-o",
            "copy",
        ]));
        let status = Command::new(w.0.join("copy")).status().unwrap();
        assert_eq!(status.code(), Some(31), "{backend}");
    }
    // Replacing a Copy slot needs no tag proof. Calling write would
    // require Empty. Omitting the store cannot establish the new prefix.
    for change in ["self.data[i].write(x);", "let _v = x;"] {
        w.write(
            "copy.prvb",
            source.replace("self.data[i] = Slot::Full(x);", change),
        );
        let out = w.run(&["check", "copy.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(!out.status.success() && why.contains("P0312"), "{why}");
    }
}

#[test]
fn partial_values_quantified_push_preserves_the_prefix_and_suffix() {
    let w = Workspace::new();
    let program = include_str!("../../../../perf/partial/quantified.prvb");
    w.write("prefix.prvb", program);
    success(w.run(&["check", "prefix.prvb", "--chapter13"]));
    for bad in [
        program.replace("j < b.len ==>", "j < b.len + 1 ==>"),
        program.replace("b.len <= j && j < 4 ==>", "b.len <= j && j < 5 ==>"),
        program.replace("self.len <= j", "self.len < j"),
        program.replace("j < self.len + 1", "j < self.len + 2"),
        program.replace("self.len === 4usize", "self.len === 3usize"),
    ] {
        w.write("prefix.prvb", bad);
        let out = w.run(&["check", "prefix.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(!out.status.success() && why.contains("P0312"), "{why}");
    }
}

#[test]
fn partial_values_quantified_calls_reuse_only_the_current_bounds() {
    let w = Workspace::new();
    let mut program = include_str!("../../../../perf/partial/quantified.prvb").to_owned();
    program.push_str(
        r#"
fn main() -> u32 {
    let mut b: Filling<u32> = Filling::new();
    b.push(1);
    b.push(2);
    b.push(3);
    b.push(4);
    let a = b.complete();
    let left = a[0].wrapping_mul(3).wrapping_add(a[1]);
    let right = a[2].wrapping_mul(3).wrapping_add(a[3]);
    left.wrapping_mul(9).wrapping_add(right)
}
"#,
    );
    w.write("sequence.prvb", &program);
    for backend in ["llvm", "cranelift"] {
        success(w.run(&[
            "build",
            "sequence.prvb",
            "--chapter13",
            "--profile",
            "release",
            "--backend",
            backend,
            "-o",
            "sequence",
        ]));
        // A positional checksum exercises both ends of the array.
        let status = Command::new(w.0.join("sequence")).status().unwrap();
        assert_eq!(status.code(), Some(58), "{backend}");
    }
    for (bad, site) in [
        (
            program.replace("    b.push(3);\n    b.push(4);", ""),
            "b.complete()",
        ),
        (
            program.replace("    b.push(4);", "    b.push(4);\n    b.push(5);"),
            "b.push(5)",
        ),
    ] {
        w.write("sequence.prvb", bad);
        let out = w.run(&["check", "sequence.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success() && why.contains("P0312") && why.contains(site),
            "{why}"
        );
    }
}

fn quantified_filling(n: usize) -> String {
    include_str!("../../../../perf/partial/quantified.prvb")
        .replace("4usize", &format!("{n}usize"))
        .replace("; 4]", &format!("; {n}]"))
        .replace("j < 4", &format!("j < {n}"))
}

#[test]
fn partial_values_quantified_push_moves_linear_payloads_once() {
    let w = Workspace::new();
    let methods = quantified_filling(2).replace("T: Copy", "T: ?Discard");
    let program = methods.clone()
        + r#"
#[derive(!Discard)]
pub struct Ticket { pub x: u32 }

pub fn pair<T: ?Discard>(a: T, c: T) -> [T; 2] {
    let mut b: Filling<T> = Filling::new();
    b.push(a);
    b.push(c);
    b.complete()
}

fn main() -> u32 {
    let a = pair(Ticket { x: 3 }, Ticket { x: 1 });
    let mut slots = std::partial::open<[Slot<Ticket>; 2], [Ticket; 2]>(a);
    let Ticket { x: first } = slots[0].take();
    let Ticket { x: second } = slots[1].take();
    first.wrapping_mul(10).wrapping_add(second)
}
"#;
    w.write("tickets.prvb", &program);
    for (backend, profile) in [
        ("cranelift", "dev"),
        ("cranelift", "release"),
        ("llvm", "release"),
    ] {
        success(w.run(&[
            "build",
            "tickets.prvb",
            "--chapter13",
            "--backend",
            backend,
            "--profile",
            profile,
            "-o",
            "tickets",
        ]));
        let status = Command::new(w.0.join("tickets")).status().unwrap();
        assert_eq!(status.code(), Some(31), "{backend} {profile}");
    }

    // Here each push instantiates the payload equality with a concrete
    // record. Its model must still be well typed when proving the next
    // call's preconditions, just as it was under the generic binder.
    let direct = program.replace(
        "let a = pair(Ticket { x: 3 }, Ticket { x: 1 });",
        r#"let mut b: Filling<Ticket> = Filling::new();
    b.push(Ticket { x: 3 });
    b.push(Ticket { x: 1 });
    let a = b.complete();"#,
    );
    w.write("direct.prvb", direct);
    success(w.run(&["check", "direct.prvb", "--chapter13"]));

    for (bad, code, site) in [
        (
            methods.replace("fn new()", "fn new(x: T)").replace(
                "data: [Slot::Empty; 2]",
                "data: [Slot::Empty, Slot::Full(x)]",
            ),
            "P0312",
            "Slot::Full(x)",
        ),
        (
            program
                .replace("a: T, c: T", "a: T")
                .replace("    b.push(c);", "")
                .replace("Ticket { x: 3 }, Ticket { x: 1 }", "Ticket { x: 3 }"),
            "P0312",
            "b.complete()",
        ),
        (
            program.replace(
                "let Ticket { x: second } = slots[1].take();",
                "let second = 0;",
            ),
            "P0311",
            "linear payload",
        ),
    ] {
        w.write("tickets.prvb", bad);
        let out = w.run(&["check", "tickets.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success() && why.contains(code) && why.contains(site),
            "{why}"
        );
    }
}

#[test]
fn partial_values_linear_loop_checks_the_cursor_and_each_take() {
    let w = Workspace::new();
    let src = include_str!("../../../../perf/partial/linear-loop.prvb");
    w.write("tickets.prvb", src);
    success(w.run(&["check", "tickets.prvb", "--chapter13"]));
    // The same prefix should work with a copyable record. In both
    // cases the domain of the tag test comes from generic substitution.
    w.write(
        "tickets.prvb",
        src.replace("!Discard", "Copy").replace("?Discard", "Copy"),
    );
    success(w.run(&["check", "tickets.prvb", "--chapter13"]));
    for (bad, site) in [
        (
            src.replace("while b.len < 2usize", "while b.len <= 2usize"),
            "b.push(",
        ),
        (
            src.replace("slots[1].take()", "slots[0].take()"),
            "second } = slots[0].take()",
        ),
        (
            src.replace("slots[1].take()", "slots[2].take()"),
            "slots[2].take()",
        ),
        (
            src.replace("self.data[i].write(x);", "self.data[0].write(x);"),
            "self.data[0].write(x)",
        ),
    ] {
        w.write("tickets.prvb", bad);
        let out = w.run(&["check", "tickets.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(
            !out.status.success() && why.contains("P0312") && why.contains(site),
            "{why}"
        );
    }
}

#[test]
fn partial_values_lengths_beyond_the_linear_fact_budget() {
    let w = Workspace::new();
    let mut program = quantified_filling(16);
    program.push_str("fn main() -> u32 {\n    let mut b: Filling<u32> = Filling::new();\n");
    for i in 1..=16 {
        program.push_str(&format!("    b.push({i});\n"));
    }
    program.push_str("    let ys = b.complete();\n    ys[15]\n}\n");
    w.write("sixteen.prvb", program);
    success(w.run(&["check", "sixteen.prvb", "--chapter13"]));
}

#[test]
fn partial_values_zero_length_repeats_evaluate_the_operand_once() {
    let w = Workspace::new();
    let mut empty = quantified_filling(0);
    empty.push_str(
        r#"
fn main() -> u32 {
    let b: Filling<u32> = Filling::new();
    let _values = b.complete();
    0
}
"#,
    );
    let effects = r#"fn next(n: &mut u32) -> u32 {
    n = n.wrapping_add(1);
    n
}
fn empty<T: Copy>(x: T) -> [T; 0] { [x; 0] }
fn main() -> u32 {
    let mut n = 6u32;
    let _xs = [next(&mut n); 0];
    let _ys = empty(next(&mut n));
    n
}
"#;
    // The first program uses an empty union and a vacuous prefix.
    // The second also tests the generic path with an ordinary integer.
    for (program, expected) in [(empty.as_str(), 0), (effects, 8)] {
        w.write("zero.prvb", program);
        for (backend, profile) in [("cranelift", "dev"), ("llvm", "release"), ("c", "release")] {
            success(w.run(&[
                "build",
                "zero.prvb",
                "--chapter13",
                "--profile",
                profile,
                "--backend",
                backend,
                "-o",
                "zero",
            ]));
            let status = Command::new(w.0.join("zero")).status().unwrap();
            assert_eq!(status.code(), Some(expected), "{backend} {profile}");
        }
    }
}

#[test]
fn partial_values_repeated_empty_slot_in_a_shared_generic_body() {
    let w = Workspace::new();
    let methods = include_str!("../../../../perf/partial/quantified.prvb");
    // Instantiate a one-element builder to exercise both shared and
    // specialized erasure, including the final read of the payload.
    let mut program = methods
        .replace("4usize", "1usize")
        .replace("; 4]", "; 1]")
        .replace("j < 4", "j < 1");
    program.push_str(
        r#"
fn main() -> u32 {
    let mut b: Filling<u32> = Filling::new();
    b.push(7);
    let ys = b.complete();
    ys[0]
}
"#,
    );
    w.write("one.prvb", program);
    for (backend, profile) in [("cranelift", "dev"), ("llvm", "release")] {
        success(w.run(&[
            "build",
            "one.prvb",
            "--chapter13",
            "--profile",
            profile,
            "--backend",
            backend,
            "-o",
            "one",
        ]));
        let status = Command::new(w.0.join("one")).status().unwrap();
        assert_eq!(status.code(), Some(7));
    }
}

#[test]
fn partial_values_prefix_builder_preserves_contents_and_order() {
    let w = Workspace::new();
    let program = include_str!("../../../../perf/partial/filling.prvb");
    w.write("filling.prvb", program);
    success(w.run(&["check", "filling.prvb", "--chapter13"]));
    for bad in [
        program.replace("prefix.second(7)", "prefix.first(7)"),
        program.replace("empty.first(2)", "empty.second(2)"),
        program.replace("let full = prefix.second(7);", "let full = prefix;"),
        program.replace("b.data[0] === self.data[0]", "b.data[0] === Slot::Empty"),
        program.replace("b.data[1] === Slot::Full(x)", "b.data[1] === Slot::Empty"),
    ] {
        w.write("filling.prvb", bad);
        let out = w.run(&["check", "filling.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(!out.status.success() && why.contains("P0312"), "{why}");
    }
}

#[test]
fn partial_values_final_array_keeps_the_bound_and_the_other_element() {
    let w = Workspace::new();
    let program = r#"use std::partial::Slot;
fn set<T: Copy>(data: &mut [Slot<T>; 2], x: T)
    needs(@(matches!(data[0], Slot::Empty)))
    gives(@(matches!(final!(data)[0], Slot::Full(_))),
          @(final!(data)[0] === Slot::Full(x)),
          @(final!(data)[1] === data[1]))
{
    data[0].write(x);
}
fn main() -> u32 {
    let mut a: [Slot<u32>; 2] = [Slot::Empty, Slot::Full(7)];
    set(&mut a, 2);
    a[0].get()
}
"#;
    w.write("set.prvb", program);
    success(w.run(&["check", "set.prvb", "--chapter13"]));
    for bad in [
        program.replace("final!(data)[1]", "final!(data)[2]"),
        program.replace(
            "final!(data)[1] === data[1]",
            "final!(data)[1] === Slot::Full(x)",
        ),
        program.replace(
            "final!(data)[0] === Slot::Full(x)",
            "final!(data)[0] === Slot::Empty",
        ),
        program.replace("data[0].write(x);", ""),
    ] {
        assert_ne!(bad, program);
        w.write("set.prvb", bad);
        let out = w.run(&["check", "set.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(!out.status.success() && why.contains("P0312"), "{why}");
    }
    // A final projection does not turn a shared parameter into an
    // exclusive one. Remove the write too so only the contract is bad.
    let shared = program
        .replace("&mut [Slot", "&[Slot")
        .replace("&mut a, ", "&a, ")
        .replace("data[0].write(x);", "");
    w.write("set.prvb", shared);
    let out = w.run(&["check", "set.prvb", "--chapter13"]);
    let why = text(&out);
    assert!(
        !out.status.success() && why.contains("`final!` outside the signature"),
        "{why}"
    );
}

#[test]
fn partial_values_in_place_prefix_builder_preserves_contents_and_order() {
    let w = Workspace::new();
    let program = include_str!("../../../../perf/partial/in_place.prvb");
    w.write("fill.prvb", program);
    success(w.run(&["check", "fill.prvb", "--chapter13"]));
    for bad in [
        program.replace("b.push(7);", "b.push(7); b.push(9);"),
        program.replace("b.push(2);", "b.second(2);"),
        program.replace("b.push(7);", ""),
        program.replace("self.second(x);", "self.first(x);"),
        program.replace(
            "final!(self).len === self.len + 1",
            "final!(self).len === self.len",
        ),
        program.replace("self.len = 2;", "self.len = 1;"),
        program.replace(
            "final!(self).data[0] === self.data[0]",
            "final!(self).data[0] === Slot::Empty",
        ),
        program.replace(
            "final!(self).data[1] === Slot::Full(x)",
            "final!(self).data[1] === Slot::Empty",
        ),
    ] {
        assert_ne!(bad, program);
        w.write("fill.prvb", bad);
        let out = w.run(&["check", "fill.prvb", "--chapter13"]);
        let why = text(&out);
        assert!(!out.status.success() && why.contains("P0312"), "{why}");
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn partial_values_generic_array_stride_includes_padding() {
    let w = Workspace::new();
    w.write(
        "padding.prvb",
        r#"
use std::partial::{Slot, finish, open};
#[derive(Copy)]
struct Entry { tag: u8, charge: u64 }
fn round_trip(xs: [Entry; 2]) -> [Entry; 2] {
    let a = open<[Slot<Entry>; 2], [Entry; 2]>(xs);
    finish<[Slot<Entry>; 2], [Entry; 2]>(a)
}
fn reverse<T: Copy>(a: [T; 2]) -> [T; 2] { [a[1], a[0]] }
fn main() -> u32 {
    let xs = [Entry { tag: 3, charge: 7 }, Entry { tag: 5, charge: 11 }];
    let c = reverse(round_trip(xs));
    let t: [Slot<u32>; 0] = [];
    let _empty = finish<[Slot<u32>; 0], [u32; 0]>(t);
    if c[0].tag == 5 { 19 } else { 1 }
}
"#,
    );
    for backend in ["c", "cranelift", "llvm"] {
        success(w.run(&[
            "build",
            "padding.prvb",
            "--chapter13",
            "--backend",
            backend,
            "--profile",
            "dev",
            "-o",
            "padding",
        ]));
        let status = Command::new(w.0.join("padding")).status().unwrap();
        assert_eq!(status.code(), Some(19), "{backend}");
    }
}

#[test]
fn partial_values_prove_the_payload_and_the_untouched_index() {
    let w = Workspace::new();
    let update = r#"
fn update(src: [u32; 2], n: u32) -> (dst: [u32; 2])
    gives(@(dst[0] === n), @(dst[1] === src[1]))
{
    let mut data = src;
    data[0] = n;
    data
}
"#;
    let slots = r#"
use std::partial::Slot;
fn update(src: [Slot<u32>; 2], n: u32) -> (dst: [Slot<u32>; 2])
    needs(@(matches!(src[0], Slot::Empty)))
    gives(@(dst[0] === Slot::Full(n)), @(dst[1] === src[1]))
{
    let mut data = src;
    data[0].write(n);
    data
}
"#;
    for program in [update, slots] {
        w.write("update.prvb", program);
        success(w.run(&["check", "update.prvb", "--chapter13"]));
        for bad in [
            program.replace("dst[0]", "dst[1]"),
            program.replace("dst[1]", "dst[0]"),
            program.replace("src[1]", "src[0]"),
        ] {
            w.write("update.prvb", bad);
            let out = w.run(&["check", "update.prvb", "--chapter13"]);
            let why = text(&out);
            assert!(!out.status.success() && why.contains("P0312"), "{why}");
        }
    }
}

#[test]
fn partial_values_storage_record_distinguishes_snapshot_identity_and_borrow_mode() {
    let w = Workspace::new();
    let source = r#"use std::partial::Slot;
#[derive(!Discard)]
perm Storage(id: Nat, addr: Nat) { value: Snap<Slot<u32>> }
fn inspect(s: &Storage(1, 0)) -> u32
    needs(@(matches!(s.value, Slot::Full(_))))
{ 12 }
fn relay(s: &Storage(1, 0)) -> u32
    needs(@(matches!(s.value, Slot::Full(_))))
{ inspect(&s) }
fn preserve(t: &mut Storage(2, 0))
    gives(@(final!(t).value === t.value))
{}
fn twice(t: &mut Storage(2, 0))
    gives(@(final!(t).value === t.value))
{ preserve(&mut t); preserve(&mut t); }
"#;
    let check = |source: &str| {
        w.write("storage.prvb", source);
        w.run(&["check", "storage.prvb", "--chapter13"])
    };
    let good = check(source);
    assert!(good.status.success(), "{}", text(&good));
    for (bad, error) in [
        (
            source.replace("relay(s: &Storage(1", "relay(s: &Storage(2"),
            "P0224",
        ),
        (
            source.replace("relay(s: &Storage(1, 0", "relay(s: &Storage(1, 1"),
            "P0224",
        ),
        (source.replacen("Slot::Full(_)", "Slot::Empty", 1), "P0312"),
        (
            source.replace("relay(s: &Storage", "relay(s: Storage"),
            "P0311",
        ),
        (
            source.replace("relay(s: &Storage(1, 0)", "relay(s: &Storage"),
            "P0201",
        ),
        (
            source.replace("relay(s: &Storage(1", "relay(s: &Storage(true"),
            "P0200",
        ),
    ] {
        let out = check(&bad);
        let required = match error {
            "P0224" => "matching logical indices",
            "P0311" => "a linear permission still needs to be consumed",
            "P0201" => "missing logical indices for `Storage`",
            _ => error,
        };
        assert!(
            !out.status.success() && text(&out).contains(error) && text(&out).contains(required),
            "{error} for {bad}\n{}",
            text(&out)
        );
    }
}

fn storage_charter() -> String {
    include_str!("../../elab/tests/charter-laws.prvb")
        .split("logic fn empty_is_valid")
        .next()
        .unwrap()
        .replace(
            "use std::perm::Charter;",
            "use std::perm::{Asset, Charter, Deed};",
        )
        .replace("Piece::Empty => _", "Piece::Empty => { _ }")
}

#[test]
fn partial_values_storage_state_can_index_an_owned_deed() {
    let w = Workspace::new();
    let charter = storage_charter();
    let source = format!(
        r#"{charter}
#[derive(!Discard)]
perm Stamp(a: Asset<Piece>) {{ state: Piece, authority: Deed<Piece>(a, state) }}
fn inspect<a: Asset<Piece>>(s: &Stamp(a))
    needs(@(s.state === Piece::Empty))
    gives(@(s.state === Piece::Empty))
{{}}
"#
    );
    let check = |source: &str| {
        w.write("stamp.prvb", source);
        w.run(&["check", "stamp.prvb", "--chapter13"])
    };
    let good = check(&source);
    assert!(good.status.success(), "{}", text(&good));
    let bad = check(&source.replace("(a, state)", "(a, a)"));
    assert!(
        !bad.status.success() && text(&bad).contains("P0200"),
        "{}",
        text(&bad)
    );
}

#[test]
fn partial_values_storage_forwards_payload_identity_and_the_slot_tag() {
    let w = Workspace::new();
    let source = r#"use std::partial::Slot;
#[derive(!Discard)]
perm Storage<T: ?Discard>(id: Nat, addr: Nat) { value: Snap<Slot<T>> }
fn inspect<T: ?Discard>(s: &Storage<T>(1, 0)) -> u32
    needs(@(matches!(s.value, Slot::Full(_))))
{ 12 }
fn relay(s: &Storage<u64>(1, 0)) -> u32
    needs(@(matches!(s.value, Slot::Full(_))))
{ inspect<u64>(&s) }
"#;
    let check = |source: &str| {
        w.write("payload.prvb", source);
        w.run(&["check", "payload.prvb", "--chapter13"])
    };
    for good in [
        source.to_owned(),
        source.replace("inspect<u64>", "inspect"),
        source
            .replace("relay(", "relay<U: ?Discard>(")
            .replace("u64", "U"),
        source
            .replace("relay(", "relay<U: ?Discard>(")
            .replace("u64", "[U; 2]"),
        source.replace("u64", "(u32, bool)"),
        source.replace("u64", "Ticket") + "\n#[derive(!Discard)]\nstruct Ticket { id: u32 }\n",
    ] {
        let out = check(&good);
        assert!(out.status.success(), "{good}\n{}", text(&out));
    }
    for (bad, code) in [
        (source.replace("inspect<u64>", "inspect<usize>"), "P0200"),
        (source.replace("Storage<u64>(1", "Storage<u64>(2"), "P0224"),
        (source.replacen("Slot::Full(_)", "Slot::Empty", 1), "P0312"),
    ] {
        let out = check(&bad);
        assert!(
            !out.status.success() && text(&out).contains(code),
            "{bad}\n{}",
            text(&out)
        );
    }
}

#[test]
fn partial_values_storage_steps_transfer_the_deed_and_its_state_together() {
    let w = Workspace::new();
    let charter = storage_charter();
    let check = |source: &str| {
        w.write("authority.prvb", format!("{charter}\n{source}"));
        w.run(&["check", "authority.prvb", "--chapter13"])
    };
    let stamp = r#"
#[derive(!Discard)]
perm Stamp(a: Asset<Piece>) { state: Piece, authority: Deed<Piece>(a, state) }
logic fn wrap<a: Asset<Piece>>(state: Piece, d: Deed<Piece>(a, state)) -> Stamp(a) {
    Stamp { state: state, authority: d }
}
logic fn unpack<a: Asset<Piece>>(s: Stamp(a)) -> (state: Piece, asset: Deed<Piece>(a, state)) {
    let Stamp { state, authority } = s;
    (state, authority)
}
logic fn round<a: Asset<Piece>>(s: Stamp(a)) -> Stamp(a) {
    let (old, deed) = unpack(s);
    wrap(old, deed)
}
logic fn reverse<a: Asset<Piece>>(s: Stamp(a)) -> Stamp(a) {
    let Stamp { authority: deed, state: old } = s;
    Stamp { authority: deed, state: old }
}
"#;
    let generic = r#"
#[derive(!Discard)]
perm Stamp<T: ?Discard>(a: Asset<Piece>) {
    slot: Snap<T>, state: Piece, authority: Deed<Piece>(a, state)
}
logic fn wrap<T: ?Discard, a: Asset<Piece>>(slot: Snap<T>, state: Piece, d: Deed<Piece>(a, state)) -> Stamp<T>(a) {
    Stamp { slot: slot, state: state, authority: d }
}
logic fn relay<T: ?Discard, a: Asset<Piece>>(s: Stamp<T>(a)) -> Stamp<T>(a) { s }
logic fn twice<T: ?Discard, a: Asset<Piece>>(s: Stamp<T>(a)) -> Stamp<T>(a) {
    let t = relay(s);
    relay(t)
}
logic fn forward<a: Asset<Piece>>(s: Stamp<u64>(a)) -> Stamp<u64>(a) { twice(s) }
"#;
    for source in [
        stamp.to_owned(),
        generic.to_owned(),
        generic.replace("u64", "(u64, bool)"),
    ] {
        let out = check(&source);
        assert!(out.status.success(), "{source}\n{}", text(&out));
    }
    let declaration = stamp.split("logic fn wrap").next().unwrap();
    let wrap = stamp.split("logic fn unpack").next().unwrap();
    for (bad, code, reason) in [
        (
            wrap.replace("wrap<a:", "wrap<b: Asset<Piece>, a:")
                .replace("-> Stamp(a)", "-> Stamp(b)"),
            "P0224",
            "deed for that state",
        ),
        (
            wrap.replace("(state: Piece, d:", "(other: Piece, state: Piece, d:")
                .replace("state: state", "state: other"),
            "P0224",
            "deed for that state",
        ),
        (
            stamp.split("logic fn round").next().unwrap().replacen(
                "(s: Stamp(a))",
                "(s: &Stamp(a))",
                1,
            ),
            "P0224",
            "ownership of a borrowed permission",
        ),
        (
            generic.replace("relay(t)", "relay(s)"),
            "P0310",
            "already been moved",
        ),
        (
            generic.replace("-> Stamp<u64>(a)", "-> Stamp<usize>(a)"),
            "P0200",
            "Stamp<usize>",
        ),
        (
            generic
                .replace("forward<a:", "forward<b: Asset<Piece>, a:")
                .replace("-> Stamp<u64>(a)", "-> Stamp<u64>(b)"),
            "P0224",
            "matching logical indices",
        ),
        (
            format!("{declaration}\nlogic fn missing<a: Asset<Piece>>(s: Stamp(a)) {{}}"),
            "P0311",
            "still needs to be consumed",
        ),
    ] {
        let out = check(&bad);
        let message = text(&out);
        assert!(
            !out.status.success()
                && message.contains(code)
                && message.contains(reason)
                && !message.contains("$given")
                && !message.contains("$record"),
            "{code} for {bad}\n{message}"
        );
    }
}

#[test]
fn partial_values_storage_pointer_address_is_logical_and_keeps_its_owner() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("pointer.prvb", s);
        w.run(&["check", "pointer.prvb", "--chapter13"])
    };
    let copy = r#"use std::mem::Ptr;
fn copy_addr<T: ?Discard>(p: Ptr<T>) -> (q: Ptr<T>)
    gives(@(q.addr === p.addr))
{ p }
"#;
    let indexed = r#"use std::mem::{Ptr, Addr};
#[derive(!Discard)]
perm Receipt(index: Addr) { held: Nat }
fn read<T: ?Discard>(p: Ptr<T>, r: &Receipt(p.addr)) -> u32 { 1 }
fn f(p: Ptr<u64>, r: &Receipt(p.addr)) -> u32 { read(p, &r) }
"#;
    let concrete = copy
        .replace("<T: ?Discard>", "")
        .replace("Ptr<T>", "Ptr<u64>");
    for s in [
        copy.to_string(),
        concrete.clone(),
        concrete.replace("u64", "()"),
        indexed.to_string(),
    ] {
        let out = check(&s);
        assert!(out.status.success(), "{s}\n{}", text(&out));
    }
    for access in [
        "fn bad(p: Ptr<u32>) -> Addr { p.addr }",
        "fn bad(p: Ptr<u32>) { let _a = p.addr; }",
    ] {
        let out = check(&format!("use std::mem::{{Addr, Ptr}};\n{access}"));
        let why = text(&out);
        assert!(
            !out.status.success()
                && why.contains("P0213")
                && why.contains("a pointer's `addr` is available only in logical code")
                && why.contains("compare pointers directly at runtime")
                && !why.contains("P0900"),
            "{why}"
        );
    }
    for (s, code) in [
        (
            copy.replace("(p: Ptr<T>)", "(p: Ptr<T>, other: Ptr<T>)")
                .replace("{ p }", "{ other }"),
            "P0312",
        ),
        (
            indexed.replace(
                "fn f(p: Ptr<u64>, r: &Receipt(p.addr))",
                "fn f(p: Ptr<u64>, q: Ptr<u64>, r: &Receipt(q.addr))",
            ),
            "P0224",
        ),
        (indexed.replace("Addr", "CellId"), "P0200"),
        (
            "use std::mem::Addr;\nlogic fn key(a: Addr) -> Nat { a.key }".to_owned(),
            "P0204",
        ),
        (
            "use std::mem::CellId;\nlogic fn make() -> CellId { CellId { key: 1 } }".to_owned(),
            "P0204",
        ),
    ] {
        let out = check(&s);
        assert!(
            !out.status.success() && text(&out).contains(code),
            "{s}\n{}",
            text(&out)
        );
    }
}

#[test]
fn partial_values_storage_borrowed_child_carries_its_own_state() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("read.prvb", s);
        w.run(&["check", "read.prvb", "--chapter13"])
    };
    let cell = include_str!("../../elab/tests/borrowed-slot.prvb");
    let contract = include_str!("../../elab/tests/borrowed-wrapper.prvb");
    for good in [contract, cell] {
        let out = check(good);
        assert!(out.status.success(), "{good}\n{}", text(&out));
    }
    let stale = cell.replace(
        "matches!(w.storage.state, Slot::Empty)",
        "matches!(w.storage.state, Slot::Full(_))",
    );
    let moved = cell.to_owned()
        + r#"
logic fn forward<T: ?Discard, id: CellId, addr: Addr>(w: Wrapper<T>(id, addr))
    -> Wrapper<T>(id, addr) {
    let transferred = w;
    let _known = see(&w.storage);
    transferred
}
"#;
    for (bad, code) in [(stale, "P0312"), (moved, "P0310")] {
        let out = check(&bad);
        assert!(
            !out.status.success() && text(&out).contains(code),
            "{bad}\n{}",
            text(&out)
        );
    }
}

#[test]
fn partial_values_storage_keeps_the_deed_and_both_shares_in_sync() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("stake.prvb", s);
        w.run(&["check", "stake.prvb", "--chapter13"])
    };
    // The isolated elaboration fixture uses two different natural indices.
    // Here use the real libstd shares and exercise the very same calls.
    let src = include_str!("../../elab/tests/permission-charter.prvb")
        .replace("CellId, Addr}", "CellId, Addr, Frac}")
        .replace("Nat", "Frac")
        .replace(", 2,", ", Frac::half(),");
    for good in [
        &src,
        &src.replace("to(id, addr, 1, next), frame", "to(id, addr, 1, next), _"),
    ] {
        let out = check(good);
        assert!(out.status.success(), "{}", text(&out));
    }
    for (bad, code) in [
        (
            src.replace("state, deed: a }, Storage", "state, deed: b }, Storage"),
            "P0310",
        ),
        (
            src.replace(
                "==> C::valid(C::join(cell(id, addr, 1, next), r))",
                "==> C::valid(C::join(cell(id, addr, 1, s.state), r))",
            ),
            "P0312",
        ),
        (
            src.replace(
                "s: Storage<C, T>(asset, id, addr, 1, from)",
                "s: Storage<C, T>(asset, id, addr, Frac::half(), from)",
            ),
            "P0224",
        ),
        (
            src.replace(
                "addr: Addr>(\n    from:",
                "addr: Addr, other: CellId>(\n    from:",
            )
            .replace(
                "out: Storage<C, U>(asset, id,",
                "out: Storage<C, U>(asset, other,",
            ),
            "P0321",
        ),
        (
            src.replace("state: next, deed: updated", "state: next, deed: deed"),
            "P0310",
        ),
        (
            src.replace(
                "C::valid(cell(id, addr, f, s.state))",
                "C::valid(cell(id, addr, 1, s.state))",
            ),
            "P0312",
        ),
        (
            src.replace(
                "s: Storage<C, T>(asset, id, addr, 1, cell)",
                "s: Storage<C, T>(asset, id, addr, Frac::half(), cell)",
            ),
            "P0224",
        ),
        (
            src.replace(
                "f, l.state) !== cell(id, addr, g, r.state)",
                "f, l.state) !== cell(id, addr, g, l.state)",
            ),
            "two borrowed stakes differ",
        ),
        (
            src.replace(
                "same: @(left.state === right.state)",
                "same: @(left.state === left.state)",
            ),
            "P0312",
        ),
        (
            src.replace(
                "id, addr, 1, to), proof",
                "id, addr, Frac::half(), to), proof",
            ),
            "P0224",
        ),
        (
            src.replace(
                "C::valid(C::join(to(id, addr, 1, next), r))",
                "C::valid(C::join(from(id, addr, 1, s.state), r))",
            ),
            "permission requirement at this call",
        ),
        (
            src.replace(
                "update(deed, C::join(half, half), frame)",
                "update(deed, half, frame)",
            ),
            "change to the deed's stake",
        ),
        (
            src.replace(
                "update(deed, C::join(half, half), frame)",
                "update(deed, half, _)",
            ),
            "P0312",
        ),
        (
            "use std::mem::CellStorage;\nfn main() {}".to_owned(),
            "P0103",
        ),
    ] {
        assert_ne!(bad, src);
        let out = check(&bad);
        let msg = text(&out);
        assert!(
            !out.status.success() && !msg.contains("P0900") && msg.contains(code),
            "wanted {code} for {bad}\n{msg}"
        );
    }
}

#[test]
fn partial_values_storage_full_cell_can_hold_an_empty_payload() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("cell.prvb", s);
        w.run(&["check", "cell.prvb", "--chapter13"])
    };
    // Exercise the checked library definitions as ordinary user code
    // so that each deliberately bad variant is checked in isolation.
    let library = include_str!("../../../../std/mem/mem.prvb");
    let storage = library
        .split_once("perm CellStorage<")
        .unwrap()
        .1
        .split_once("logic fn valid_cell_stake")
        .unwrap()
        .0;
    let wrappers = library
        .split_once("perm VacantStake<")
        .unwrap()
        .1
        .split_once("logic fn split_live_stake")
        .unwrap()
        .0;
    let nested = r#"logic fn empty_inside<C: ?Discard + Charter, T: ?Discard, asset: Asset<C>, id: CellId, addr: Addr>(
    cell: CellId -> Addr -> Frac -> Snap<Slot<Slot<T>>> -> C,
    s: CellStorage<C, Slot<T>>(asset, id, addr, 1, cell),
    payload: Snap<Slot<T>>,
    inner: @(matches!(payload, Slot::Empty)),
    outer: @(s.state === Slot::Full(payload))
) -> (out: LiveStake<C, Slot<T>>(asset, id, addr, 1, cell), stored: @(matches!(out.value, Slot::Empty))) {
    let (out, _exact) = mark_live_stake(cell, s, payload, outer);
    (out, _)
}
"#;
    let src = format!(
        r#"use std::mem::{{CellId, Addr, Frac}};
use std::partial::Slot;
use std::perm::{{Asset, Charter, Deed}};
#[derive(!Discard)]
perm CellStorage<{storage}
#[derive(!Discard)]
perm VacantStake<{wrappers}
{nested}
"#
    );
    for good in [
        &src,
        &src.replace("storage: s, empty: clear", "storage: s, empty: _"),
    ] {
        let out = check(good);
        assert!(out.status.success(), "{}", text(&out));
    }
    for (bad, code) in [
        (
            src.replace("cell, s, payload, outer", "cell, s, payload, inner"),
            "P0312",
        ),
        (
            src.replace(
                "outer: @(s.state === Slot::Full(payload))",
                "outer: @(matches!(s.state, Slot::Empty))",
            ),
            "P0312",
        ),
        (
            src.replace(
                "full: @(storage.state === Slot::Full(value))",
                "full: @(matches!(storage.state, Slot::Empty))",
            ),
            "P0312",
        ),
        (
            src.replace(
                "clear: @(matches!(s.state, Slot::Empty))",
                "clear: @(matches!(s.state, Slot::Full(_)))",
            ),
            "P0312",
        ),
        (
            src.replace(
                "s: CellStorage<C, T>(asset, id, addr, 1, cell),\n    clear:",
                "s: CellStorage<C, T>(asset, id, addr, Frac::half(), cell),\n    clear:",
            ),
            "P0224",
        ),
        (
            src.replace(
                "out: CellStorage<C, T>(asset, id, addr, f, cell)",
                "out: CellStorage<C, T>(asset, id, addr, 1, cell)",
            ),
            "P0224",
        ),
    ] {
        assert_ne!(bad, src);
        let out = check(&bad);
        let msg = text(&out);
        assert!(
            !out.status.success() && !msg.contains("P0900") && msg.contains(code),
            "wanted {code} for {bad}\n{msg}"
        );
    }
}

#[test]
fn partial_values_storage_intervals_preserve_origin_and_order() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("interval.prvb", s);
        w.run(&["check", "interval.prvb", "--chapter13"])
    };
    let library = include_str!("../../../../std/mem/mem.prvb");
    let (_, interval) = library.split_once("perm RangeStake<").unwrap();
    let (body, join) = interval.split_once("logic fn join_range_stake").unwrap();
    let (join, _) = join.split_once("\n}\n").unwrap();
    let src = format!(
        r#"use std::logical::{{List, len, append, len_append}};
use std::perm::{{Charter, Asset, Deed}};
use std::partial::Slot;
use std::mem::{{Addr, CellId, Frac}};

#[derive(!Discard)]
perm RangeStake<{body}logic fn join_range_stake{join}
}}
"#
    );
    let ok = check(&src);
    assert!(ok.status.success(), "{}", text(&ok));
    // Change one of the two input deeds, keeping the justification
    // for their original combination. Address alone is insufficient.
    let right = |params: &str| {
        src.replace(
            "h: RangeStake<C, T>(asset, origin, base, mid, hi, f, region),\n    frame",
            &format!("{params},\n    frame"),
        )
    };
    for (bad, code) in [
        (src.replace("span: cut", "span: end"), "P0312"),
        (
            src.replace(
                "in_order: @(r.state === append(l.state, h.state))",
                "in_order: @(r.state === append(h.state, l.state))",
            ),
            "P0312",
        ),
        (
            src.replace("a: @(l.state === before)", "a: @(l.state === after)"),
            "P0312",
        ),
        (
            src.replace(
                "let state = append(before, after)",
                "let state = append(after, before)",
            ),
            "P0312",
        ),
        (
            right("h: RangeStake<C, T>(asset, origin, base, lo, hi, f, region)"),
            "P0312",
        ),
        (
            right("h: RangeStake<C, T>(asset, origin, base, mid, hi, Frac::half(), region)"),
            "P0312",
        ),
        (
            right("other: CellId, h: RangeStake<C, T>(asset, other, base, mid, hi, f, region)"),
            "P0312",
        ),
        (
            right("other: Addr, h: RangeStake<C, T>(asset, origin, other, mid, hi, f, region)"),
            "P0312",
        ),
        (
            src.replace("Deed<C>::join(a, b)", "Deed<C>::join(b, a)"),
            "P0312",
        ),
        (
            src.replace("Deed<C>::join(a, b)", "Deed<C>::join(a, a)"),
            "P0310",
        ),
        (
            src.replace(
                "order: @(out.state === append(l.state, h.state))",
                "order: @(out.state === append(h.state, l.state))",
            ),
            "P0312",
        ),
        ("use std::mem::RangeStake;\nfn main() {}\n".into(), "P0103"),
    ] {
        assert_ne!(bad, src);
        let out = check(&bad);
        let msg = text(&out);
        assert!(
            !out.status.success() && !msg.contains("P0900") && msg.contains(code),
            "wanted {code} for {bad}\n{msg}"
        );
    }
}

#[test]
fn partial_values_storage_commit_accounts_for_the_entire_spare_range() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("commit.prvb", s);
        w.run(&["check", "commit.prvb", "--chapter13"])
    };
    let library = include_str!("../../../../std/mem/mem.prvb");
    let (_, range) = library.split_once("perm RangeStake<").unwrap();
    let (range, _) = range.split_once("logic fn full_append").unwrap();
    let src = format!(
        r#"use std::logical::{{List, len, append, len_append, map_list, len_map}};
use std::perm::{{Charter, Asset, Deed}};
use std::partial::Slot;
use std::mem::{{Addr, CellId, Frac}};

#[derive(!Discard)]
perm RangeStake<{range}"#
    );
    let ok = check(&src);
    assert!(ok.status.success(), "{}", text(&ok));
    for (before, after, code) in [
        (
            "clear: @(vacant<T>(tail))",
            "clear: @(vacant<T>(occupied<T>(values)))",
            "P0312",
        ),
        (
            "ready: @(r.state === append(occupied<T>(values), tail))",
            "ready: @(r.state === append(tail, occupied<T>(values)))",
            "P0312",
        ),
        (
            "r: RangeStake<C, T>(asset, origin, base, lo, hi, 1, region)",
            "r: RangeStake<C, T>(asset, origin, base, lo, hi, Frac::half(), region)",
            "P0312",
        ),
        (
            "let mid = lo + len(values);",
            "let mid = lo + len(values) + 1;",
            "P0312",
        ),
        (
            "let before = occupied<T>(values);",
            "let before = tail;",
            "P0312",
        ),
        (
            "let spare = mark_vacant_range(region, h, _);",
            "let spare = mark_vacant_range(region, l, _);",
            "P0310",
        ),
        (
            "let occupied_len = full_length<T>(values);",
            "let occupied_len = len_append(tail, tail);",
            "P0312",
        ),
        (
            "exact: @(added.values === values)",
            "exact: @(added.values === append(values, values))",
            "P0312",
        ),
        (
            "empty: @(vacant<T>(storage.state))\n) -> VacantRangeStake",
            "empty: @(0 === 0)\n) -> VacantRangeStake",
            "P0312",
        ),
    ] {
        let bad = src.replace(before, after);
        assert_ne!(bad, src);
        let out = check(&bad);
        let msg = text(&out);
        if before.starts_with("let occupied_len") || before.starts_with("let before") {
            assert!(msg.contains("the proof bound to `cut`"), "{msg}");
        } else if before.starts_with("ready:") {
            assert!(msg.contains("the proof bound to `end`"), "{msg}");
        }

        assert!(
            !out.status.success() && !msg.contains("P0900") && msg.contains(code),
            "wanted {code} after changing {before} to {after}\n{msg}"
        );
    }
}

#[test]
fn partial_values_storage_spare_suffix_checks_every_outer_slot() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("suffix.prvb", s);
        w.run(&["check", "suffix.prvb", "--chapter13"])
    };
    let library = include_str!("../../../../std/mem/mem.prvb");
    let (_, body) = library.split_once("logic fn vacant<T:").unwrap();
    let (body, _) = body.split_once("\n}\n").unwrap();
    let cases = r#"
logic fn vacant_nil<T: ?Discard>() -> @(vacant<T>(List::Nil)) {
    let end = prove!(vacant<T>(List::Nil) <==> unfold!(vacant<T>(List::Nil)));
    _
}

logic fn unused<T: ?Discard>(slot: Snap<Slot<Slot<T>>>, payload: Snap<Slot<T>>,
    empty: @(matches!(slot, Slot::Empty)), nested: @(matches!(payload, Slot::Empty)))
    -> @(vacant<Slot<T>>(List::Cons(slot, List::Nil))) {
    let rest = vacant_nil<Slot<T>>();
    let step = prove!(vacant<Slot<T>>(List::Cons(slot, List::Nil)) <==>
        unfold!(vacant<Slot<T>>(List::Cons(slot, List::Nil))));
    _
}

logic fn suffix<T: ?Discard>(slot: Snap<Slot<T>>, tail: List<Snap<Slot<T>>>,
    empty: @(matches!(slot, Slot::Empty)), rest: @(vacant<T>(tail)))
    -> @(vacant<T>(List::Cons(slot, tail))) {
    let step = prove!(vacant<T>(List::Cons(slot, tail)) <==> unfold!(vacant<T>(List::Cons(slot, tail))));
    _
}
"#;
    let src = format!(
        r#"use std::logical::List;
use std::partial::Slot;
logic fn vacant<T:{body}
}}
{cases}"#
    );
    let ok = check(&src);
    assert!(ok.status.success(), "{}", text(&ok));
    for bad in [
        src.replace(
            "empty: @(matches!(slot, Slot::Empty)), nested:",
            "live: @(slot === Slot::Full(payload)), nested:",
        ),
        src.replace(", rest: @(vacant<T>(tail))", ""),
    ] {
        assert_ne!(bad, src);
        let out = check(&bad);
        let msg = text(&out);
        assert!(
            !out.status.success() && !msg.contains("P0900") && msg.contains("P0312"),
            "{msg}"
        );
    }
}

#[test]
fn partial_values_storage_reservation_holds_the_original_block_and_prefix() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("reserve.prvb", s);
        w.run(&["check", "reserve.prvb", "--chapter13"])
    };
    let library = include_str!("../../../../std/mem/mem.prvb");
    let section = |start: &str, end: &str| {
        let a = library.find(start).unwrap();
        let b = a + library[a..].find(end).unwrap();
        &library[a..b]
    };
    let range = section("perm RangeStake<", "logic fn joined_span");
    let states = section("logic fn snap_full<", "logic fn mark_live_range");
    let reserve = section("perm ReservedStake<", "logic fn commit_stake");
    let src = format!(
        r#"use std::logical::{{List, len, append, map_list, len_map}};
use std::perm::{{Charter, Asset, Deed}};
use std::partial::Slot;
use std::mem::{{Addr, CellId, Frac}};
use std::alloc::AllocId;
#[derive(!Discard)]
{range}
{states}
#[derive(!Discard)]
{reserve}"#
    );
    let ok = check(&src);
    assert!(ok.status.success(), "{}", text(&ok));
    let modified = src.replace(
        "    v: VectorStake",
        "    other: AllocId, alternate: Asset<A>, elsewhere: Addr, another: CellId,\n    v: VectorStake"
    );
    let indices = "owner, allocator, heap, origin, base, used, capacity, stride";
    for (index, replacement, field) in [
        ("owner", "other", None),
        ("allocator", "alternate", None),
        ("origin", "another", None),
        ("base", "elsewhere", None),
        ("used", "used + 1", Some("prefix")),
        ("capacity", "capacity + 1", Some("spare")),
        ("stride", "stride + 1", None),
    ] {
        let changed = indices.replace(index, replacement);
        let bad = modified.replace(
            &format!("r: ReservedStake<A, C, T>({indices},"),
            &format!("r: ReservedStake<A, C, T>({changed},"),
        );
        assert_ne!(modified, bad);
        let out = check(&bad);
        let msg = text(&out);
        assert!(
            !out.status.success()
                && msg.contains("P0224")
                && !msg.contains("P0900")
                && !msg.contains("$snapshot:"),
            "changed {index}\n{msg}"
        );
        if let Some(child) = field {
            assert!(
                msg.contains(&format!("the permission for `{child}`")),
                "{msg}"
            );
        }
    }
    let reordered = src.replace(
        "r.prefix.values === v.prefix.values",
        "r.prefix.values === append(v.prefix.values, v.prefix.values)",
    );
    let out = check(&reordered);
    assert!(
        !out.status.success() && text(&out).contains("P0312"),
        "{}",
        text(&out)
    );

    let (_, slots) = library.split_once("perm BackedPrefix<").unwrap();
    let (slots, _) = slots.split_once("logic fn restore_slots").unwrap();
    let restore = section("logic fn restore_slots", "\n}\n");
    let loan = format!("{src}\n#[derive(!Discard)]\nperm BackedPrefix<{slots}{restore}\n}}\n");
    let ok = check(&loan);
    assert!(ok.status.success(), "{}", text(&ok));
    let returned = "slots: RangeStake<C, T>(heap, origin, base, used, capacity, 1, region)\n)";
    for (bad, code) in [
        (
            loan.replace(returned, &returned.replace("base, used", "base, 0")),
            "P0224",
        ),
        (
            loan.replace(
                returned,
                &returned.replace("capacity, 1", "capacity, Frac::half()"),
            ),
            "P0224",
        ),
        (
            loan.replace(
                "r.spare.state === slots.state",
                "r.spare.state === append(slots.state, slots.state)",
            ),
            "P0312",
        ),
        (
            loan.replace(
                "used + len(slots.state) === capacity",
                "used + len(slots.state) === capacity + 1",
            ),
            "P0312",
        ),
    ] {
        assert_ne!(bad, loan);
        let out = check(&bad);
        let msg = text(&out);
        assert!(
            !out.status.success() && msg.contains(code) && !msg.contains("P0900"),
            "wanted {code}\n{msg}"
        );
    }
}

#[test]
fn partial_values_storage_named_evidence_must_come_from_the_same_child() {
    let w = Workspace::new();
    let src = include_str!("../../elab/tests/permission-interval.prvb");
    let check = |s: &str| {
        w.write("child.prvb", s);
        w.run(&["check", "child.prvb", "--chapter13"])
    };
    let ok = check(src);
    assert!(ok.status.success(), "{}", text(&ok));
    for bad in [
        src.replace(
            "let proof = out.left.right;",
            "let proof = out.right.right;",
        ),
        src.replace("let proof = p.left.right;", "let proof = p.right.right;"),
    ] {
        assert_ne!(bad, src);
        let out = check(&bad);
        let msg = text(&out);
        assert!(
            !out.status.success() && msg.contains("P0312") && !msg.contains("P0900"),
            "{msg}"
        );
    }
}

#[test]
fn partial_values_storage_exclusive_cell_conversion_preserves_the_payload() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("cell.prvb", s);
        w.run(&["check", "cell.prvb", "--chapter13"])
    };
    let library = include_str!("../../../../std/mem/mem.prvb");
    let definition = |start: &str| {
        let a = library.find(start).unwrap();
        let b = a + library[a..].find("\n}\n").unwrap();
        &library[a..b + 3]
    };
    let mut src = String::from(
        "use std::perm::{Charter, Asset, Deed};\nuse std::partial::Slot;\nuse std::mem::{Addr, CellId, Frac};\n",
    );
    for name in [
        "perm CellStorage<",
        "logic fn exchange_cell_stake<",
        "perm LiveStake<",
        "logic fn mark_live_stake<",
    ] {
        if name.starts_with("perm ") {
            src.push_str("#[derive(!Discard)]\n");
        }
        src.push_str(definition(name));
    }
    src.push_str(
        library
            .lines()
            .find(|l| l.starts_with("logic fn snap_full<"))
            .unwrap(),
    );
    src.push('\n');
    src.push_str(definition("logic fn open_slot_cell<"));
    src.push_str(definition("logic fn finish_slot_cell<"));
    let ok = check(&src);
    assert!(ok.status.success(), "{}", text(&ok));
    for (before, after, code) in [
        (
            "_full: @(s.value === snap_full<T>(value))",
            "_full: @(matches!(s.value, Slot::Empty))",
            "P0312",
        ),
        (
            "s: LiveStake<C, T>(asset, id, addr, 1, cell)",
            "s: LiveStake<C, T>(asset, id, addr, Frac::half(), cell)",
            "P0224",
        ),
        (
            "s: LiveStake<C, Slot<T>>(asset, id, addr, 1, slots)",
            "s: LiveStake<C, Slot<T>>(asset, id, addr, Frac::half(), slots)",
            "P0224",
        ),
        (
            "value: Snap<T>, _full: @(s.value === snap_full<T>(value)),",
            "value: Snap<T>,",
            "P0312",
        ),
        (
            "value: Snap<T>, _full: @(s.value === snap_full<T>(value))",
            "value: Snap<T>, other: Snap<T>, _full: @(s.value === snap_full<T>(other))",
            "P0312",
        ),
        (
            "s: LiveStake<C, Slot<T>>(asset, id, addr, 1, slots),",
            "other: CellId, s: LiveStake<C, Slot<T>>(asset, other, addr, 1, slots),",
            "P0312",
        ),
    ] {
        let bad = src.replace(before, after);
        assert_ne!(bad, src);
        let out = check(&bad);
        let msg = text(&out);
        assert!(
            !out.status.success() && !msg.contains("P0900") && msg.contains(code),
            "wanted {code} for {after}\n{msg}"
        );
    }
}

#[test]
fn partial_values_storage_projects_only_its_own_proof() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("evidence.prvb", s);
        w.run(&["check", "evidence.prvb", "--chapter13"])
    };
    let source = include_str!("../../elab/tests/borrowed-evidence.prvb");
    let out = check(source);
    assert!(out.status.success(), "{}", text(&out));
    let two = source.replace(
        "(w: &Live<T>(id, addr))",
        "(w: &Live<T>(id, addr), other: &Live<T>(id, addr))",
    );
    let siblings = source.replace(
        "(w: &Vacant<T>(id, addr))",
        "(w: &Vacant<T>(id, addr), other: &Vacant<T>(id, addr))",
    );
    for bad in [
        siblings.replace("# (w.tag)", "# (other.tag)"),
        siblings.replace(
            "read_empty(&w.storage, w.tag)",
            "read_empty(&w.storage, other.tag)",
        ),
    ] {
        let out = check(&bad);
        let msg = text(&out);
        assert!(
            !out.status.success()
                && msg.contains("P0312")
                && msg.contains("same permission")
                && !msg.contains("P0900"),
            "{bad}\n{msg}"
        );
    }
    for bad in [
        two.replace("    w.full", "    other.full"),
        two.replace("Slot::Full(w.value)", "Slot::Full(other.value)"),
        source.replace("Slot::Full(w.value)", "Slot::Empty"),
        source.replace(
            "matches!(s.state, Slot::Empty)",
            "matches!(s.state, Slot::Full(_))",
        ),
    ] {
        let out = check(&bad);
        let msg = text(&out);
        assert!(
            !out.status.success() && msg.contains("P0312") && !msg.contains("P0900"),
            "{bad}\n{msg}"
        );
    }
}

#[test]
fn partial_values_storage_wrappers_keep_the_inner_permission() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("wrapped.prvb", s);
        w.run(&["check", "wrapped.prvb", "--chapter13"])
    };
    let source = storage_charter()
        + r#"
#[derive(!Discard)]
perm Stamp<T: ?Discard>(a: Asset<Piece>) {
    slot: Snap<T>, state: Piece, authority: Deed<Piece>(a, state)
}
#[derive(!Discard)]
perm Shell<T: ?Discard>(a: Asset<Piece>) { storage: Stamp<T>(a) }
logic fn seal<T: ?Discard, a: Asset<Piece>>(s: Stamp<T>(a)) -> Shell<T>(a) {
    Shell { storage: s }
}
logic fn reveal<T: ?Discard, a: Asset<Piece>>(r: Shell<T>(a)) -> Stamp<T>(a) {
    let Shell { storage } = r;
    storage
}
logic fn relay<T: ?Discard, a: Asset<Piece>>(r: Shell<T>(a)) -> Shell<T>(a) { r }
#[derive(!Discard)]
perm Envelope<T: ?Discard>(a: Asset<Piece>) { inner: Shell<T>(a) }
logic fn pass<T: ?Discard, a: Asset<Piece>>(e: Envelope<T>(a)) -> Envelope<T>(a) {
    let Envelope { inner } = e;
    let forwarded = relay(inner);
    Envelope { inner: forwarded }
}
logic fn send<a: Asset<Piece>>(s: Envelope<u64>(a)) -> Envelope<u64>(a) { pass(s) }
"#;
    let storage = r#"use std::mem::{CellId, Addr};
use std::partial::Slot;
#[derive(!Discard)]
perm Storage<T: ?Discard>(id: CellId, addr: Addr) { value: Snap<Slot<T>> }
#[derive(!Discard)]
perm Wrapper<T: ?Discard>(id: CellId, addr: Addr) { storage: Storage<T>(id, addr) }
logic fn wrap<T: ?Discard, id: CellId, addr: Addr>(s: Storage<T>(id,addr)) -> Wrapper<T>(id,addr) {
    Wrapper { storage: s }
}
logic fn unwrap<T: ?Discard, id: CellId, addr: Addr>(s: Wrapper<T>(id,addr)) -> Storage<T>(id,addr) {
    let Wrapper { storage } = s;
    storage
}
"#;
    let recovery = format!(
        "{storage}{}",
        r#"
logic fn recover<T: ?Discard, id: CellId, addr: Addr>(
    s: Wrapper<T>(id,addr), other: &Wrapper<T>(id,addr)
) -> (p: Storage<T>(id,addr), saved: @(snap!(p) === snap!(s.storage))) {
    let Wrapper { storage } = s;
    (storage, _)
}
"#
    );
    for good in [source.as_str(), storage, &recovery] {
        let out = check(good);
        assert!(out.status.success(), "{good}\n{}", text(&out));
    }
    for (bad, code) in [
        (
            recovery.replace("snap!(s.storage)", "snap!(other.storage)"),
            "P0312",
        ),
        (
            source
                .replace(
                    "fn seal<T: ?Discard,",
                    "fn seal<T: ?Discard, b: Asset<Piece>,",
                )
                .replacen("-> Shell<T>(a)", "-> Shell<T>(b)", 1),
            "P0224",
        ),
        (
            source.replace(
                "let Shell { storage } = r;",
                "let Shell { storage } = r; let Shell { storage: spare } = r;",
            ),
            "P0310",
        ),
        (
            source.replace("-> Envelope<u64>(a)", "-> Envelope<usize>(a)"),
            "P0200",
        ),
        (
            storage
                .replace("fn wrap<T: ?Discard,", "fn wrap<T: ?Discard, j: CellId,")
                .replace("-> Wrapper<T>(id,addr)", "-> Wrapper<T>(j,addr)"),
            "P0224",
        ),
    ] {
        let out = check(&bad);
        assert!(
            !out.status.success() && text(&out).contains(code),
            "{code}\n{}",
            text(&out)
        );
    }
}

#[test]
fn partial_values_storage_rewrite_keeps_the_bound_on_the_same_index() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("bounds.prvb", s);
        w.run(&["check", "bounds.prvb", "--chapter13"])
    };
    let src = r#"use std::logical::{List, get_at, len};
logic fn head<T>(x: T, xs: List<T>, h: @(0 < len(List::Cons(x, xs))))
    -> @(get_at(List::Cons(x, xs), 0, h) === x) { _ }

logic fn first<T>(x: T, xs: List<T>, i: Nat, h: @(i === 0))
    -> @(forall |p: @(i < len(List::Cons(x, xs)))| get_at(List::Cons(x, xs), i, p) === x) {
    rewrite i => 0 using h;
    |p: @(i < len(List::Cons(x, xs)))| { _ }
}
"#;
    for good in [
        src.to_owned(),
        src.replace(
            "|p: @(i < len(List::Cons(x, xs)))| { _ }",
            "|p| head(x, xs, p)",
        ),
    ] {
        let out = check(&good);
        assert!(out.status.success(), "{good}\n{}", text(&out));
    }
    let wrong = src.replace("i === 0", "i === 1");
    for bad in [
        wrong.replace("rewrite i => 0 using h", "rewrite i => 0"),
        wrong.replace("i => 0", "i => 1"),
    ] {
        let out = check(&bad);
        assert!(
            !out.status.success() && text(&out).contains("P0312"),
            "{bad}\n{}",
            text(&out)
        );
    }
}

#[test]
fn partial_values_storage_closure_checks_bounds_inside_the_goal() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("closure.prvb", s);
        w.run(&["check", "closure.prvb", "--chapter13"])
    };
    let src = r#"fn identity<T: ?Discard>(a: &[T]) {
    let same: @(forall |i: Nat| i < a.len() ==> snap!(a[i]) === snap!(a[i])) =
        |i: Nat, h: @(i < a.len())| {
            let current = prove!(snap!(a[i]) === snap!(a[i]));
            _
        };
}
"#;
    success(check(src));
    // Reflexivity does not excuse either out-of-bounds subscript.
    // A bound for a second slice also cannot prove equal contents.
    for bad in [
        src.replace("i < a.len()", "i <= a.len()"),
        src.replace(
            "(a: &[T])",
            "(a: &[T], b: &[T]) needs(@(a.len() === b.len()))",
        )
        .replace("=== snap!(a", "=== snap!(b"),
    ] {
        let out = check(&bad);
        assert!(
            !out.status.success() && text(&out).contains("P0312"),
            "{bad}\n{}",
            text(&out)
        );
    }
}

#[test]
fn partial_values_storage_proofs_retain_the_goal_in_both_if_branches() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("choice.prvb", s);
        w.run(&["check", "choice.prvb", "--chapter13"])
    };
    let src = r#"logic fn pick(n: Nat, x: Nat, y: Nat) -> Nat {
    if n === 0 { x } else { y }
}

logic fn selected(n: Nat, x: Nat, y: Nat) -> @(pick(n, x, y) === x || pick(n, x, y) === y) {
    let definition = prove!(pick(n, x, y) === unfold!(pick(n, x, y)));
    if n === 0 { _ } else { _ }
}
logic fn nonnegative(n: Nat) -> @(0 <= n) {
    if n === 0 { _ } else {
        let positive = prove(0 < n);
        _
    }
}
"#;
    let out = check(src);
    assert!(out.status.success(), "{}", text(&out));
    for wrong in ["n === 0", "0 < n"] {
        let out = check(&src.replace("0 <= n", wrong));
        assert!(
            !out.status.success() && text(&out).contains("P0312"),
            "{}",
            text(&out)
        );
    }
}

#[test]
fn partial_values_storage_empty_intervals_keep_both_endpoints() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("interval.prvb", s);
        w.run(&["check", "interval.prvb", "--chapter13"])
    };
    let src = r#"use std::mem::{Ptr, UninitRange};
fn carry<T: ?Discard>(p: Ptr<T>, lo: usize, hi: usize)
    needs(UninitRange<T>(p.addr, lo, hi))
    gives(UninitRange<T>(p.addr, lo, hi)) {}
fn relay(p: Ptr<u32>)
    needs(UninitRange<u32>(p.addr, 1, 3))
    gives(UninitRange<u32>(p.addr, 1, 3)) { carry<u32>(p, 1, 3); }
"#;
    for good in [
        src.to_owned(),
        src.replace(
            "carry<u32>(p, 1, 3);",
            "let start: usize = 1; let x = start; let y: usize = 3; carry<u32>(p, x, y);",
        ),
        src.replace("1, 3", "1, 1"),
        src.replace(
            "relay(p: Ptr<u32>)",
            "relay(p: Ptr<u32>, x: usize, y: usize)",
        )
        .replace("1, 3", "x, y"),
    ] {
        let out = check(&good);
        assert!(out.status.success(), "{good}\n{}", text(&out));
    }
    for bad in [
        src.replace(
            "carry<u32>(p, 1, 3);",
            "let x: usize = 2; let y: usize = 4; carry<u32>(p, x, y);",
        ),
        src.replace("carry<u32>(p, 1, 3)", "carry<u32>(p, 2, 4)"),
        src.replace("carry<u32>(p, 1, 3)", "carry<u32>(p, 1, 4)"),
        src.replace("relay(p:", "relay(q: Ptr<u32>, p:")
            .replace("carry<u32>(p,", "carry<u32>(q,"),
    ] {
        let out = check(&bad);
        assert!(
            !out.status.success() && text(&out).contains("P0224"),
            "{bad}\n{}",
            text(&out)
        );
    }
}

#[test]
fn partial_values_storage_owner_keeps_the_permission_with_the_pointer() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("owner.prvb", s);
        w.run(&["check", "owner.prvb", "--chapter13"])
    };
    let owner = r#"use std::mem::{Ptr, Uninit};
#[derive(!Discard)]
struct Owner<T: ?Discard> { ptr: Ptr<T>, empty: Uninit<T>(ptr.addr) }
fn wrap<T: ?Discard>(p: Ptr<T>, s: Uninit<T>(p.addr)) -> Owner<T> {
    Owner { empty: s, ptr: p }
}
fn relay<T: ?Discard>(v: Owner<T>) -> Owner<T> {
    let Owner { ptr: q, empty: c } = v;
    wrap<T>(q, c)
}
"#;
    success(check(owner));
    let implicit = r#"fn claim(p: Ptr<u32>) -> Owner<u32> needs(cell: Uninit<u32>(p.addr)) {
    Owner { ptr: p, empty: cell }
}"#;
    success(check(&format!("{owner}{implicit}")));
    let loans = r#"fn see(p: Ptr<u32>, c: &Uninit<u32>(p.addr)) {}
fn edit(p: Ptr<u32>, c: &mut Uninit<u32>(p.addr)) {}
fn use_owner(v: &mut Owner<u32>) {
    see(v.ptr, &v.empty);
    edit(v.ptr, &mut v.empty);
    see(v.ptr, &v.empty);
}"#;
    success(check(&format!("{owner}{loans}")));
    for (bad, expected) in [
        (
            r#"fn change(v: &mut Owner<u32>, q: Ptr<u32>) { v.ptr = q; }"#,
            "P0313",
        ),
        (
            r#"fn see(p: Ptr<u32>, c: &Uninit<u32>(p.addr)) {}
fn wrong(v: &Owner<u32>, q: Ptr<u32>) { see(q, &v.empty); }"#,
            "P0224",
        ),
        (
            r#"fn conflict(p: Ptr<u32>, c: &mut Uninit<u32>(p.addr), d: &Uninit<u32>(p.addr)) {}
fn overlap(v: &mut Owner<u32>) { conflict(v.ptr, &mut v.empty, &v.empty); }"#,
            "P0307",
        ),
        (
            r#"fn twice(p: Ptr<u32>, s: Uninit<u32>(p.addr)) -> (Owner<u32>, Owner<u32>) {
    let a = Owner { ptr: p, empty: s };
    let b = Owner { ptr: p, empty: s };
    (a, b)
}"#,
            "P0310",
        ),
        (
            r#"fn steal(p: Ptr<u32>, s: &Uninit<u32>(p.addr)) -> Owner<u32> {
    Owner { ptr: p, empty: s }
}"#,
            "P0224",
        ),
        (
            r#"fn swap(p: Ptr<u32>, q: Ptr<u32>, s: Uninit<u32>(p.addr)) -> Owner<u32>
    needs(@(p.addr === q.addr)) {
    Owner { ptr: q, empty: s }
}"#,
            "P0224",
        ),
        (
            r#"fn replace(v: Owner<u32>, q: Ptr<u32>) -> Owner<u32> {
    let Owner { ptr: p, empty: c } = v;
    Owner { ptr: q, empty: c }
}"#,
            "P0224",
        ),
        (
            r#"fn again(v: Owner<u32>) -> (Owner<u32>, Owner<u32>) {
    let Owner { ptr, empty } = v;
    (Owner { ptr, empty }, Owner { ptr, empty })
}"#,
            "P0310",
        ),
    ] {
        let out = check(&format!("{owner}{bad}"));
        let why = text(&out);
        assert!(
            !out.status.success() && why.contains(expected) && !why.contains("P09"),
            "{bad}\n{why}"
        );
    }
}

#[test]
fn partial_values_storage_proofs_follow_their_owners_and_fields() {
    let w = Workspace::new();
    let owner = r#"#[derive(!Discard)]
perm Claim<T: ?Discard>(row: Nat) { saved: Nat, data: Snap<T>, check: @(saved === row) }
#[derive(!Discard)]
struct Header<T: ?Discard> { n: u32, first: Claim<T>(n), m: u32, second: Claim<T>(m) }
"#;
    let check = |body: &str| {
        w.write("proof.prvb", format!("{owner}{body}"));
        w.run(&["check", "proof.prvb", "--chapter13"])
    };
    success(check(
        r#"fn same<T: ?Discard>(h: &Header<T>)
    gives(@(h.first.saved === h.n), @(h.second.saved === h.m), @(snap!(h) === snap!(h))) {
    let proof = h.first.check;
}
fn specialized(h: &Header<u32>) gives(@(h.second.saved === h.m)) {}"#,
    ));
    for other in ["h.m", "another.n"] {
        let out = check(&format!(
            "fn wrong(h: &Header<u32>, another: &Header<u32>) gives(@(h.first.saved === {other})) {{}}"
        ));
        let why = text(&out);
        assert!(
            !out.status.success() && why.contains("P0312") && !why.contains("P09"),
            "{why}"
        );
    }
}

#[test]
fn partial_values_storage_cell_permissions_preserve_identity_and_privacy() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("cell.prvb", s);
        w.run(&["check", "cell.prvb", "--chapter13"])
    };
    let out = check(
        r#"use std::mem::{Ptr, Uninit, PointsTo, Frac};
fn carry<T: ?Discard>(p: Ptr<T>) needs(Uninit<T>(p.addr)) gives(Uninit<T>(p.addr)) {}
fn relay(p: Ptr<u32>) needs(Uninit<u32>(p.addr)) gives(Uninit<u32>(p.addr)) { carry<u32>(p); }
logic fn observe<T: ?Discard, f: Frac>(p: Ptr<T>, c: &PointsTo<T>(p.addr, f)) -> Snap<T> { c.value }
"#,
    );
    assert!(out.status.success(), "{}", text(&out));

    // Even if two addresses are equal, their logical cells can differ.
    for (source, code) in [
        (
            r#"use std::mem::{Ptr, Uninit};
fn switch(p: Ptr<u32>, q: Ptr<u32>) needs(s: Uninit<u32>(p.addr), @(p.addr === q.addr))
    gives(Uninit<u32>(q.addr)) {}
"#,
            "P0224",
        ),
        (
            r#"use std::mem::{Ptr, Uninit};
fn duplicate(p: Ptr<u32>) needs(Uninit<u32>(p.addr))
    gives(Uninit<u32>(p.addr), Uninit<u32>(p.addr)) {}
"#,
            "P0224",
        ),
        (
            r#"use std::mem::{Ptr, PointsTo};
logic fn lose(p: Ptr<u32>, cell: PointsTo<u32>(p.addr, 1)) {}
"#,
            "P0311",
        ),
        (
            r#"use std::mem::{Ptr, PointsTo};
logic fn expose(p: Ptr<u32>, cell: PointsTo<u32>(p.addr, 1)) -> PointsTo<u32>(p.addr, 1) {
    let PointsTo {value, storage, full} = cell;
    PointsTo {value, storage, full}
}
"#,
            "P0204",
        ),
        (
            r#"use std::mem::{Ptr, PointsTo};
logic fn swap(p: Ptr<u32>, q: Ptr<u32>, cell: PointsTo<u32>(p.addr, 1)) -> PointsTo<u32>(q.addr, 1) {
    cell
}
"#,
            "P0224",
        ),
    ] {
        let out = check(source);
        assert!(
            !out.status.success() && text(&out).contains(code),
            "{source}\n{}",
            text(&out)
        );
    }
}

#[test]
fn partial_values_storage_generic_pointer_in_logic_and_permission_steps() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("address.prvb", s);
        w.run(&["check", "address.prvb", "--chapter13"])
    };
    let proof = r#"use std::mem::{Ptr, Addr};
logic fn address<T: ?Discard>(p: Ptr<T>) -> Addr { p.addr }
fn copy(p: Ptr<u32>) -> (q: Ptr<u32>)
   gives(@(address<u32>(p) === address<u32>(q)))
{ p }
"#;
    let steps = r#"use std::mem::{Ptr, Addr};
#[derive(!Discard)]
perm Receipt(index: Addr) { held: Nat }
logic fn step<T: ?Discard>(p: Ptr<T>, r: Receipt(p.addr)) -> Receipt(p.addr) { r }
logic fn relay(p: Ptr<u32>, r: Receipt(p.addr)) -> Receipt(p.addr) {
    step(p, r)
}
"#;
    for good in [
        proof.to_owned(),
        proof
            .replace("fn copy(", "fn copy<U: ?Discard>(")
            .replace("u32", "U"),
        proof
            .replace("Ptr<T>", "Ptr<(T, bool)>")
            .replace("Ptr<u32>", "Ptr<(u32, bool)>"),
        steps.to_owned(),
        steps
            .replace("fn relay(", "fn relay<U: ?Discard>(")
            .replace("u32", "U"),
    ] {
        let out = check(&good);
        assert!(out.status.success(), "{good}\n{}", text(&out));
    }
    for (bad, code) in [
        (
            steps
                .replace("fn relay(", "fn relay(q: Ptr<u32>, ")
                .replace("step(p, r)", "step(q, r)"),
            "P0224",
        ),
        (
            proof
                .replace("fn copy(", "fn copy(other: Ptr<u32>, ")
                .replace("{ p }", "{ other }"),
            "P0312",
        ),
    ] {
        let out = check(&bad);
        assert!(
            !out.status.success() && text(&out).contains(code),
            "{bad}\n{}",
            text(&out)
        );
    }
}

#[test]
fn partial_values_storage_cannot_hide_a_linear_field_in_a_discardable_wrapper() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("ticket.prvb", s);
        w.run(&["check", "ticket.prvb", "--chapter13"])
    };
    let good = r#"#[derive(!Discard)]
perm Ticket() { value: Nat }
#[derive(!Discard)]
perm Boxed() { held: Ticket }
logic fn pass(t: Boxed) -> Boxed { t }
"#;
    for ok in [good.to_owned(), good.replace("#[derive(!Discard)]\n", "")] {
        let out = check(&ok);
        assert!(out.status.success(), "{ok}\n{}", text(&out));
    }
    let weak = good.replace("#[derive(!Discard)]\nperm Boxed", "perm Boxed");
    for bad in [
        weak.split("logic fn").next().unwrap().to_owned(),
        weak + "logic fn seal(t: Ticket) -> Boxed { Boxed { held: t } }\nfn lose(_b: Boxed) {}",
    ] {
        let out = check(&bad);
        let why = text(&out);
        assert!(
            !out.status.success()
                && why.contains("P0216")
                && why.contains("`Boxed` holds the linear permission `held`")
                && why.contains("add `#[derive(!Discard)]` to `Boxed`")
                && !why.contains("P0900"),
            "{bad}\n{why}"
        );
    }
}

#[test]
fn partial_values_storage_proofs_follow_the_owned_state() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("proof.prvb", s);
        w.run(&["check", "proof.prvb", "--chapter13"])
    };
    let source = r#"#[derive(!Discard)]
perm Storage(i: Nat) { value: Nat }
#[derive(!Discard)]
perm Live(i: Nat) { val: Nat, storage: Storage(i), full: @(storage.value === val) }
logic fn certify(s: Storage(2), h: @(s.value === 1)) -> Live(2) {
    Live { val: 1, storage: s, full: h }
}
logic fn same(live: Live(2)) -> Live(2) {
    let Live { full: evidence, storage: held, val: state } = live;
    Live { val: state, storage: held, full: evidence }
}
logic fn expose(live: Live(2)) -> (s: Storage(2), h: @(s.value === live.val)) {
    let Live { storage, full, val } = live;
    (storage, full)
}
logic fn again(l: Live(2)) -> Live(2) {
    let a = l;
    let saved = a.val;
    let (storage, full) = expose(a);
    Live { val: saved, storage: storage, full: full }
}
"#;
    for good in [source.to_owned(), source.replace("full: h", "full: _")] {
        let out = check(&good);
        assert!(out.status.success(), "{good}\n{}", text(&out));
    }
    for (bad, why) in [
        (source.replace("val: 1,", "val: 0,"), "proof for `full`"),
        (source.replace("val: state,", "val: 1,"), "proof for `full`"),
        (source.replace("val: saved,", "val: 2,"), "proof for `full`"),
        (source.replace("=== live.val", "=== 0"), "promised result"),
        (
            source
                .replace("full: h", "full: _")
                .replace(", h: @(s.value === 1)", ""),
            "no fact in scope",
        ),
    ] {
        let out = check(&bad);
        let msg = text(&out);
        assert!(
            !out.status.success()
                && msg.contains("P0312")
                && msg.contains(why)
                && !msg.contains("P0900")
                && !msg.contains("::new")
                && !msg.contains("::open"),
            "{bad}\n{msg}"
        );
    }
}

#[test]
fn partial_values_storage_proof_distinguishes_empty_and_full_slots() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("tag.prvb", s);
        w.run(&["check", "tag.prvb", "--chapter13"])
    };
    let source = r#"use std::partial::Slot;
#[derive(!Discard)]
perm Storage<T: ?Discard>(id: Nat) { value: Snap<Slot<T>> }
#[derive(!Discard)]
perm Wrapped<T: ?Discard>(id: Nat) {
    storage: Storage<T>(id),
    tag: @(matches!(storage.value, Slot::Empty))
}
logic fn wrap<T: ?Discard, id: Nat>(s: Storage<T>(id), h: @(matches!(s.value, Slot::Empty))) -> Wrapped<T>(id) {
    Wrapped { storage: s, tag: h }
}
logic fn relay<T: ?Discard, id: Nat>(v: Wrapped<T>(id)) -> Wrapped<T>(id) {
    let Wrapped { storage, tag } = v;
    Wrapped { storage: storage, tag: tag }
}
"#;
    for good in [
        source.to_owned(),
        source.replace("Slot::Empty", "Slot::Full(_)"),
    ] {
        let out = check(&good);
        assert!(out.status.success(), "{good}\n{}", text(&out));
    }
    for bad in [
        source.replace("s.value, Slot::Empty", "s.value, Slot::Full(_)"),
        source.replace("storage.value, Slot::Empty", "storage.value, Slot::Full(_)"),
    ] {
        let out = check(&bad);
        let msg = text(&out);
        assert!(
            !out.status.success()
                && msg.contains("P0312")
                && msg.contains("proof for `tag`")
                && msg.contains("Wrapped { storage: s, tag: h }")
                && !msg.contains("P0900"),
            "{bad}\n{msg}"
        );
    }
}

#[test]
fn partial_values_storage_proof_checks_exact_slot_payloads() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("cell.prvb", s);
        w.run(&["check", "cell.prvb", "--chapter13"])
    };
    let source = r#"use std::partial::Slot;
use std::mem::{CellId, Addr};
#[derive(!Discard)]
perm Storage<T: ?Discard>(id: CellId, a: Addr) { state: Snap<Slot<T>> }
#[derive(!Discard)]
perm Live<T: ?Discard>(id: CellId, a: Addr) {
    value: Snap<T>,
    storage: Storage<T>(id, a),
    full: @(storage.state === Slot::Full(value))
}
logic fn wrap<T: ?Discard, id: CellId, a: Addr>(s: Storage<T>(id, a), v: Snap<T>, h: @(s.state === Slot::Full(v))) -> Live<T>(id, a) {
    Live { value: v, storage: s, full: h }
}
logic fn unwrap<T: ?Discard, id: CellId, a: Addr>(l: Live<T>(id, a))
  -> (s: Storage<T>(id, a), h: @(s.state === Slot::Full(l.value))) {
    let Live { value, storage, full } = l;
    (storage, full)
}
"#;
    let out = check(source);
    assert!(out.status.success(), "{}", text(&out));
    for bad in [
        source.replace(
            "h: @(s.state === Slot::Full(v))",
            "h: @(matches!(s.state, Slot::Full(_)))",
        ),
        source
            .replace(" v: Snap<T>, h:", " v: Snap<T>, other: Snap<T>, h:")
            .replace("value: v, storage", "value: other, storage"),
        source.replace("Slot::Full(l.value)", "Slot::Empty"),
    ] {
        let out = check(&bad);
        let msg = text(&out);
        assert!(
            !out.status.success()
                && msg.contains("P0312")
                && !msg.contains("P0900")
                && !msg.contains("::new")
                && !msg.contains("::open"),
            "{bad}\n{msg}"
        );
    }
}

#[test]
fn partial_values_memory_shares_are_exact_checked_indices() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("shares.prvb", s);
        w.run(&["check", "shares.prvb", "--chapter13"])
    };
    let source = r#"use std::mem::Frac;
#[derive(!Discard)]
perm Right(f: Frac) { state: Nat }
logic fn full(x: Right(1)) -> Right(1) { x }
logic fn read(x: Right(Frac::half())) -> Right(Frac::half()) { x }
"#;
    let out = check(source);
    assert!(out.status.success(), "{}", text(&out));
    let reject = |bad: &str, code: &str| {
        let out = check(bad);
        let msg = text(&out);
        assert!(
            !out.status.success() && msg.contains(code) && !msg.contains("P09"),
            "{bad}\n{msg}"
        );
    };
    for bad in [
        source.replace("-> Right(Frac::half())", "-> Right(1)"),
        source.replace("-> Right(1)", "-> Right(Frac::half())"),
    ] {
        reject(&bad, "P0224");
    }
    for value in ["0", "2", "-1", "1u32"] {
        reject(
            &source.replace("Right(1)", &format!("Right({value})")),
            "P0200",
        );
    }
    reject(
        &source.replace("Frac::half()", "Frac { numerator: 1, denominator: 2 }"),
        "P0204",
    );
    reject(
        r#"#[derive(Logical, Copy)]
struct Frac { n: Nat }
#[derive(!Discard)]
perm Right(f: Frac) { state: Nat }
logic fn own(x: Right(1)) -> Right(1) { x }
"#,
        "P0200",
    );
}

#[test]
fn partial_values_storage_agreement_requires_the_actual_borrowed_pair() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("agreement.prvb", s);
        w.run(&["check", "agreement.prvb", "--chapter13"])
    };
    let source = r#"use std::perm::Fungible;
#[derive(!Discard)]
pub perm Seat(row: Nat) { fixed: @(true) }
impl<row: Nat> Fungible for Seat(row) {
    logic fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ }
}
"#;
    let out = check(source);
    assert!(out.status.success(), "{}", text(&out));
    for bad in [
        source.replace("snap!(b)", "snap!(a)"),
        source.replace("snap!(a) === snap!(b)", "true"),
        source.replace("&Self", "&Seat(0)"),
        source.replace("fixed: @(true)", "stored: Nat"),
    ] {
        let out = check(&bad);
        let msg = text(&out);
        assert!(
            !out.status.success() && msg.contains("P0312") && !msg.contains("P09"),
            "{bad}\n{msg}"
        );
    }
}

#[test]
fn partial_values_storage_borrows_only_a_matching_agreed_record() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("borrow.prvb", s);
        w.run(&["check", "borrow.prvb", "--chapter13"])
    };
    let ticket = r#"use std::perm::Fungible;
use std::mem::{Ptr, Addr};
#[derive(!Discard)]
pub perm Ticket<T: ?Discard>(at: Addr) { fixed: @(true) }
"#;
    let law = r#"impl<T: ?Discard, at: Addr> Fungible for Ticket<T>(at) {
    logic fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ }
}
"#;
    let client = r#"fn inspect<T: ?Discard>(p: Ptr<T>) needs(&Ticket<T>(p.addr)) {}
fn relay(x: Ptr<u32>, y: Ptr<u32>)
    needs(first: &Ticket<u32>(x.addr), second: &Ticket<u32>(y.addr))
{ inspect(x); }
"#;
    let good = format!("{ticket}{law}{client}");
    let out = check(&good);
    assert!(out.status.success(), "{}", text(&out));
    for (bad, expected) in [
        (format!("{ticket}{client}"), "P0224"),
        (
            good.replace("Ticket<u32>(x.addr)", "Ticket<u64>(x.addr)"),
            "P0224",
        ),
        (
            good.replace("Ticket<u32>(x.addr)", "Ticket<u32>(y.addr)"),
            "P0224",
        ),
        (good.replace("fixed: @(true)", "state: Nat"), "P0312"),
    ] {
        let out = check(&bad);
        let msg = text(&out);
        assert!(
            !out.status.success() && msg.contains(expected) && !msg.contains("P09"),
            "{bad}\n{msg}"
        );
    }
}

#[test]
fn partial_values_storage_fixes_the_share_before_search() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("fraction.prvb", s);
        w.run(&["check", "fraction.prvb", "--chapter13"])
    };
    let source = r#"use std::perm::Fungible;
use std::mem::Frac;
#[derive(!Discard)]
pub perm Share(f: Frac) { fixed: @(true) }
impl<f: Frac> Fungible for Share(f) {
    logic fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ }
}
fn inspect<f: Frac>() needs(&Share(f)) {}
fn relay() needs(&Share(1)) { inspect<1>(); }
fn half() needs(&Share(Frac::half())) { inspect<{Frac::half()}>(); }
fn forward<q: Frac>() needs(&Share(q)) { inspect<q>(); }
"#;
    let out = check(source);
    assert!(out.status.success(), "{}", text(&out));
    for (bad, expected) in [
        (
            source.replace("inspect<1>", "inspect"),
            "write the generic argument f",
        ),
        (source.replace("&Share(1)", "&Share(Frac::half())"), "P0224"),
        (source.replace("inspect<1>", "inspect<2>"), "P0200"),
    ] {
        let out = check(&bad);
        let msg = text(&out);
        assert!(
            !out.status.success() && msg.contains(expected) && !msg.contains("P09"),
            "{bad}\n{msg}"
        );
    }
}

#[test]
fn partial_values_storage_conserves_indexed_ownership_across_control_flow() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("transfer.prvb", s);
        w.run(&["check", "transfer.prvb", "--chapter13"])
    };
    let source = r#"use std::perm::Fungible;
use std::mem::{Ptr, Addr};
#[derive(!Discard)]
pub perm Ticket<T: ?Discard>(at: Addr) { fixed: @(true) }
impl<T: ?Discard, at: Addr> Fungible for Ticket<T>(at) {
    logic fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ }
}
logic fn transfer(a: Addr) needs(Ticket<u32>(a)) gives(Ticket<u32>(a)) {}
logic fn forward(at: Addr) needs(Ticket<u32>(at)) gives(Ticket<u32>(at)) {
    transfer(at);
    transfer(at);
}
fn pass<T: ?Discard>(p: Ptr<T>) needs(Ticket<T>(p.addr)) gives(Ticket<T>(p.addr)) {}
fn relay(x: Ptr<u32>, y: Ptr<u32>, flag: bool)
    needs(first: Ticket<u32>(x.addr), second: Ticket<u32>(y.addr))
    gives(Ticket<u32>(x.addr), Ticket<u32>(y.addr))
{
    if flag { pass(x); } else { pass(y); }
    while flag { pass(x); }
    loop {
        pass(y);
        if flag { continue; }
        break;
    }
}
"#;
    let out = check(source);
    assert!(out.status.success(), "{}", text(&out));
    for bad in [
        source
            .replace("transfer(at);", "transfer(at); transfer(at);")
            .replace("needs(Ticket<u32>(at))", "needs(&Ticket<u32>(at))"),
        source.replace("first: Ticket", "first: &Ticket"),
        source.replace("gives(Ticket<u32>(x.addr)", "gives(Ticket<u32>(y.addr)"),
        source.replace("second: Ticket<u32>", "second: Ticket<u64>"),
        source.replace(
            "needs(Ticket<T>(p.addr))",
            "needs(&Ticket<T>(p.addr), Ticket<T>(p.addr))",
        ),
    ] {
        let out = check(&bad);
        let msg = text(&out);
        assert!(
            !out.status.success() && msg.contains("P0224") && !msg.contains("P09"),
            "{bad}\n{msg}"
        );
    }
}

#[test]
fn partial_values_storage_explicit_arguments_fix_indices_and_named_outputs() {
    let w = Workspace::new();
    let check = |s: &str| {
        w.write("tickets.prvb", s);
        w.run(&["check", "tickets.prvb", "--chapter13"])
    };
    let source = r#"use std::perm::Fungible;
#[derive(!Discard)]
pub perm Ticket(row: Nat) { fixed: @(true) }
impl<row: Nat> Fungible for Ticket(row) {
    logic fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ }
}
fn forward() -> u32 needs(Ticket(1), Ticket(2)) gives(left: Ticket(1), right: Ticket(2)) { 7u32 }
fn inspect<r: Nat>() needs(at: &Ticket(r)) {}
fn relay() -> u32 needs(Ticket(1), Ticket(2)) gives(Ticket(1), Ticket(2)) {
    let n # {right: kept} = forward();
    inspect() # {at: &kept};
    inspect<2>() # (&kept);
    n
}
"#;
    for good in [
        source.to_owned(),
        source.replace("{right: kept}", "(_, kept)"),
    ] {
        let out = check(&good);
        assert!(out.status.success(), "{good}\n{}", text(&out));
    }
    for bad in [
        source.replace("{right: kept}", "{left: kept}"),
        source.replace("{right: kept}", "(kept, _)"),
        source.replace("inspect<2>", "inspect<1>"),
    ] {
        let out = check(&bad);
        let msg = text(&out);
        assert!(
            !out.status.success() && msg.contains("P0224") && !msg.contains("P09"),
            "{bad}\n{msg}"
        );
    }
}

#[test]
fn partial_values_storage_erases_steps_among_runtime_statements() {
    let w = Workspace::new();
    let source = include_str!("../../../../perf/partial/steps.prvb");
    let executable = format!("{source}\nfn main() -> u32 {{ erased_step(5) }}\n");
    w.write("steps.prvb", executable);
    for backend in ["llvm", "cranelift", "c"] {
        success(w.run(&[
            "build",
            "steps.prvb",
            "--chapter13",
            "--profile",
            "release",
            "--backend",
            backend,
            "-o",
            "steps",
        ]));
        assert_eq!(
            Command::new(w.0.join("steps")).status().unwrap().code(),
            Some(12),
            "{backend}"
        );
    }
    w.write(
        "steps.prvb",
        source.replace("settle(1, fresh)", "settle(1, r)"),
    );
    let out = w.run(&["check", "steps.prvb", "--chapter13"]);
    assert!(
        !out.status.success() && text(&out).contains("P0310"),
        "{}",
        text(&out)
    );
}

#[test]
fn partial_values_storage_borrowed_deeds_keep_their_parent() {
    let w = Workspace::new();
    let source = format!(
        "{}\n{}",
        storage_charter(),
        include_str!("../../elab/tests/borrowed-storage.prvb")
    );
    let check = |program: &str| {
        w.write("stamp.prvb", program);
        w.run(&["check", "stamp.prvb", "--chapter13"])
    };
    success(check(&source));
    let moved = source.replace(
        "    authority\n}",
        "    let _late = Deed<Piece>::validate(&s.authority);\n    authority\n}",
    );
    let out = check(&moved);
    let why = text(&out);
    assert!(
        !out.status.success()
            && why.contains("P0310")
            && why.contains("already been moved")
            && !why.contains("P09"),
        "{why}"
    );
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn partial_values_storage_slot_borrows_the_cell_address() {
    use proverb_core::chapter13 as c;
    use proverb_elab::{from_source, from_typed};
    use proverb_erase::chapter13::{Checked13, Specialization, erase_with};
    use proverb_resolve::PackageSource;
    // Compile clients in the memory module, where the sealed names are
    // visible. The harness supplies the storage after checking and
    // erasure. No source operation manufactures a heap permission.
    let mut packages = proverb_resolve::with_std(PackageSource::from_example("fn test() {}"));
    let mem = packages
        .iter_mut()
        .find(|p| p.standard)
        .unwrap()
        .files
        .iter_mut()
        .find(|(_, t)| t.contains("mem.heap_deed"))
        .unwrap();
    mem.1.push_str(
        r#"

#[derive(!Discard)]
struct HeldCell<T: ?Discard> {
    ptr: Ptr<T>,
    authority: PointsTo<T>(ptr.addr, 1)
}

fn probe_cycle<T: ?Discard>(p: Ptr<T>, value: T)
    -> (out: T)
    needs(s: Uninit<T>(p.addr))
    gives(Uninit<T>(p.addr), @(snap!(out) === snap!(value))) {
    let (mut storage, clear) = unpack_empty(s);
    let saved = snap!(value);
    write_slot<T>(p, value, &mut storage);
    let (filled, proof) = pack_full(storage, saved, _);
    let cell = HeldCell { ptr: p, authority: filled };
    let HeldCell { ptr: q, authority: live } = cell;
    take_owned<T>(q, live)
}

fn cycle_number(p: Ptr<u32>, value: u32) -> (out: u32)
    needs(Uninit<u32>(p.addr))
    gives(Uninit<u32>(p.addr), @(snap!(out) === snap!(value)))
{ probe_cycle<u32>(p, value) }

fn store_number(p: Ptr<u32>, v: u32, s: &mut Storage<u32>(p.addr, 1))
    needs(@(matches!(s.state, Slot::Empty)))
{ write_slot<u32>(p, v, &mut s); }

fn load_number<f: Frac>(p: Ptr<u32>, s: &Storage<u32>(p.addr, f)) -> u32
    needs(@(matches!(s.state, Slot::Full(_))))
{ read_slot<u32, f>(p, &s) }

fn edit_number(p: Ptr<u32>, v: u32, s: &mut Storage<u32>(p.addr, 1))
    needs(@(matches!(s.state, Slot::Full(_))))
    gives(@(final!(s).state === Slot::Full(snap!(v))))
{ edit_slot<u32>(p, &mut s) = v; }

fn take_number(p: Ptr<u32>, s: &mut Storage<u32>(p.addr, 1)) -> u32
    needs(@(matches!(s.state, Slot::Full(_))))
{ take_slot<u32>(p, &mut s) }

fn probe_shared<T: ?Discard, f: Frac>(p: Ptr<T>, lo: usize, hi: usize,
    s: &StorageRange<T>(p.addr, lo, hi, f)) -> (r: &[Slot<T>])
    needs(@(lo <= hi))
    gives(@(lo + r.len() === hi), @(r.len() === len(s.state)),
          @(forall |i: Nat| i < len(s.state) ==> snap!(r[i]) === s.state[i]))
{ storage_slice<T, f>(p, lo, hi, &s) }

fn probe_exclusive<T: ?Discard>(p: Ptr<T>, lo: usize, hi: usize,
    s: &mut StorageRange<T>(p.addr, lo, hi, 1)) -> (r: &mut [Slot<T>])
    needs(@(lo <= hi))
    gives(@(lo + r.len() === hi), @(r.len() === len(s.state)),
          @(forall |i: Nat| i < len(s.state) ==> snap!(r[i]) === s.state[i]),
          @(final!(r).len() === r.len()), @(final!(r).len() === len(final!(s).state)),
          @(forall |i: Nat| i < len(final!(s).state) ==> final!(s).state[i] === snap!(final!(r)[i])))
{ storage_slice_mut<T>(p, lo, hi, &mut s) }
fn probe_offset(p: Ptr<u32>, s: &mut StorageRange<u32>(p.addr, 1, 2, 1)) -> (r: &mut [Slot<u32>])
    gives(@(1 + r.len() === 2), @(r.len() === len(s.state)),
          @(forall |i: Nat| i < len(s.state) ==> snap!(r[i]) === s.state[i]),
          @(final!(r).len() === r.len()), @(final!(r).len() === len(final!(s).state)),
          @(forall |i: Nat| i < len(final!(s).state) ==> final!(s).state[i] === snap!(final!(r)[i])))
{ probe_exclusive<u32>(p, 1, 2, &mut s) }

fn probe_load<f: Frac>(p: Ptr<u32>, s: &StorageRange<u32>(p.addr, 1, 2, f)) -> (r: &[Slot<u32>])
    gives(@(1 + r.len() === 2), @(r.len() === len(s.state)),
          @(forall |i: Nat| i < len(s.state) ==> snap!(r[i]) === s.state[i]))
{ probe_shared<u32, f>(p, 1, 2, &s) }

fn probe_write<T: ?Discard>(p: Ptr<T>, lo: usize, hi: usize,
    s: &mut StorageRange<T>(p.addr, lo, hi, 1), i: usize, x: T)
    needs(@(lo <= hi), @(i < len(s.state)), @(matches!(s.state[i], Slot::Empty)))
    gives(@(i < len(final!(s).state)), @(final!(s).state[i] === Slot::Full(snap!(x))))
{
    let slots = &mut storage_slice_mut<T>(p, lo, hi, &mut s);
    slots[i].write(x);
}

fn probe_take<T: ?Discard>(p: Ptr<T>, lo: usize, hi: usize,
    s: &mut StorageRange<T>(p.addr, lo, hi, 1), i: usize) -> (x: T)
    needs(@(lo <= hi), @(i < len(s.state)), @(matches!(s.state[i], Slot::Full(_))))
    gives(@(i < len(final!(s).state)), @(matches!(final!(s).state[i], Slot::Empty)),
          @(s.state[i] === Slot::Full(snap!(x))))
{
    let slots = &mut storage_slice_mut<T>(p, lo, hi, &mut s);
    slots[i].take()
}

fn probe_read<T: ?Discard, f: Frac>(p: Ptr<T>, lo: usize, hi: usize,
    s: &StorageRange<T>(p.addr, lo, hi, f), i: usize) -> (x: &T)
    needs(@(lo <= hi), @(i < len(s.state)), @(matches!(s.state[i], Slot::Full(_))))
    gives(@(s.state[i] === Slot::Full(snap!(x))))
{
    storage_slice<T, f>(p, lo, hi, &s)[i].get()
}

// The actual callers start from the descriptions of the entire
// interval. Neither caller supplies a pointwise slot tag.
fn store_at(p: Ptr<u32>, s: &mut StorageRange<u32>(p.addr, 1, 2, 1), i: usize, x: u32)
    needs(@(i < len(s.state)), @(s.state === empty_slots<u32>(len(s.state))))
{ write_empty_slot_at<u32>(p, 1, 2, i, x, &mut s); }

fn load_at<f: Frac>(p: Ptr<u32>, s: &Range<u32>(p.addr, 1, 2, f), i: usize) -> u32
    needs(@(i < len(s.values)))
{ read_live_slot_at<u32, f>(p, 1, 2, i, &s) }

fn live_view<f: Frac>(p: Ptr<u32>, s: &Range<u32>(p.addr, 1, 2, f)) -> (r: &[u32])
    gives(@(r.len() === len(s.values)),
          @(forall |i: Nat| i < len(s.values) ==> snap!(r[i]) === s.values[i]))
{ read_live_slice<u32, f>(p, 1, 2, &s) }

fn edit_by_index(p: Ptr<u32>, s: &mut StorageRange<u32>(p.addr, 1, 2, 1), i: usize, x: u32)
    needs(@(i < len(s.state)),
          @(forall |j: Nat| j < len(s.state) ==> matches!(s.state[j], Slot::Full(_))))
    gives(@(i < len(final!(s).state)), @(final!(s).state[i] === Slot::Full(snap!(x)))) {
    edit_full_slice<u32>(p, 1, 2, &mut s)[i] = x;
}

fn take_at(p: Ptr<u32>, s: &mut StorageRange<u32>(p.addr, 1, 2, 1), i: usize) -> u32
    needs(@(i < len(s.state)), @(matches!(s.state[i], Slot::Full(_))))
{ probe_take<u32>(p, 1, 2, &mut s, i) }

fn probe_large<f: Frac>(p: Ptr<()>, lo: usize, hi: usize, s: &StorageRange<()>(p.addr, lo, hi, f)) -> usize
    needs(@(lo <= hi))
{ probe_shared<(), f>(p, lo, hi, &s).len() }
"#,
    );
    let resolved = proverb_resolve::resolve(packages);
    let checked = proverb_types::check_with_locals(&resolved, 1);
    for (file, info) in resolved.world.files.iter().zip(&checked.files) {
        if file.text.contains("mem.heap_deed") {
            assert!(info.diags.is_empty(), "{:?}", info.diags);
        }
    }
    let mut st = c::new_store();
    let env = from_source::std_env(&mut st, &resolved, &checked, 64).unwrap();
    let declarations = proverb_types::typed_out::emit_std_named(&resolved, &checked)
        .into_iter()
        .filter_map(|(_, _, d)| d.ok())
        .filter(|d| {
            d.path_of(d.path).starts_with("std::mem::impl#")
                || matches!(
                    d.path_of(d.path),
                    "std::logical::List"
                        | "std::logical::len"
                        | "std::logical::get"
                        | "std::mem::Uninit"
                        | "std::logical::map_list"
                        | "std::mem::UninitRange"
                        | "std::logical::len_map"
                        | "std::logical::len_cons"
                        | "std::logical::map_cons"
                        | "std::logical::to_nat"
                        | "std::logical::get_at"
                        | "std::logical::get_map"
                        | "std::logical::predecessor"
                        | "std::logical::get_cons_succ"
                        | "std::logical::get_cons_at_succ"
                        | "std::logical::get_cons_positive"
                        | "std::logical::get_cons_zero"
                        | "std::logical::get_cons_first"
                        | "std::mem::Range"
                        | "std::mem::snap_full"
                        | "std::mem::occupied"
                        | "std::mem::full_length"
                        | "std::mem::occupied_at"
                        | "std::mem::empty_slots_at"
                        | "std::mem::empty_state_at"
                        | "std::mem::occupied_state_at"
                        | "std::mem::empty_slot_at"
                        | "std::mem::full_slot_at"
                        | "std::mem::write_empty_slot_at"
                        | "std::mem::read_slot_at"
                        | "std::mem::read_live_slot_at"
                        | "std::mem::read_live_slice"
                        | "std::mem::edit_full_slice"
                        | "std::partial::get_mut"
                        | "std::partial::get"
                        | "std::mem::empty_slots"
                        | "std::mem::snap_empty"
                        | "std::mem::countdown"
                        | "std::mem::matching_empty_slots"
                        | "std::mem::pack_empty_range"
                        | "std::mem::unpack_empty_range"
                        | "std::mem::PointsTo"
                        | "std::mem::pack_empty"
                        | "std::mem::pack_full"
                        | "std::mem::unpack_empty"
                        | "std::mem::unpack_full"
                        | "std::mem::read_owned"
                        | "std::mem::take_owned"
                        | "std::mem::HeapDeed"
                        | "std::mem::Frac"
                        | "std::mem::whole_share"
                        | "std::mem::Storage"
                        | "std::mem::storage_ref"
                        | "std::mem::storage_slice"
                        | "std::mem::storage_slice_mut"
                        | "std::mem::StorageRange"
                        | "std::mem::HeapRangeDeed"
                        | "std::mem::probe_shared"
                        | "std::mem::probe_exclusive"
                        | "std::mem::probe_offset"
                        | "std::mem::probe_load"
                        | "std::mem::probe_large"
                        | "std::mem::probe_write"
                        | "std::mem::probe_read"
                        | "std::mem::probe_take"
                        | "std::mem::store_at"
                        | "std::mem::load_at"
                        | "std::mem::live_view"
                        | "std::mem::edit_by_index"
                        | "std::mem::take_at"
                        | "std::mem::storage_mut"
                        | "std::mem::write_slot"
                        | "std::mem::take_slot"
                        | "std::mem::read_slot"
                        | "std::mem::edit_slot"
                        | "std::mem::edit_number"
                        | "std::partial::Slot::get_mut"
                        | "std::partial::Slot"
                        | "std::partial::Slot::write"
                        | "std::partial::Slot::take"
                        | "std::partial::Slot::finish"
                        | "std::partial::Slot::get"
                        | "std::mem::cycle_number"
                        | "std::mem::HeldCell"
                        | "std::mem::probe_cycle"
                        | "std::mem::store_number"
                        | "std::mem::load_number"
                        | "std::mem::take_number"
                )
        })
        .collect::<Vec<_>>();
    let (p, _) = from_typed::elaborate_program_with_origins(&mut st, &env, &declarations).unwrap();
    let mut p = p.after(c::prelude());
    from_typed::fill_holes(&mut st, &mut p).unwrap();
    let checked = Checked13::new(&mut st, &p).unwrap();
    let w = Workspace::new();
    for policy in [
        Specialization::AlwaysSpecialize,
        Specialization::AlwaysShare,
    ] {
        let mut ir = erase_with(&checked, proverb_target::Target::host(), policy, 1).unwrap();
        // The external test only needs a scalar ABI. Provide one local
        // backing array in the test IR. Its middle cell starts empty.
        use proverb_erase::{
            Arg, Function, Index, Local, LocalId, Mode, Op, Operand, Overflow, Param, Place, Proj,
            Stmt, StmtId, Type, TypeId, Value,
        };
        let id = |name: &str| {
            ir.functions
                .iter()
                .position(|f| f.name == format!("std::mem::{name}"))
                .unwrap()
        };
        let (store, load, take) = (id("store_number"), id("load_number"), id("take_number"));
        let edit = id("edit_number");
        let cycle = id("cycle_number");
        let (put, get, pop) = (id("store_at"), id("load_at"), id("take_at"));
        let whole = id("live_view");
        let change = id("edit_by_index");
        // The slice needs just the pointer. Indexed clients also pass
        // an index and the write passes its payload.
        // A mapped list or bound proof must not survive specialization.
        for (func, count) in [(put, 3), (get, 2), (pop, 2), (whole, 1), (change, 3)] {
            assert_eq!(
                ir.functions[func].params.len(),
                count,
                "{}",
                ir.functions[func].name
            );
        }
        for name in [
            "std::logical::get_map",
            "std::logical::map_list",
            "std::mem::empty_slots",
            "std::mem::occupied",
        ] {
            assert!(ir.functions.iter().all(|f| f.name != name), "{name}");
        }
        let (region, view, large) = (id("probe_offset"), id("probe_load"), id("probe_large"));
        let slice = ir.functions[region].result;
        assert_eq!(slice, ir.functions[view].result);
        let Type::Slice(element) = ir.types[slice.0] else {
            panic!("the slice descriptor must outlive its callee")
        };
        let Type::Enum(slot) = ir.types[element.0] else {
            panic!("expected Slot")
        };
        let word = ir.functions[large].result;
        let zptr = ir.functions[large].locals[ir.functions[large].params[0].local.0].ty;
        let Type::Pointer(zero) = ir.types[zptr.0] else {
            panic!("expected pointer")
        };
        let u = ir.functions[load].result;
        let live = ir.functions[whole].result;
        assert_eq!(ir.types[live.0], Type::Slice(u));
        let pointer = ir.functions[store].locals[ir.functions[store].params[0].local.0].ty;
        let mut intern = |ty: Type| {
            if let Some(i) = ir.types.iter().position(|t| *t == ty) {
                return TypeId(i);
            }
            let i = TypeId(ir.types.len());
            ir.types.push(ty);
            i
        };
        let a = intern(Type::Array(u, 3));
        let b = intern(Type::Bool);
        let locals = [
            u,
            a,
            pointer,
            ir.functions[store].result,
            u,
            u,
            b,
            pointer,
            slice,
            slice,
            u,
            word,
            zero,
            zptr,
            word,
            u,
            u,
            u,
            live,
            word,
            u,
        ]
        .into_iter()
        .enumerate()
        .map(|(i, ty)| Local {
            name: format!("local{i}"),
            ty,
        })
        .collect();
        let l = |i| Place::local(LocalId(i));
        let elem = |i| l(1).then(Proj::Element(Index::Literal(i)));
        let ptr = || Arg::Value(Operand::Read(l(2)));
        let at = |i| l(i).then(Proj::Element(Index::Literal(0)));
        let size = |n| Operand::Integer {
            bits: 64,
            signed: false,
            value: proverb_erase::IntegerValue::Unsigned(n),
        };
        let base = || Arg::Value(Operand::Read(l(7)));
        let mut body = vec![
            Stmt::Assign(elem(0), Value::Use(Operand::U32(77))),
            Stmt::Assign(elem(2), Value::Use(Operand::U32(88))),
            Stmt::Assign(l(2), Value::Address(elem(1))),
            Stmt::Assign(
                l(17),
                Value::Call(cycle, vec![ptr(), Arg::Value(Operand::Read(l(0)))]),
            ),
            Stmt::Assign(
                l(3),
                Value::Call(store, vec![ptr(), Arg::Value(Operand::Read(l(0)))]),
            ),
            Stmt::Assign(l(4), Value::Call(load, vec![ptr()])),
            Stmt::Assign(
                l(3),
                Value::Call(edit, vec![ptr(), Arg::Value(Operand::U32(1234567))]),
            ),
            Stmt::Assign(l(5), Value::Call(take, vec![ptr()])),
            // A returned slice must still point into the middle cell
            // after the callee's frame is gone. It spans only [1,2).
            Stmt::Assign(l(7), Value::Address(elem(0))),
            // First exercise only source-checked indexed clients.
            // Taking the value empties the cell for the descriptor test.
            Stmt::Assign(
                l(3),
                Value::Call(
                    put,
                    vec![base(), Arg::Value(size(0)), Arg::Value(Operand::Read(l(0)))],
                ),
            ),
            Stmt::Assign(l(15), Value::Call(get, vec![base(), Arg::Value(size(0))])),
            // Inspect the descriptor after its callee returns and
            // before the middle cell is emptied.
            Stmt::Assign(l(18), Value::Call(whole, vec![base()])),
            Stmt::Assign(l(19), Value::Len(l(18), 64)),
            Stmt::Assign(l(20), Value::Use(Operand::Read(at(18)))),
            Stmt::Assign(
                l(3),
                Value::Call(
                    change,
                    vec![
                        base(),
                        Arg::Value(size(0)),
                        Arg::Value(Operand::U32(456789)),
                    ],
                ),
            ),
            Stmt::Assign(l(16), Value::Call(pop, vec![base(), Arg::Value(size(0))])),
            Stmt::Assign(l(8), Value::Call(region, vec![base()])),
            Stmt::Assign(l(11), Value::Len(l(8), 64)),
            Stmt::Assign(at(8), Value::Enum(slot, 1, vec![Operand::Read(l(0))])),
            Stmt::Assign(l(9), Value::Call(view, vec![base()])),
            Stmt::Assign(
                l(10),
                Value::Use(Operand::Read(at(9).then(Proj::Payload {
                    variant: 1,
                    field: 0,
                }))),
            ),
            Stmt::Assign(l(13), Value::Address(l(12))),
        ];
        // At stride zero these lengths need no backing bytes. Exercise
        // the full target width, including an empty interval at a high index.
        for count in [0, (1u128 << 32) + 5] {
            let lo = (1u128 << 32) + 2;
            body.push(Stmt::Assign(
                l(14),
                Value::Call(
                    large,
                    vec![
                        Arg::Value(Operand::Read(l(13))),
                        Arg::Value(size(lo)),
                        Arg::Value(size(lo + count)),
                    ],
                ),
            ));
            body.push(Stmt::Assign(
                l(6),
                Value::Prim(Op::Eq, Overflow::Checked, Operand::Read(l(14)), size(count)),
            ));
            body.push(Stmt::Assert(Operand::Read(l(6))));
        }
        for (place, expected) in [
            (l(4), Operand::Read(l(0))),
            (l(10), Operand::Read(l(0))),
            (l(11), size(1)),
            (l(15), Operand::Read(l(0))),
            (l(16), Operand::U32(456789)),
            (l(17), Operand::Read(l(0))),
            (l(19), size(1)),
            (l(20), Operand::Read(l(0))),
            (elem(1), Operand::Read(l(0))),
            (elem(0), Operand::U32(77)),
            (elem(2), Operand::U32(88)),
        ] {
            body.push(Stmt::Assign(
                l(6),
                Value::Prim(Op::Eq, Overflow::Checked, Operand::Read(place), expected),
            ));
            body.push(Stmt::Assert(Operand::Read(l(6))));
        }
        body.push(Stmt::Return(Operand::Read(l(5))));
        let block = StmtId(body.len());
        body.push(Stmt::Block((0..body.len()).map(StmtId).collect()));
        ir.functions.push(Function {
            name: "probe".into(),
            linkage: proverb_core::Linkage::Export("test_cell".into()),
            params: vec![Param {
                local: LocalId(0),
                mode: Mode::Value,
            }],
            result: u,
            locals,
            statements: body,
            body: Some(block),
        });
        w.write(
            "probe.c",
            r#"#include <stdint.h>
extern uint32_t test_cell(uint32_t);
int main(void) {
    for (uint32_t i=0; i<100; ++i) {
        uint32_t v = i * 2654435761u;
        if (test_cell(v)!=1234567u) return 1;
    }
    return 0;
}
"#,
        );
        let options = proverb_codegen::Options::default();
        let c_source = proverb_backend_c::emit(&ir, &options).unwrap();
        w.write("slots.c", c_source);
        for optimize in [false, true] {
            let level = if optimize { "-O2" } else { "-O0" };
            success(
                Command::new("cc")
                    .current_dir(&w.0)
                    .args([level, "probe.c", "slots.c", "-o", "probe"])
                    .output()
                    .unwrap(),
            );
            success(Command::new(w.0.join("probe")).output().unwrap());

            let llvm = proverb_backend_llvm::emit(
                &ir,
                &options,
                &proverb_backend_llvm::NativeOptions {
                    optimize,
                    retain_ir: false,
                },
            )
            .unwrap();
            let cl = proverb_backend_cranelift::emit(
                &ir,
                &options,
                &proverb_backend_cranelift::NativeOptions {
                    optimize,
                    retain_ir: false,
                },
            )
            .unwrap();
            for object in [llvm.object, cl.object] {
                w.write("slots.o", object);
                success(
                    Command::new("cc")
                        .current_dir(&w.0)
                        .args(["-no-pie", "probe.c", "slots.o", "-o", "probe"])
                        .output()
                        .unwrap(),
                );
                success(Command::new(w.0.join("probe")).output().unwrap());
            }
        }
    }
}

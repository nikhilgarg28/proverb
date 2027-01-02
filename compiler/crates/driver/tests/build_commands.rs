use serde_json::{Value, json};
use std::{
    fs,
    path::PathBuf,
    process::{Command, Output},
};

#[path = "common/workspace.rs"]
mod workspace;
use workspace::Workspace;

/// Where a package keeps the results of its builds.
const DATABASE: &str = "target/proverb-cache/gravel-4-v1";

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
    if proverb_codegen::c_call::Convention::host().is_some() {
        vec!["c", "cranelift", "llvm"]
    } else {
        vec!["c"]
    }
}
fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

#[test]
fn a_pending_std_body_can_be_checked_but_cannot_be_linked() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        "fn main() { let _result = 2i32.checked_sub(1i32); }",
    );
    success(w.run(&["check", "main.prvb"]));
    w.write("app", "previous");
    let out = w.run(&["build", "main.prvb", "--backend=c", "-o", "app", "--json"]);
    assert!(!out.status.success());
    let d: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(d["code"], "P0300", "{d}");
    let message = d["message"].as_str().unwrap();
    assert!(
        message.contains("checked_sub") && !message.contains("impl#"),
        "{d}"
    );
    assert_eq!(d["file"], "std/prim.prvb", "{d}");
    assert_eq!(d["primary"]["column"], 12, "{d}");
    assert_eq!(fs::read_to_string(w.0.join("app")).unwrap(), "previous");
}

#[test]
fn pending_std_warnings_follow_reachable_calls_and_current_source_positions() {
    let w = Workspace::new();
    let source = "fn unused() { let _never = 2i32.checked_sub(1i32); }\n\
                  fn helper() {\n    let _first = 2i32.checked_sub(1i32);\n    let _again = 3i32.checked_sub(2i32);\n}\n";
    let program = format!("{source}fn main() {{ helper(); }}\n");
    w.write("main.prvb", &program);
    let first = success(w.run(&["check", "main.prvb"]));
    let rendered = text(&first);
    for part in [
        "warning[W0007]",
        "the standard library function `checked_sub` has no implementation yet",
        "main.prvb:3:18",
        "2i32.checked_sub(1i32)",
        "std/prim.prvb:",
        "declared here with a pending body",
        "use an implemented operation",
        "1 warning",
    ] {
        assert!(rendered.contains(part), "missing {part} in {rendered}");
    }
    assert!(!rendered.contains("impl#"), "{rendered}");
    let check = |line, args: &[&str]| {
        let out = success(w.run(args));
        // A single warning for both calls. The unused helper came first.
        let d: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(d["code"], "W0007", "{d}");
        assert_eq!(d["severity"], "warning");
        assert!(d["file"].as_str().unwrap().ends_with("main.prvb"), "{d}");
        assert_eq!(d["primary"]["line"], line);
        assert_eq!(d["primary"]["column"], 18);
        assert_eq!(d["related"][0]["file"], "std/prim.prvb");
    };
    let args = ["check", "main.prvb", "--json"];
    check(3, &args);
    check(3, &args);
    check(3, &["check", "main.prvb", "--json", "--executable"]);
    w.write("main.prvb", format!("// moved\n{program}"));
    check(4, &["check", "main.prvb", "--json", "--verify-incremental"]);
    let denied = w.run(&["check", "main.prvb", "--deny-warnings"]);
    assert!(!denied.status.success() && text(&denied).contains("W0007"));
    for quiet in [source.to_string(), program.replace("helper();", "")] {
        w.write("main.prvb", &quiet);
        let out = success(w.run(&["check", "main.prvb", "--json", "--deny-warnings"]));
        assert!(out.stdout.is_empty(), "{}", text(&out));
    }
    w.write("main.prvb", &program);
    check(3, &args);
    // The same method spelling can identify two different pending bodies.
    w.write(
        "main.prvb",
        "fn main() {
    let _a = 3i8.checked_sub(2i8);
    let _b = 4i32.checked_sub(3i32);
}
",
    );
    let two = success(w.run(&args));
    let ds = serde_json::Deserializer::from_slice(&two.stdout)
        .into_iter::<Value>()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(ds.len(), 2, "{ds:?}");
    for (i, d) in ds.iter().enumerate() {
        assert_eq!(d["code"], "W0007");
        assert_eq!(d["primary"]["line"], i + 2);
    }
    assert_ne!(ds[0]["related"][0]["line"], ds[1]["related"][0]["line"]);
}

#[test]
fn chapter13_live_pending_binding_is_diagnosed_only_when_reached() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"pending\"\n");
    let command = w.command(&["test", "--session", "--timings", "report"]);
    let (mut child, mut request) = live_session(command, w.0.join("stderr"));
    for reach in [false, true, false] {
        let body = if reach { "pending();" } else { "" };
        w.write("src/lib.prvb", format!(
            "fn pending() {{ let _result = 2i32.checked_sub(1i32); }}\n#[test] fn report() {{ {body} }}"
        ));
        let (events, done) = request();
        assert_eq!(done["success"], !reach, "{events:?}");
        if reach {
            let d = events.iter().find(|d| d["code"] == "P0300").unwrap();
            assert_eq!(d["file"], "std/prim.prvb");
            assert_eq!(d["primary"]["column"], 12);
            assert!(d["message"].as_str().unwrap().contains("checked_sub"));
            assert!(!events.iter().any(|e| e["event"] == "finished"));
        }
    }
    drop(request);
    assert!(child.wait().unwrap().success());
}

/// A test run also says what cannot be translated in code that none of its
/// tests reach, but it gives their results first.
#[test]
fn a_test_run_translates_what_its_tests_do_not_reach() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"rest\"\n");
    // The body of `unused` is an edit that no test sees. It can call a
    // function that is refused.
    let write = |unused: &str| {
        w.write(
            "src/lib.prvb",
            format!(
                "pub struct Tail<T> {{ n: u32, xs: [T] }}\n\
                 fn same<T>(t: &Tail<T>) -> (r: &Tail<T>) {{ t }}\n\
                 pub fn unused(_t: &Tail<u32>) -> u32 {{ {unused} }}\n\
                 pub fn used() -> u32 {{ 1u32 }}\n\
                 #[test] fn works() -> Result<(), u32> {{\n\
                     if used() == 1u32 {{ Ok(()) }} else {{ Err(1u32) }}\n\
                 }}\n\
                 #[test] fn other() {{}}\n"
            ),
        );
    };
    let refused = "same(&_t).n";
    let message = "a place that holds a slice next to other fields";
    let commands: [(&[&str], &str); 5] = [
        (&["works"], "test works ... ok\n"),
        (&["works", "--no-cache"], "test works ... ok\n"),
        (&["missing"], "running 0 tests\n"),
        (&["--no-run"], ""),
        (&["--", "--list"], "other: test\nworks: test\n"),
    ];
    for (args, printed) in commands {
        let args = [&["test"], args].concat();
        write("2u32");
        success(w.run(&args));
        write(refused);
        let out = w.run(&args);
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(stdout.starts_with(printed), "{args:?}: {stdout}");
        let listed = args.contains(&"--list");
        assert_eq!(out.status.success(), listed, "{args:?}: {}", text(&out));
        assert_eq!(
            text(&out).contains(message),
            !listed,
            "{args:?}: {}",
            text(&out)
        );
    }

    // A session translates again only what an edit leads to.
    write("2u32");
    let command = w.command(&["test", "--session", "--timings", "works"]);
    let (mut child, mut request) = live_session(command, w.0.join("stderr"));
    let mut step = |unused: &str| {
        write(unused);
        let (events, done) = request();
        let at = |found: &dyn Fn(&Value) -> bool| events.iter().position(found);
        let finished = at(&|e| e["event"] == "finished").expect("a result");
        assert_eq!(events[finished]["status"], "ok", "{events:?}");
        let error = at(&|e| e["code"] == "P0300");
        assert_eq!(done["success"], error.is_none(), "{events:?}");
        assert!(error.is_none_or(|error| error > finished), "{events:?}");
        let stages = done["stages"].as_array().unwrap();
        (error.is_none(), revision_counts(stages, "rest-instance"))
    };
    let (fine, first) = step("2u32");
    assert!(fine && first.len() == 1);
    assert_eq!(step("2u32"), (true, vec![(0, 0)]));
    let one = |all: &[(u64, u64)]| all.iter().map(|(a, b)| (a + b - 1, 1)).collect::<Vec<_>>();
    assert_eq!(step("3u32"), (true, one(&first)));
    for _ in 0..2 {
        assert!(!step(refused).0);
    }
    let (fine, _) = step("4u32");
    assert!(fine);
    assert_eq!(step("5u32"), (true, one(&first)));
    drop(step);
    drop(request);
    assert!(child.wait().unwrap().success());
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
        (
            "pub extern fn run(f: extern fn(u32, f64)) -> u32 { 1 }",
            "extern signature",
        ),
        (
            "pub extern fn some() -> Option<f64> { None }",
            "extern signature",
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

/// The contract of `len` states `length(model!(v))` with the element's model
/// function substituted, and proof search reads it as a goal does.
#[test]
fn a_length_of_elements_with_mixed_models_is_one_atom() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        include_str!("element-model-of-mixed-fields.prvb"),
    );
    success(w.run(&["check", "main.prvb"]));
}

#[test]
fn float_bit_conversions_preserve_nan_payloads_and_signed_zero() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"float_bits\"\n");
    w.write(
        "src/main.prvb",
        r#"
        fn narrow(x: u32) -> u32 { f32::from_bits(x).to_bits() }
        fn wide(x: u64) -> u64 { f64::from_bits(x).to_bits() }
        fn main() -> u32 {
            if narrow(0x7fc01234u32) != 0x7fc01234u32 { return 1; }
            if narrow(0x80000000u32) != 0x80000000u32 { return 2; }
            if wide(0x7ff8000000001234u64) != 0x7ff8000000001234u64 { return 3; }
            if wide(0x8000000000000000u64) != 0x8000000000000000u64 { return 4; }
            42
        }
    "#,
    );
    success(w.run(&["check"]));
    for backend in backends() {
        let out = w.run(&["run", "--backend", backend, "--timings"]);
        assert_eq!(out.status.code(), Some(42), "{backend}: {}", text(&out));
        assert_reuse(&out, "typed-body", 3, 0);
    }
    w.write(
        "src/main.prvb",
        "fn wrong(x: u32) -> f64 { f64::from_bits(x) }",
    );
    let bad = w.run(&["check"]);
    assert_eq!(bad.status.code(), Some(1), "{}", text(&bad));
    assert!(text(&bad).contains("P0200"), "{}", text(&bad));
}

#[test]
fn checked_lending_builds_report_their_admitted_assumptions() {
    let w = Workspace::new();
    let source = "fn main() -> u32 { let n = 42u32; using n.lend() as r { r.get() } }";
    w.write("main.prvb", source);
    for profile in ["dev", "release"] {
        success(w.run(&[
            "build",
            "main.prvb",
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
        assert_eq!(report["scope"], "all-declarations");
        for role in ["read", "new", "end", "lend_shared"] {
            let name = format!("std::lifetime::{role}");
            let bindings: Vec<_> = entries.iter().filter(|f| f["name"] == name).collect();
            assert_eq!(bindings.len(), 1, "{name}");
            let entry = bindings[0];
            assert!(
                entry["source"]["reason"]
                    .as_str()
                    .is_some_and(|why| !why.is_empty()),
                "{entry}"
            );
        }
        assert_eq!(
            Command::new(w.0.join("program")).status().unwrap().code(),
            Some(42)
        );
    }
    let collision = w.run(&["check", "main.prvb", "--trust-report", "main.prvb"]);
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
            assert_reuse(&run, "typed-body", 2, 1);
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
fn warm_lending_rebases_keys_when_an_earlier_body_grows() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"moved_scope\"\n");
    for expr in ["41u32", "40u32.wrapping_add(2u32)"] {
        w.write("src/main.prvb", format!(
            "fn seed() -> u32 {{ {expr} }} fn main() -> u32 {{ let x = seed(); using x.lend() as r {{ r.get() }} }}"
        ));
        let out = w.run(&["run", "--backend", "c", "--timings"]);
        assert_eq!(
            out.status.code(),
            Some(if expr == "41u32" { 41 } else { 42 }),
            "{}",
            text(&out)
        );
    }
}

/// A type in a kept body may name a local, an argument or a field of a
/// value there as its index. An edit above the function moves all three.
#[test]
fn warm_indices_rebase_when_an_earlier_body_grows() {
    let w = Workspace::new();
    for seed in ["41u32", "40u32.wrapping_add(2u32)"] {
        let source = r#"
use std::logical::Nat;

fn seed() -> u32 { SEED }

#[derive(Phantom, !Discard)]
struct Token<n: Nat> { _seal: () }
#[derive(!Discard)]
struct Held { k: Nat, t: Token<k> }

logic fn two() -> Nat { 2 }
fn mint<n: Nat>() -> Token<n> { Token { _seal: () } }
fn spend<n: Nat>(t: Token<n>) { let Token { _seal } = t; }
fn some() -> (k: Nat, t: Token<k>) { (4, mint()) }
fn exact(n: Nat, t: Token<n>) { spend(t) }
fn look<n: Nat>(_t: &Token<n>) {}

fn local() { let (_k, t) = some(); spend(t) }
fn argument() { exact(two(), mint()) }
fn field(h: &Held) { look(&h.t) }

fn main() -> u32 { local(); argument(); seed() }
"#;
        w.write("main.prvb", source.replace("SEED", seed));
        success(w.run(&["check", "main.prvb"]));
    }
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
fn proof_timings_locate_real_work_even_after_a_rejected_edit() {
    let w = Workspace::new();
    let src = r#"pub fn read(xs: &[u8], i: usize) -> u8
    needs(@(i < xs.len()))
{
    let _pair: @(i === i) = std::logical::trans<Nat, i, i, i>(_, _);
    xs[i]
}
"#;
    let args = ["check", "main.prvb", "--timings-json", "time.json"];
    let stage = || {
        let report: Value =
            serde_json::from_slice(&fs::read(w.0.join("time.json")).unwrap()).unwrap();
        report["stages"]
            .as_array()
            .unwrap()
            .iter()
            .find(|s| s["stage"] == "chapter13-check")
            .unwrap()
            .clone()
    };
    w.write("main.prvb", src);
    success(w.run(&args));
    assert!(stage().get("bodies").is_none());
    let fail = w.run(&["check", "main.prvb", "--proof-timings"]);
    assert!(!fail.status.success() && text(&fail).contains("--timings-json"));
    for (i, ok) in [true, false, true].into_iter().enumerate() {
        let mut edited = format!("{}{src}", "// moved\n".repeat(i));
        if !ok {
            edited = edited.replace("i < xs", "i <= xs");
        }
        w.write("main.prvb", &edited);
        let out = w.run(&[
            "check",
            "main.prvb",
            "--timings-json",
            "time.json",
            "--proof-timings",
            "--threads",
            "2",
            "--verify-incremental",
        ]);
        assert_eq!(out.status.success(), ok, "{}", text(&out));
        if !ok {
            assert!(text(&out).contains("P0312"), "{}", text(&out));
        }
        let sample = stage();
        let body = sample["bodies"]
            .as_array()
            .unwrap()
            .iter()
            .find(|item| {
                item["function"]
                    .as_str()
                    .is_some_and(|s| s.ends_with("read"))
            })
            .unwrap_or_else(|| panic!("{sample}"));
        assert!(body["work_ms"].as_f64().unwrap() >= 0.0);
        assert!(body["file"].as_str().unwrap().ends_with("main.prvb"));
        assert_eq!(body["declaration"]["line"], i + 1);
        let group = body["requests"]
            .as_array()
            .unwrap()
            .iter()
            .find(|e| e["holes"].as_array().unwrap().len() == 2)
            .unwrap_or_else(|| panic!("{body}"));
        let mut starts = vec![];
        for item in group["holes"].as_array().unwrap() {
            let span = &item["source"];
            assert_eq!(span["line"], i + 4, "{body}");
            let start = span["start"].as_u64().unwrap() as usize;
            let end = span["end"].as_u64().unwrap() as usize;
            assert_eq!(&edited[start..end], "_");
            starts.push(start);
        }
        assert_ne!(starts[0], starts[1]);
        let site = body["requests"]
            .as_array()
            .unwrap()
            .iter()
            .find(|event| {
                event["holes"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|hole| hole["source"]["line"] == i + 5)
            })
            .unwrap_or_else(|| panic!("{body}"));
        assert_eq!(site["kind"], "solve");
        assert_eq!(site["found"], ok);
        assert!(site["work_ms"].as_f64().unwrap() <= body["work_ms"].as_f64().unwrap());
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
    for (artifact, output) in [("c", "lib.c"), ("c", "lib-c"), ("header", "header")] {
        success(
            w.command(&["build", "main.prvb", "--emit", artifact, "-o", output])
                .env("CC", "/no/such/compiler")
                .output()
                .unwrap(),
        );
    }
    let header = fs::read_to_string(w.0.join("header")).unwrap();
    assert!(header.contains("answer"));
    let source = fs::read_to_string(w.0.join("lib.c")).unwrap();
    assert!(!source.contains("int main("));
    for source in fs::read_dir(w.0.join("lib-c")).unwrap() {
        let path = source.unwrap().path();
        if path.extension().is_some_and(|ext| ext == "c") {
            assert!(!fs::read_to_string(path).unwrap().contains("int main("));
        }
    }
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
        serde_json::to_vec(&proverb_core::chapter13::Program::default()).unwrap(),
    );
    let out = w.run(&["check", "--core", "--executable", "program.json"]);
    assert_eq!(
        text(&out),
        "error[P0902]: an executable needs a defined main function at the package root\n  --> program.json\nhelp: Define `fn main()` at the package root.\n"
    );
    let out = w.run(&["check", "--core", "--executable", "--json", "program.json"]);
    let d: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(
        d,
        json!({"code":"P0902","file":"program.json","message":"an executable needs a defined main function at the package root","help":"Define `fn main()` at the package root."})
    );
    w.write("main.prvb", "fn main() needs(@(true)) {}\n");
    let out = w.run(&["check", "--executable", "main.prvb"]);
    assert!(text(&out).contains("main.prvb:1:11"), "{}", text(&out));
    assert!(text(&out).contains("an entry may need only root permissions"));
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
    fs::create_dir(w.0.join("package/src")).unwrap();
    w.write("package/Proverb.toml", "[package]\nname = \"app\"\n");
    for source in ["fn broken(", "mod bad; fn main() {}"] {
        w.write("package/src/main.prvb", source);
        w.write("package/src/bad.prvb", [0xff]);
        let out = w.run(&[
            "check",
            "package",
            "--timings-json",
            "package/src/main.prvb",
        ]);
        assert!(!out.status.success());
        assert_eq!(
            fs::read_to_string(w.0.join("package/src/main.prvb")).unwrap(),
            source
        );
    }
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
    // Check both sides of the overflow branch after a portable round trip.
    for (factor, exit) in [(1, 42), (u32::MAX, 134)] {
        w.write(
            "main.prvb",
            format!(
                "use std::perm::Abort;
            fn main() -> u32 needs(Abort) {{
                let (value, overflow) = 42u32.overflowing_mul({factor}u32);
                if overflow {{ abort!() }}
                value
            }}"
            ),
        );
        let core = success(w.run(&["elab", "--core", "main.prvb"]));
        w.write("multiply.json", core.stdout);
        for backend in backends() {
            for profile in ["dev", "release"] {
                let out = w.run(&[
                    "run",
                    "--core",
                    "multiply.json",
                    "--backend",
                    backend,
                    "--profile",
                    profile,
                ]);
                assert_eq!(shell_code(out.status), Some(exit), "{}", text(&out));
            }
        }
    }
}

/// What a shell says of a command. `proverb run` goes on as the program, so
/// a signal that ends the program ends the command.
fn shell_code(status: std::process::ExitStatus) -> Option<i32> {
    #[cfg(unix)]
    if let Some(signal) = std::os::unix::process::ExitStatusExt::signal(&status) {
        return Some(128 + signal);
    }
    status.code()
}

#[test]
fn package_discovery_is_distinct_from_script_and_core_inputs() {
    let w = Workspace::new();
    w.write("main.prvb", "fn main() -> u32 { 7u32 }");
    let no_manifest = w.run(&["check"]);
    assert!(!no_manifest.status.success() && text(&no_manifest).contains("no Proverb.toml found"));
    for command in ["check", "build", "run", "parse", "fmt", "resolve"] {
        let out = w.run(&[command, "--loose", "main.prvb"]);
        assert!(!out.status.success(), "{command} accepted --loose");
    }
    fs::create_dir(w.0.join("other")).unwrap();
    for paths in [
        &["check", ".", "other"][..],
        &["check", "--std", "other", "."],
    ] {
        let out = w.run(paths);
        assert!(!out.status.success(), "{paths:?}");
    }
    w.write("unused.prvb", "fn broken(");
    success(w.run(&["check", "main.prvb"]));
    for backend in backends() {
        let explicit = w.run(&["run", "main.prvb", "--backend", backend]);
        assert_eq!(explicit.status.code(), Some(7), "{}", text(&explicit));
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
    pub fn add(a: u32, b: u32) -> u32 { a.wrapping_add(b) }
    pub fn sub(a: u32, b: u32) -> u32 { a.wrapping_sub(b) }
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

#[test]
fn unused_struct_pattern_name_fixes_preserve_field_labels() {
    let w = Workspace::new();
    let source = "\
struct P { a: u32, b: u32 }

fn main() -> u32 {
    let p = P { a: 1, b: 2 };
    let P { a, b } = p;
    a
}
";
    let shorthand = "let P { a, b } = p;";
    for (statement, expected) in [
        (shorthand, "let P { a, b: _b } = p;"),
        (
            "let (P { a, b }, _) = (p, 0u32);",
            "let (P { a, b: _b }, _) = (p, 0u32);",
        ),
        ("let P { a, b: spare } = p;", "let P { a, b: _spare } = p;"),
    ] {
        let program = source.replace(shorthand, statement);
        w.write("main.prvb", &program);

        let out = success(w.run(&["check", "main.prvb", "--json"]));
        let warning: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(warning["code"], "W0003");
        let edit = &warning["help"][0]["edits"][0];
        let start = edit["start"].as_u64().unwrap() as usize;
        let end = edit["end"].as_u64().unwrap() as usize;
        let mut fixed = program.clone();
        fixed.replace_range(start..end, edit["replacement"].as_str().unwrap());
        assert_eq!(fixed, source.replace(shorthand, expected));

        let rendered = text(&success(w.run(&["check", "main.prvb"])));
        assert!(rendered.contains(expected), "{rendered}");
        w.write("main.prvb", fixed);
        success(w.run(&["check", "main.prvb", "--deny-warnings"]));
    }
}

/// A proposition of a type uses the trait its method call goes through,
/// and the library's own imports are never reported to a user.
#[test]
fn a_trait_used_only_in_a_type_is_no_unused_import() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        "\
use std::alloc::{Allocator, Malloc};
use std::clone::Clone;
pub struct Known { pub same: @(Malloc::id() === Malloc::id()) }
fn main() -> u32 { 0 }
",
    );
    let file = w.0.join("main.prvb").display().to_string();
    let out = text(&success(w.run(&["check", &file])));
    assert_eq!(out.matches("[W0001]").count(), 1, "{out}");
    assert!(out.contains("`Clone` is imported and never used"), "{out}");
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
    // The cached body remains valid, but it does not justify reusing
    // the result of a check as permission to emit an incomplete crate.
    let stages = t["stages"].as_array().unwrap();
    for (name, count) in [("module-signatures", 2), ("typed-body", 1)] {
        let stage = stages.iter().find(|s| s["stage"] == name).unwrap();
        assert_eq!(stage["reused"], count, "{t}");
        assert_eq!(stage["recomputed"], 0, "{t}");
    }
    assert!(!stages.iter().any(|s| s["stage"] == "erase"), "{t}");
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
        let out = w.run(&[
            "check",
            "--cache",
            "--profile",
            profile,
            "--timings-json",
            "time.json",
        ]);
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
        "P0251", "P0252", "P0253", "W0001", "W0002", "W0003", "W0004", "W0005", "W0006", "W0007",
        "P0902", "P0903", "P0904", "P0905", "P0908", "P0909",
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
            let out = w.command(&args).output().unwrap();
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
fn chapter13_unsigned_negation_uses_checked_library_bodies() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        r#"
fn main() -> u32 {
    let (n, overflow) = 1u8.overflowing_neg();
    let (z, zero_overflow) = 0u32.overflowing_neg();
    let absent = match 1u8.checked_neg() { Some(_v) => false, None => true };
    let zero = match 0u32.checked_neg() { Some(v) => v == 0u32, None => false };
    if n == 255u8 && overflow && z == 0u32 && !zero_overflow && absent && zero
        && 255u8.saturating_neg() == 0u8 && 1u8.wrapping_neg() == 255u8
    { 42u32 } else { 11u32 }
}
"#,
    );
    for backend in backends() {
        let run = w.run(&["run", "--backend", backend, "main.prvb"]);
        assert_eq!(run.status.code(), Some(42), "{}", text(&run));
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
    // The two outer runs reach the ends of an isize on a 32-bit
    // target. The same premise admits other values on a 64-bit target.
    w.write(
        "limits.prvb",
        "use foundation::mem::{TryFromBytes, IntoBytes};
         #[repr(isize)]
         #[derive(TryFromBytes)]
         enum Distance { Start = -2147483648, Next, End = 2147483646, Last }
         fn distance(n: isize) -> Distance
             needs(@(n <= -2147483647 || 2147483646 <= n))
         { n.transmute() }
         #[repr(usize)]
         #[derive(TryFromBytes)]
         enum Length { Start = 4294967294, End }
         fn length(n: usize) -> Length needs(@(4294967294 <= n)) { n.transmute() }",
    );
    success(w.run(&["check", "limits.prvb", "--pointer-width", "32"]));
    let rejected = w.run(&["check", "limits.prvb", "--pointer-width", "64"]);
    assert!(
        !rejected.status.success() && text(&rejected).contains("P0312"),
        "{}",
        text(&rejected)
    );
    w.write("fixed.prvb", "fn size(x: usize) -> usize { x }");
    let args = [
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
    ];
    success(w.run(&args));
    let c = fs::read_to_string(w.0.join("fixed.c")).unwrap();
    assert!(c.contains("CHAR_BIT == 32"));
    assert!(c.contains("__ORDER_BIG_ENDIAN__"));
    let retarget = w.run(&["check", "missing.json", "--core", "--pointer-width", "32"]);
    assert!(!retarget.status.success());
    assert!(text(&retarget).contains("already carries target assumptions"));
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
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

#[cfg(any(target_os = "linux", target_os = "macos"))]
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
        .env("PROVERB_LLVM_LIBRARY", "/no/such/libLLVM-23.so")
        .output()
        .unwrap();
    assert!(!out.status.success());
    let d: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(d["code"], "P0901");
    assert!(
        d["message"]
            .as_str()
            .unwrap()
            .starts_with("cannot load LLVM 23 or 19")
    );
    assert!(
        d["message"]
            .as_str()
            .unwrap()
            .contains(", or set PROVERB_LLVM_LIBRARY to its shared library")
    );
    assert_eq!(fs::read_to_string(w.0.join("app")).unwrap(), "previous");
    // Other backends do not load LLVM at compiler startup.
    success(
        w.command(&["b", "main.prvb", "--backend=cranelift", "--emit=obj"])
            .env("PROVERB_LLVM_LIBRARY", "/no/such/libLLVM-23.so")
            .output()
            .unwrap(),
    );
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn target_cpu_widens_vectors_only_when_asked() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        "pub extern fn total(n: u32) -> u32 {
    let mut xs = [n; 1000];
    let mut i = 0usize;
    let mut sum = 0u32;
    while i < 1000 { sum = sum.wrapping_add(xs[i]); i = i + 1; }
    sum
}
fn main() -> u32 { if total(3) == 3000 { 42 } else { 1 } }",
    );
    let ir = |cpu: &[&str]| {
        let args = [
            "build",
            "main.prvb",
            "--emit=llvm-ir",
            "--profile=release",
            "-o",
            "out.ll",
        ];
        success(w.run(&[&args, cpu].concat()));
        fs::read_to_string(w.0.join("out.ll")).unwrap()
    };
    let default = ir(&[]);
    assert_eq!(default, ir(&["--target-cpu", "x86-64"]));
    assert!(!default.contains("<8 x i32>"), "{default}");
    let v3 = ir(&["--target-cpu", "x86-64-v3"]);
    assert!(v3.contains("<8 x i32>"), "{v3}");
    for profile in ["dev", "release"] {
        let profile = ["--profile", profile];
        let args = ["run", "main.prvb", "--backend=llvm", "--target-cpu=native"];
        let out = w.run(&[&args[..], &profile].concat());
        assert_eq!(out.status.code(), Some(42), "{}", text(&out));
    }
}

/// A build for some processors selects the code written for them, and a
/// check with the same option checks that code.
#[test]
fn target_cpu_decides_the_features_cfg_sees() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        "#[cfg(target_feature = \"avx2\")] fn wide() -> u32 { true }
#[cfg(not(target_feature = \"avx2\"))] fn wide() -> u32 { 1 }
fn main() -> u32 { wide() }",
    );
    let check = |target: &str, cpu: &str| {
        w.run(&[
            "check",
            "main.prvb",
            "--target",
            target,
            "--target-cpu",
            cpu,
        ])
    };
    let (linux, arm) = ("x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu");
    for (cpu, accepted) in [("x86-64", true), ("x86-64-v2", true), ("x86-64-v3", false)] {
        let out = check(linux, cpu);
        assert_eq!(out.status.success(), accepted, "{cpu}: {}", text(&out));
    }
    let out = check(arm, "x86-64-v3");
    let message = "`x86-64-v3` is a processor for x86_64, not for `aarch64-unknown-linux-gnu`";
    assert!(text(&out).contains(message), "{}", text(&out));
    for (cpu, accepted) in [("generic", true), ("apple-m1", true), ("x86-64", false)] {
        let out = check(arm, cpu);
        assert_eq!(out.status.success(), accepted, "{cpu}: {}", text(&out));
    }
    if cfg!(all(target_arch = "x86_64", target_os = "linux")) {
        let build = ["build", "main.prvb", "--profile=release"];
        success(w.run(&build));
        let out = w.run(&[&build[..], &["--target-cpu=x86-64-v3"]].concat());
        assert!(!out.status.success() && text(&out).contains("P0200"));
    }
}

#[test]
fn target_cpu_is_refused_where_llvm_generates_no_code() {
    let w = Workspace::new();
    w.write("main.prvb", "fn main() {}");
    for args in [
        &["build", "main.prvb", "--backend=llvm", "--emit=header"][..],
        &["build", "main.prvb", "--backend=cranelift"],
        &["build", "main.prvb", "--backend=c"],
    ] {
        let out = w.run(&[args, &["--target-cpu=native"]].concat());
        assert!(!out.status.success());
        let message = "--target-cpu applies only when LLVM generates code";
        assert!(text(&out).contains(message), "{}", text(&out));
    }
    let out = w.run(&["build", "main.prvb", "--backend=llvm", "--target-cpu=bogus"]);
    assert!(!out.status.success());
    let message = "unknown target CPU \"bogus\"; use one of x86-64, x86-64-v2, x86-64-v3, x86-64-v4, generic, apple-m1, native";
    assert!(text(&out).contains(message), "{}", text(&out));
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
    ws.write("checked.json", &accepted.stdout);
    success(ws.run(&["check", "--core", "checked.json"]));
    let functions = program["program"]["fns"].as_array().unwrap();
    let impossible = functions
        .iter()
        .find(|f| {
            f[0].as_str()
                .is_some_and(|n| n.ends_with("::impossible") || n == "impossible")
        })
        .unwrap();
    assert_eq!(impossible[1]["params"], json!([]));
    assert_eq!(impossible[1]["needs"].as_array().unwrap().len(), 1);
    let entry = program["main"].clone();
    let bodies = program["program"]["bodies"].as_array_mut().unwrap();
    let main = bodies.iter_mut().find(|f| f[0] == entry).unwrap();
    main[1] = json!({"absurd":{"t":{"var":{"x":"p"}}}});
    ws.write("forged.json", serde_json::to_vec(&program).unwrap());
    let rejected = ws.run(&["check", "--core", "forged.json"]);
    assert_eq!(rejected.status.code(), Some(1));
    assert!(
        text(&rejected).contains("the term does not prove False"),
        "{}",
        text(&rejected)
    );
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
fn statement() -> u32 needs(&Abort) { abort!(); }
fn initializer() -> u32 needs(&Abort) { let x: u32 = abort!(); }
fn result() -> u32 needs(&Abort) { return abort!(); }
fn identity(x: u32) -> u32 { x }
fn argument() -> u32 needs(&Abort) { identity(abort!()) }
fn main() -> u32 needs(Abort) {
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
    let args = ["check", "--pointer-width", "32", "--endian", "big"];
    success(w.run(&args));
}

/// `cfg.predicate`: facts are the selected target's, never the host's. One
/// workspace checks for one target after another, so no kept result of one
/// may answer for the next.
#[test]
fn cfg_facts_are_those_of_the_target_named() {
    let w = Workspace::new();
    fs::create_dir_all(w.0.join("app/src")).unwrap();
    fs::create_dir_all(w.0.join("arm/src")).unwrap();
    w.write("arm/Proverb.toml", "[package]\nname = \"arm\"\n");
    w.write("arm/src/lib.prvb", "pub fn word() -> u32 { 4u32 }");
    w.write(
        "app/Proverb.toml",
        "[package]\nname = \"app\"\n\
         [target.'cfg(target_arch = \"aarch64\")'.dependencies]\n\
         arm = { path = \"../arm\" }\n",
    );
    let facts = |triple: &str| match triple {
        "x86_64-unknown-linux-gnu" => {
            r#"target_arch = "x86_64", target_os = "linux", target_vendor = "unknown",
               target_env = "gnu", target_feature = "sse2", not(target_feature = "neon"), unix"#
        }
        "aarch64-apple-darwin" => {
            r#"target_arch = "aarch64", target_os = "macos", target_vendor = "apple",
               target_env = "", target_feature = "neon", not(target_feature = "sse2"), unix"#
        }
        _ => {
            r#"target_arch = "x86", target_os = "windows", target_vendor = "pc",
               target_env = "msvc", target_has_atomic = "64", not(unix), windows,
               target_has_atomic = "ptr", target_pointer_width = "32""#
        }
    };
    let triples = [
        "x86_64-unknown-linux-gnu",
        "aarch64-apple-darwin",
        "i686-pc-windows-msvc",
    ];
    for expected in triples {
        // the body holds for one target and is a type error for the others
        w.write(
            "app/src/lib.prvb",
            format!(
                "#[cfg(all({facts}))] pub fn word() -> u32 {{ 8u32 }}\n\
                 #[cfg(not(all({facts})))] pub fn word() -> u32 {{ true }}\n\
                 #[cfg(target_arch = \"aarch64\")] pub fn other() -> u32 {{ arm::word() }}\n",
                facts = facts(expected)
            ),
        );
        for triple in triples.iter().chain(&triples) {
            let output = w.run(&["check", "--target", triple, "app"]);
            if *triple == expected {
                success(output);
            } else {
                assert!(!output.status.success(), "{expected} under {triple}");
                assert!(text(&output).contains("P0200"), "{}", text(&output));
            }
        }
    }
    let unknown = w.run(&["check", "--target", "x86_64-unknown-plan9", "app"]);
    assert_eq!(unknown.status.code(), Some(2));
    assert!(text(&unknown).contains("does not know the target `x86_64-unknown-plan9`"));
}

/// Facts of another target must never select the code of a program that is
/// made for this machine.
#[test]
fn only_a_c_compiler_builds_for_another_target() {
    let w = Workspace::new();
    w.write("main.prvb", "fn main() -> u32 { 0u32 }");
    // the same pointers, byte order and C types as x86-64 Linux
    let other = if cfg!(target_vendor = "apple") {
        "x86_64-unknown-linux-gnu"
    } else {
        "aarch64-apple-darwin"
    };
    let run = |args: &[&str], cc: Option<&str>| {
        let mut command = w.command(args);
        command.args(["--target", other, "main.prvb"]);
        match cc {
            Some(cc) => command.env("CC", cc),
            None => command.env_remove("CC"),
        };
        command.output().unwrap()
    };
    for (args, reason) in [
        (&["run"][..], "cannot run here"),
        (
            &["build", "--backend", "cranelift"],
            "only for this machine",
        ),
        (&["build", "--backend", "llvm"], "only for this machine"),
        (&["build", "--backend", "c"], "set CC to one"),
        (
            &["build", "--backend", "c", "--emit", "obj"],
            "set CC to one",
        ),
    ] {
        let output = run(args, None);
        assert_eq!(output.status.code(), Some(2), "{args:?}");
        assert!(text(&output).contains(reason), "{}", text(&output));
    }
    success(run(&["check"], None));
    success(run(&["build", "--emit", "c", "-o", "out.c"], None));
    success(run(&["build", "--backend", "c"], Some("cc")));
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
    let args = ["run", "--aot", "--backend", backend, "--timings"];
    let cold = w.run(&args);
    assert_eq!(cold.status.code(), Some(3), "{}", text(&cold));
    assert!(
        text(&cold).contains("0 reused, 2 recomputed"),
        "{}",
        text(&cold)
    );
    // One for each file with a function that `main` reaches.
    let objects = match backend {
        "cranelift" => reuse_counts(&cold, "native-object").1,
        _ => 0,
    };
    let warm = w.run(&args);
    assert_eq!(warm.status.code(), Some(3), "{}", text(&warm));
    assert_reuse(&warm, "parse-files", 0, 2);
    assert_reuse(&warm, "module-signatures", 2, 0);
    assert_reuse(&warm, "typed-body", 3, 0);
    if backend == "cranelift" {
        assert_eq!(objects, 2, "{}", text(&cold));
        assert_reuse(&warm, "native-object", objects, 0);
    }

    w.write("src/support.prvb", support(7));
    let changed = w.run(&args);
    assert_eq!(changed.status.code(), Some(7), "{}", text(&changed));
    assert_reuse(&changed, "typed-body", 2, 1);
    if backend == "cranelift" {
        assert_reuse(&changed, "native-object", objects - 1, 1);
        assert_reuse(&changed, "native-functions", 1, 1);
    }
    let alternate = w.run(&["run", "--backend", backend, "--cfg", "alternate"]);
    assert_eq!(alternate.status.code(), Some(9), "{}", text(&alternate));
    let restored = w.run(&args);
    assert_eq!(restored.status.code(), Some(7), "{}", text(&restored));

    let mut damaged = 0;
    for shard in fs::read_dir(w.0.join(DATABASE)).unwrap() {
        let shard = shard.unwrap().path();
        if shard.is_dir() {
            for file in fs::read_dir(shard).unwrap() {
                fs::write(file.unwrap().path(), "corrupt").unwrap();
                damaged += 1;
            }
        }
    }
    assert!(damaged > 0);
    let rebuilt = w.run(&args);
    assert_eq!(rebuilt.status.code(), Some(7), "{}", text(&rebuilt));
    assert_reuse(&rebuilt, "typed-body", 0, 3);
    // It begins a new database for the results of this build.
    let warm = w.run(&args);
    assert_eq!(warm.status.code(), Some(7), "{}", text(&warm));
    assert_reuse(&warm, "typed-body", 3, 0);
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
    write_signature(1);
    let rejected = check();
    assert!(!rejected.status.success(), "{}", text(&rejected));
    assert!(
        text(&rejected).contains("error[P0312]")
            && text(&rejected).contains("dependency::value(1u32)"),
        "{}",
        text(&rejected)
    );

    write_signature(2);
    let restored = success(check());
    assert_reuse(&restored, "typed-body", typed, 0);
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
    stage_counts(&text(output), stage)
        .next()
        .unwrap_or_else(|| panic!("missing {stage} in {}", text(output)))
}

fn stage_counts<'a>(log: &'a str, stage: &'a str) -> impl Iterator<Item = (usize, usize)> + 'a {
    log.lines().filter_map(move |line| {
        let fields: Vec<_> = line.split_whitespace().collect();
        match fields.as_slice() {
            [name, reused, "reused,", recomputed, "recomputed"] if *name == stage => {
                Some((reused.parse().unwrap(), recomputed.parse().unwrap()))
            }
            _ => None,
        }
    })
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
    let value = "pub fn value(x: u32) -> u32 { x.wrapping_add(16u32) }\n";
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
        "pub fn value(y: u32) -> u32 { y.wrapping_add(16u32) }\n\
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
                "pub fn parse(x: u32) -> u32 {{ x.wrapping_add(1u32) }}\n\
                 pub fn twice(x: u32) -> u32 {{ {twice} }}\n\
                 #[cfg(test)] mod tests {{ use crate::parse;\n\
                 #[test] fn one() needs(Abort) {{ assert(parse(1u32) == 2u32); }} }}\n"
            ),
        )
    };
    lib("parse(parse(x))");
    let dev = success(w.run(&["check", "--timings"]));
    let (_, typed) = reuse_counts(&dev, "typed-body");
    // the test and the function that runs it are checked, nothing else, and
    // the library is not checked again without them
    let test = success(w.run(&["test", "--no-run", "--timings"]));
    assert_eq!(
        stage_counts(&text(&test), "typed-body").collect::<Vec<_>>(),
        [(typed, 2)]
    );
    // the dev build's entries are still there
    lib("parse((parse(x)))");
    assert_reuse(
        &success(w.run(&["check", "--timings"])),
        "typed-body",
        typed - 1,
        1,
    );
}

/// The database keeps the result of every text within its size budget
/// (RFC 0056, R4).
#[test]
fn the_database_forgets_what_goes_over_its_budget() {
    for budget in [None, Some("1")] {
        let w = Workspace::new();
        fs::create_dir(w.0.join("src")).unwrap();
        w.write("Proverb.toml", "[package]\nname = \"budget\"\n");
        let lib = |twice: &str| {
            w.write(
                "src/lib.prvb",
                format!(
                    "pub fn parse(x: u32) -> u32 {{ x.wrapping_add(1u32) }}\n\
                     pub fn twice(x: u32) -> u32 {{ {twice} }}\n"
                ),
            )
        };
        let check = || {
            let mut command = w.command(&["check", "--timings"]);
            if let Some(budget) = budget {
                command.env("PROVERB_CACHE_BUDGET", budget);
            }
            reuse_counts(&success(command.output().unwrap()), "typed-body")
        };
        lib("parse(parse(x))");
        let (_, typed) = check();
        lib("parse((parse(x)))");
        let kept = |rows| if budget.is_none() { rows } else { 0 };
        assert_eq!(check(), (kept(typed - 1), typed - kept(typed - 1)));
        lib("parse(parse(x))");
        assert_eq!(check(), (kept(typed), typed - kept(typed)));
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
    // Changed tree positions invalidate only the edited file's signatures.
    assert_reuse(
        &success(check()),
        "module-signatures",
        modules_already_cached + modules_recomputed - 1,
        1,
    );
}

#[test]
fn warm_signatures_reuse_only_body_edits_that_preserve_positions() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"headers\"\n");
    let check = |source: &str| {
        w.write("src/lib.prvb", source);
        success(w.run(&["check", "--verify-incremental", "--timings"]))
    };
    let first = check("fn value() -> u32 { 1u32 } fn next() {}");
    assert_reuse(&first, "module-signatures", 0, 1);
    let edited = check("fn value() -> u32 { 2u32 } fn next() {}");
    assert_reuse(&edited, "module-signatures", 1, 0);
    assert_reuse(&edited, "typed-body", 1, 1);
    for source in [
        "fn value() -> u32 { 22u32 } fn next() {}",
        "fn value() -> u64 { 22u64 } fn next() {}",
        "fn outer() -> u32 { fn nested() -> u32 { 1u32 } nested() }",
        "fn outer() -> u32 { fn nested() -> u32 { 2u32 } nested() }",
    ] {
        assert_reuse(&check(source), "module-signatures", 0, 1);
    }
    w.write("src/lib.prvb", "fn value() -> u32 { 2u64 } fn next() {}");
    let bad = w.run(&["check", "--verify-incremental", "--timings"]);
    assert!(!bad.status.success());
    assert!(text(&bad).contains("P0200"), "{}", text(&bad));
    assert_reuse(&bad, "module-signatures", 1, 0);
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
    let source = include_str!("../../elab/tests/charter-laws.prvb").replace(
        "fn main() -> u32 { 42 }",
        include_str!("../../elab/tests/deed-proof-runtime.prvb"),
    );
    w.write("src/main.prvb", &source);
    for profile in ["dev", "release"] {
        let result = w.run(&["run", "--backend", "cranelift", "--profile", profile]);
        assert_eq!(result.status.code(), Some(42), "{}", text(&result));
    }
    // Equal contents do not identify two distinct assets.
    for (bad, message) in [
        (source.replace("observe(at,", "let (other, _unused) = Share::create(R::empty(), R::valid_empty());\n    observe(other,"), "expected `Share<R, other,"),
        (source.replace("prove(R::valid(R::empty())) by valid", "prove(false) by valid"), "the term does not have the expected logical type"),
    ] {
        w.write("src/main.prvb", bad);
        let out = w.run(&["check"]);
        assert_eq!(out.status.code(), Some(1), "{}", text(&out));
        assert!(text(&out).contains("error[P0200]") && text(&out).contains(message), "{}", text(&out));
    }
}

#[test]
fn warm_source_proofs_replay_after_runtime_edits_and_observe_opened_bodies() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"replay\"\n");
    w.write(
        "src/lib.prvb",
        "mod laws; mod edits; #[test] fn report() {}",
    );
    w.write("src/edits.prvb", "pub fn value() -> u32 { 1u32 }");
    let law = |definition: &str| {
        w.write(
            "src/laws.prvb",
            format!(
                "use std::proof::Goal;\n\
                 logic fn same(n: Nat) -> Nat {{ {definition} }}\n\
                 logic fn law(n: Nat) -> @(same(n) === n) {{ prove!(same(n) === unfold!(same(n))) }}\n\
                 fn proven(n: u32) -> (r: u32) gives(@(r === same(n))) {{\n\
                     let known: @(same(n) === n) = prove!(_) by |g: Goal| g.open(names!(same)).check(); n\n\
                 }}"
            ),
        );
    };
    let command = w.command(&["test", "--session", "--timings", "--verify-incremental"]);
    let (mut child, mut request) = live_session(command, w.0.join("log"));
    law("n");
    let (events, cold) = request();
    assert_eq!(cold["success"], true, "{events:?}");
    w.write("src/edits.prvb", "pub fn value() -> u32 { 2u32 }");
    let (events, warm) = request();
    assert_eq!(warm["success"], true, "{events:?}");
    let stages = warm["stages"].as_array().unwrap();
    assert_eq!(revision_counts(stages, "admitted-logic"), [(1, 0); 2]);
    for stage in ["elaborated-decl", "checked-body"] {
        let counts = revision_counts(stages, stage);
        assert_eq!(counts.len(), 2);
        assert!(
            counts.iter().all(|&(hits, work)| hits > 0 && work == 1),
            "{stage} {counts:?}"
        );
    }
    law("n + 1");
    let (events, stale) = request();
    assert_eq!(stale["success"], false, "{events:?}");
    assert!(
        events
            .iter()
            .any(|e| e["file"].as_str().is_some_and(|f| f.ends_with("laws.prvb"))),
        "{events:?}"
    );
    assert!(revision_counts(stale["stages"].as_array().unwrap(), "erased-instance").is_empty());
    law("n");
    let (events, repaired) = request();
    assert_eq!(repaired["success"], true, "{events:?}");
    drop(request);
    assert!(child.wait().unwrap().success());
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
    // Only a's body changes, leaving ordinary, b and both report bridges
    // intact. The tests only add to the library, so it has no other check.
    assert_eq!(
        stage_counts(&log, "typed-body").collect::<Vec<_>>(),
        [(4, 1)],
        "{log}"
    );
    assert_eq!(log.matches("chapter13-check").count(), 1, "{log}");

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
            "mod support;\n#[test] fn a() needs(Abort) {{ assert(support::value() == 7usize); }}\n\
         #[test] fn b() -> Result<(), u32> {{ Err({code}u32) }}"
        )
    };
    w.write("src/lib.prvb", source(21));
    w.write(
        "src/support.prvb",
        "fn size(s: &str) -> usize { s.len() } pub fn value() -> usize { size(\"1234567\") }",
    );
    let first = success(w.run(&["test", "--aot", "--timings", "a", "--", "--exact"]));
    assert_eq!(first.stdout, b"test a ... ok\n");
    let (_, focused_compiled) = reuse_counts(&first, "native-functions");
    let warm = success(w.run(&["test", "--aot", "--timings", "a", "--", "--exact"]));
    assert_eq!(warm.stdout, b"test a ... ok\n");
    assert_reuse(&warm, "test-executable", 1, 0);
    w.write("src/lib.prvb", source(22));
    let unchanged = success(w.run(&["test", "--aot", "--timings", "a", "--", "--exact"]));
    assert_eq!(unchanged.stdout, first.stdout);
    assert_eq!(reuse_counts(&unchanged, "native-object").1, 0);
    assert_reuse(&unchanged, "test-link", 1, 0);
    let second = w.run(&["test", "--aot", "--timings", "b", "--", "--exact"]);
    assert!(!second.status.success());
    assert_eq!(second.stdout, b"test b ... FAILED (error code 22)\n");
    assert_reuse(&second, "test-launcher", 1, 0);
    assert_reuse(&second, "test-link", 0, 1);
    let suite = w.run(&["test", "--aot", "--timings"]);
    assert!(!suite.status.success());
    assert_eq!(
        suite.stdout,
        b"test a ... ok\ntest b ... FAILED (error code 22)\n"
    );
    fs::remove_dir_all(w.0.join("target/proverb-cache")).unwrap();
    let cold_suite = w.run(&["test", "--aot", "--timings"]);
    assert_eq!(cold_suite.stdout, suite.stdout);
    assert!(
        reuse_counts(&cold_suite, "native-functions").1 > focused_compiled,
        "{}",
        text(&cold_suite)
    );
    let from_suite = w.run(&["test", "--aot", "--timings", "b", "--", "--exact"]);
    assert!(!from_suite.status.success());
    assert_eq!(from_suite.stdout, second.stdout);
    assert_reuse(&from_suite, "test-executable", 1, 0);
    assert!(
        !text(&from_suite).contains("codegen-cranelift"),
        "{}",
        text(&from_suite)
    );
    w.write("src/lib.prvb", source(23));
    let edited = w.run(&["test", "--aot", "--timings", "b", "--", "--exact"]);
    assert!(!edited.status.success());
    assert_eq!(edited.stdout, b"test b ... FAILED (error code 23)\n");
    assert_reuse(&edited, "test-link", 0, 1);
    let release = success(w.run(&["test", "--profile", "release", "a", "--", "--exact"]));
    assert_eq!(release.stdout, first.stdout);
}

#[test]
fn test_assertion_location_follows_execution_across_edits() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname=\"assertions\"\n");
    let source = r#"fn check_branch<T: Copy>(c: bool, _value: T) needs(&Abort) {
    if c {
        assert(!c);
    } else {
        assert(c);
    }
}
fn flip(x: &mut bool) -> bool { x = !x; x }
#[test] fn branch() needs(Abort) { check_branch(true, 4u32); }
#[test] fn once() needs(Abort) {
    let mut bit = false;
    assert(flip(&mut bit));
    assert(bit);
}
#[test] fn explicit() needs(Abort) { abort!(); }
"#;
    let reports = |flags: &[&str], line: usize, expression: &str| {
        let out = w.run(
            &[
                &["test", "--json", "--verify-incremental", "--timings"],
                flags,
            ]
            .concat(),
        );
        assert_eq!(out.status.code(), Some(1), "{}", text(&out));
        assert!(!text(&out).contains("jitter-fallback"), "{}", text(&out));
        let rows: Vec<_> = serde_json::Deserializer::from_slice(&out.stdout)
            .into_iter::<Value>()
            .map(|r| r.unwrap())
            .filter(|r| r["event"] == "finished")
            .collect();
        let get = |name: &str| {
            rows.iter()
                .find(|r| r["name"] == name)
                .unwrap_or_else(|| panic!("missing {name} in {}", text(&out)))
        };
        let report = get("branch");
        assert_eq!(report["status"], "failed", "{report}");
        let site = &report["assertion"];
        assert!(
            site["file"]
                .as_str()
                .is_some_and(|s| s.ends_with("src/lib.prvb")),
            "{report}"
        );
        assert_eq!(site["line"], line, "{report}");
        assert_eq!(site["column"], 9, "{report}");
        assert_eq!(site["expression"], expression, "{report}");
        assert_eq!(get("explicit")["status"], "failed");
        assert!(get("explicit").get("assertion").is_none());
        assert_eq!(get("once")["status"], "ok");
    };
    w.write("src/lib.prvb", source);
    let text_out = w.run(&["test"]);
    assert_eq!(text_out.status.code(), Some(1), "{}", text(&text_out));
    assert!(
        text(&text_out).contains("src/lib.prvb:3:9: assertion failed: assert(!c)"),
        "{}",
        text(&text_out)
    );
    reports(&[], 3, "assert(!c)");
    reports(&["--release"], 3, "assert(!c)");
    #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
    reports(&["--jit", "--release"], 3, "assert(!c)");
    // A whitespace-only edit can reuse every lowered instance. A
    // position cached in native code would point at the wrong line.
    let command = w.command(&[
        "test",
        "--session",
        "--timings",
        "--verify-incremental",
        "branch",
    ]);
    let (mut child, mut request) = live_session(command, w.0.join("log"));
    let (cold, _) = request();
    assert!(cold.iter().any(|r| r["assertion"]["line"] == 3), "{cold:?}");
    w.write("src/lib.prvb", format!("// shifted\n{source}"));
    let (warm, revision) = request();
    assert!(warm.iter().any(|r| r["assertion"]["line"] == 4), "{warm:?}");
    let counts = revision_counts(revision["stages"].as_array().unwrap(), "erased-instance");
    assert!(
        !counts.is_empty() && counts.iter().all(|(_, work)| *work == 0),
        "{counts:?}"
    );
    drop(request);
    assert_eq!(child.wait().unwrap().code(), Some(1));
    reports(&[], 4, "assert(!c)");
    #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
    reports(&["--jit", "--release"], 4, "assert(!c)");
    let changed = source.replace("check_branch(true, 4u32)", "check_branch(false, 4u32)");
    w.write("src/lib.prvb", changed);
    reports(&[], 5, "assert(c)");
    reports(&["--release"], 5, "assert(c)");
    #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
    reports(&["--jit", "--release"], 5, "assert(c)");
}

#[test]
fn unit_tests_use_cfg_and_require_a_normal_exit_and_report() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname=\"harness\"\n");
    w.write(
        "src/lib.prvb",
        "#[test]\nfn aborts() needs(Abort) { assert(false); }\n\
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
        "#[test]\nfn aborts() needs(Abort) { assert(false); }\n\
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
        .command(&[
            "test",
            "--aot",
            "--",
            "--test-threads",
            "2",
            "--timeout",
            "2s",
        ])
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
            w.command(&["test", "--aot", "passes", "--", flag])
                .env("CC", &cc)
                .env("PROVERB_TEST_PASS_ONLY", "1")
                .output()
                .unwrap(),
        );
        assert!(String::from_utf8_lossy(&visible.stdout).contains("hidden passing output"));
    }

    let output = w
        .command(&["test", "--aot", "passes"])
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
fn into_iterator_preserves_progress_and_count_requires_abort() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"range_count\"\n");
    let source = r#"
use std::IntoIterator;
fn convert<I: IntoIterator>(x: I) -> I::IntoIter {
    <I as std::IntoIterator>::into_iter(x)
}
fn main() -> u32 {
    let mut it = 2u32..6u32;
    let _ = it.next();
    match convert(it).checked_count() {
        Some(3usize) => {},
        _ => return 1,
    }
    match (4u8..4u8).checked_count() {
        Some(0usize) => 42,
        _ => 2,
    }
}
"#;
    w.write("src/main.prvb", source);
    let out = w.run(&["run", "--backend", "c"]);
    assert_eq!(out.status.code(), Some(42), "{}", text(&out));

    w.write(
        "src/main.prvb",
        "fn f() -> usize { (0u32..8u32).count() } fn main() {}",
    );
    let bad = w.run(&["check"]);
    assert!(
        !bad.status.success() && text(&bad).contains("Abort"),
        "{}",
        text(&bad)
    );
    w.write(
        "src/main.prvb",
        "fn main() -> u32 needs(Abort) {
            if (1u32..5u32).count() == 4usize { 42 } else { 1 }
        }",
    );
    let out = w.run(&["run", "--backend", "c"]);
    assert_eq!(out.status.code(), Some(42), "{}", text(&out));
}

#[test]
fn into_iterator_is_a_public_name_for_the_same_owning_conversion() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"iteration\"\n");
    let source = r#"use std::IntoIterator;
use std::iter::{Consume, Iterator};
use std::option::Option;
use std::logical::ModelOf;
struct Values {}
pub struct Cursor {}
impl Iterator for Cursor {
    type Item = u32;
    type Needs = ();
    type NeedsMut = ();
    logic fn step(b: ModelOf<Self>, item: ModelOf<Option<u32>>, a: ModelOf<Self>) -> Prop {
        item === Option::None && a === b
    }
    logic fn within(o: ModelOf<Self>, n: ModelOf<Self>) -> Prop { o === n }
    logic fn within_start(o: ModelOf<Self>) -> @(unfold!(Self::within(o, o))) { _ }
    logic fn within_step(o: ModelOf<Self>, b: ModelOf<Self>, item: ModelOf<Option<u32>>,
        a: ModelOf<Self>, w: @(unfold!(Self::within(o, b))), s: @(unfold!(Self::step(b, item, a))))
        -> @(unfold!(Self::within(o, a))) { _ }
    fn next(&mut self) -> (item: Option<u32>) needs(&(), &mut ())
        gives(@(unfold!(Self::step(self, item, final!(self))))) { Option::None }
}
impl IntoIterator for Values {
    type IntoIter = Cursor;
    fn into_iter(self) -> Cursor { Cursor {} }
}
fn convert(v: Values) -> Cursor { <Values as Consume>::into_iter(v) }
fn visit(v: Values) { for n in v.into_iter() { let item: u32 = n; } }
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

// The generated identifier cannot replace or call a user declaration.
fn proverb_test_bridge_0() -> u32 { 42u32 }

#[test] fn a_aborts() needs(Abort) { abort!(); }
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

    // Termination::report has no Abort requirement. Granting the test
    // an entry root must not grant it to the trait implementation.
    w.write(
        "src/lib.prvb",
        r#"
use std::test::{Report, Termination};
struct Aborts {}
impl Termination for Aborts {
    fn report(self) -> Report { abort!(); }
}
#[test] fn bad() -> Aborts needs(Abort) { Aborts {} }
"#,
    );
    let denied = w.run(&["test", "--", "--list"]);
    assert!(
        !denied.status.success() && text(&denied).contains("P0224"),
        "{}",
        text(&denied)
    );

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
        #[test] fn aborts() needs(Abort) { assert(false); }\n\
        #[test] fn later_in_unit_target() {}\n",
    );
    w.write(
        "tests/integration.prvb",
        "#[test] fn integration() needs(Abort) { assert(suite::value() == 1u32); }",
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
            Renamed().wrapping_add(value())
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
        r#"use std::perm::{Asset as Address, Share as Inventory};

#[derive(!Discard)]
pub struct Packet {
    place: Address<Piece>,
    stake: Piece,
    share: Inventory<Piece, place, stake>,
    value: u32,
}

pub fn new(value: u32) -> Packet {
    let (place, share) = Inventory::create(Piece::empty(), Piece::valid_empty());
    let packet = Packet { place, stake: Piece::empty(), share, value };
    packet
}

pub fn read(packet: Packet) -> u32 {
    let Packet { place, stake, share, value } = packet;
    let valid = Inventory::validate(&share);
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
    let out = w.run(&["run", "app"]);
    assert_eq!(out.status.code(), Some(42), "{}", text(&out));

    let unpacked = client.replace(
        "    read(output)",
        "    let Renamed { place, stake, share, value } = output;\n    value",
    );
    w.write("app/src/main.prvb", &unpacked);
    let rejected = w.run(&["check", "app"]);
    assert!(!rejected.status.success());
    let diagnostic = text(&rejected);
    assert!(
        diagnostic.contains("P0204") && diagnostic.contains("the field `share` of `Packet`"),
        "{diagnostic}"
    );

    let public_provider = provider
        .replace("enum Piece", "pub enum Piece")
        .replace("    place: Address", "    pub place: Address")
        .replace("    stake: Piece,", "    pub stake: Piece,")
        .replace("    share: Inventory", "    pub share: Inventory")
        .replace("    value: u32,", "    pub value: u32,");
    let constructed = unpacked
        .replace(
            "use parcel::{Packet as Renamed, new, read};",
            "use parcel::{Packet as Renamed, Piece};\nuse std::perm::{Charter, Share};",
        )
        .replace(
            "    let input = new(42);",
            "    let (place, share) = Share::create(Piece::empty(), Piece::valid_empty());\n    let input = Renamed { place, stake: Piece::empty(), share, value: 42 };",
        );
    w.write("provider/src/lib.prvb", public_provider);
    w.write("app/src/main.prvb", &constructed);
    success(w.run(&["check", "app"]));
    let out = w.run(&["run", "app"]);
    assert_eq!(out.status.code(), Some(42), "{}", text(&out));

    let stale = constructed.replace(
        "    let input = Renamed { place, stake: Piece::empty(), share, value: 42 };",
        "    let (other, other_deed) = Share::create(Piece::empty(), Piece::valid_empty());\n    let input = Renamed { place: other, stake: Piece::empty(), share, value: 42 };",
    );
    w.write("app/src/main.prvb", stale);
    let rejected = w.run(&["check", "app"]);
    assert!(!rejected.status.success());
    let diagnostic = text(&rejected);
    assert!(
        diagnostic.contains("P0312") && diagnostic.contains("the asset of `share`"),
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
            before.wrapping_add(nested).wrapping_add(exposed())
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

/// The same rule for types that no crate declares.
#[test]
fn trait_methods_on_arrays_select_the_element_and_length_through_a_borrow() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        r#"
trait One {
    fn one(&self) -> u32;
}
impl<const N: usize> One for [u8; N] {
    fn one(&self) -> u32 { if N == 2 { 21 } else { 5 } }
}
trait Other {
    fn one(&self) -> u32;
}
impl<const N: usize> Other for [u32; N] {
    fn one(&self) -> u32 { 4 }
}
fn read(a: &[u8; 2]) -> u32 { a.one() }
fn main() -> u32 {
    let a: [u8; 2] = [0, 1];
    if a.one() == 21 && read(&a) == 21 { 42 } else { 0 }
}
"#,
    );
    for backend in backends() {
        let run = w.run(&["run", "--backend", backend, "main.prvb"]);
        assert_eq!(run.status.code(), Some(42), "{}", text(&run));
    }
}

#[test]
fn trait_methods_of_primitive_types_require_lexical_access() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"methods\"\n");
    let check = |body: &str| {
        let mut declarations = "mod values {
            pub trait A { fn n(&self) -> u32; }
            pub trait B { fn n(&self) -> u32; }
        "
        .to_string();
        for ty in ["u64", "bool", "char"] {
            for name in ["A", "B"] {
                declarations +=
                    &format!("impl {name} for {ty} {{ fn n(&self) -> u32 {{ 1u32 }} }}\n");
            }
        }
        w.write("src/lib.prvb", format!("{declarations} }}\n{body}"));
        w.run(&["check"])
    };
    for ty in ["u64", "bool", "char"] {
        let read = format!("fn read(d: {ty}) -> u32 {{ d.n() }}");
        let missing = check(&read);
        assert!(!missing.status.success(), "{ty}");
        assert!(
            text(&missing).contains("is not in scope for method"),
            "{ty}: {}",
            text(&missing)
        );
        success(check(&format!("use crate::values::A as _; {read}")));
        let ambiguous = check(&format!("use crate::values::{{A as _, B as _}}; {read}"));
        assert!(!ambiguous.status.success(), "{ty}");
        assert!(
            text(&ambiguous).contains("2 methods named `n`"),
            "{ty}: {}",
            text(&ambiguous)
        );
    }
    // `Type::name` prefers a trait in scope, and needs none
    let path = "fn read(d: u64) -> u32 { u64::n(&d) }";
    success(check(&format!("use crate::values::A as _; {path}")));
    let unimported = check(path);
    assert!(
        text(&unimported).contains("2 methods named `n`"),
        "{}",
        text(&unimported)
    );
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
            value.wrapping_add(a::b::value()).wrapping_add(other.value)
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
            Choose::n(&s).wrapping_add(<S as values::B>::n(&s))
                .wrapping_add(values::Family<u32>::keep(&s, 4u32)).wrapping_add(forward(&s))
        }
    ";
    w.write("src/main.prvb", source);
    let result = w.run(&["run"]);
    assert_eq!(result.status.code(), Some(12), "{}", text(&result));

    w.write(
        "src/main.prvb",
        source.replace("Choose::n(&s).", "Choose::n(s)."),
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
fn local_type_dumps_still_check_the_chapter13_program() {
    let w = Workspace::new();
    for manifest in [false, true] {
        let (file, input) = if manifest {
            fs::create_dir(w.0.join("src")).unwrap();
            w.write("Proverb.toml", "[package]\nname = \"typed\"\n");
            ("src/lib.prvb", ".")
        } else {
            ("sample.prvb", "sample.prvb")
        };
        for (condition, valid) in [("true", true), ("false", false)] {
            w.write(
                file,
                format!("fn read(x: u32) -> u32 {{ let copied = x; prove!({condition}) by compute; copied }}"),
            );
            let plain = w.run(&["check", input]);
            let explicit = w.run(&["check", "--types", input]);
            assert!(String::from_utf8_lossy(&explicit.stdout).contains("copied: u32"));
            for output in [plain, explicit] {
                assert_eq!(output.status.success(), valid, "{}", text(&output));
                if !valid {
                    assert!(text(&output).contains("P0312"), "{}", text(&output));
                }
            }
        }
    }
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
    fn succeeds() needs(Abort) { assert(answer() == 42u32); }

    #[test]
    fn fails() -> TestResult { expect(answer() == 3u32) }

    #[test(ignore)]
    fn ignored() needs(Abort) { abort!(); }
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
        for detail in [message, "app -> sensors -> board_hal", "rand"] {
            assert!(reason.contains(detail), "{reason}");
        }
    };
    let clean = "pub fn sample() -> u32 { 42u32 }";
    let trusted = r#"
import c "stdlib.h" { trusted "matches the documented rand interface" fn rand() -> i32; }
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
    let (reused, recomputed) = reuse_counts(&warm, "typed-body");
    assert!(reused >= 3, "{}", text(&warm));
    assert_eq!(recomputed, 0, "{}", text(&warm));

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
    import c "stdlib.h" { trusted "matches the documented rand interface" fn rand() -> i32; }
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

/// `foreign.report`: the header says above each function what its caller
/// promises, and the trust report has the same words for each function that C
/// may call, by its name or its address.
#[test]
fn the_header_and_the_report_say_what_a_caller_promises() {
    let w = Workspace::new();
    w.write(
        "list.h",
        "struct list; void list_free(struct list *v, void *ctx, \
         void (*done)(void *, const unsigned char *));",
    );
    w.write(
        "main.prvb",
        r#"
use std::ffi::{CStr, Foreign};
use std::perm::{Abort, Globals, Heap};

import c "list.h" {
    pub struct list { pub len: Nat }
    trusted "ends the list, and calls done once with the same ctx"
    fn list_free<C>(v: Foreign<list>, ctx: &mut C, done: extern fn(&mut C, &u8));
}

pub struct Parser { count: u32 }
#[derive(Copy)]
pub extern struct Key { letter: char, n: u32 }

pub extern fn mix(x: u32, y: bool) -> u32 { if y { x } else { 0 } }
pub extern fn fill(_out: &mut [u32], _from: &[u32], _name: &str, _c: &CStr) { }
pub extern fn first(v: &[u8]) -> &[u8] { &v }
pub extern fn slot(n: &mut u32, _k: Key) -> &mut u32 { &mut n }
pub extern fn look(_p: &Parser, _v: &list) needs(&Abort, &Globals) { }
extern fn seen(_n: &mut u32, _x: &u8) { }
extern fn never(_n: &mut u32) { }
pub extern fn finish(v: Foreign<list>, n: &mut u32) needs(Heap) { list_free(v, &mut n, seen) }
"#,
    );
    success(w.run(&[
        "build",
        "--emit",
        "header",
        "-o",
        "out.h",
        "--trust-report",
        "report.json",
        "main.prvb",
    ]));
    let header = fs::read_to_string(w.0.join("out.h")).unwrap();
    let (_, functions) = header.split_once("extern \"C\" {\n#endif\n").unwrap();
    let (functions, _) = functions.split_once("#ifdef").unwrap();
    // a function that asks for nothing of its own has no comment
    let expected = r#"uint32_t mix(uint32_t x, bool y);
/* The caller promises:
 * - `out` points to as many valid values as its length says; nothing else reads or writes it during the call.
 * - `from` points to as many valid values as its length says; nothing writes to it during the call.
 * - `name` points to as many bytes of valid UTF-8 as its length says; nothing writes to it during the call.
 * - `c` points to a text that ends with a zero byte; nothing writes to it during the call.
 * - No argument overlaps one that may be written to or is given away.
 */
void fill(uint32_t *out, size_t out_len, const uint32_t *from, size_t from_len, const char *name, size_t name_len, const char *c);
/* The caller promises:
 * - `v` points to as many valid values as its length says; nothing writes to it during the call.
 * - What is said above of the call holds for as long as the result is used.
 */
Slice_u8 first(const uint8_t *v, size_t v_len);
/* The caller promises:
 * - `n` points to a valid value; nothing else reads or writes it during the call.
 * - `k` has a valid value in each field.
 * - What is said above of the call holds for as long as the result is used, which then points to valid values.
 */
uint32_t *slot(uint32_t *n, Key k);
/* The caller promises:
 * - `p` points to a live object that this library gave out; nothing writes to it during the call.
 * - `v` points to a live object; nothing but its own library writes to it during the call.
 * - The program may be ended during the call.
 * - The library's global variables may be used during the call.
 */
void look(const struct Parser *p, const struct list *v);
/* The caller promises:
 * - `v` points to a live object that the caller hands over and does not use afterwards.
 * - `n` points to a valid value; nothing else reads or writes it during the call.
 * - No argument overlaps one that may be written to or is given away.
 * - Memory may be allocated and freed during the call and at any time after it.
 */
void finish(struct list *v, uint32_t *n);
"#;
    assert_eq!(functions, expected);

    let report: Value =
        serde_json::from_slice(&fs::read(w.0.join("report.json")).unwrap()).unwrap();
    let callers = report["foreign_callers"].as_array().unwrap();
    let names: Vec<_> = callers.iter().map(|c| c["symbol"].as_str()).collect();
    // C has the address of `seen`, and no way to call `never`
    let exported = ["mix", "fill", "first", "slot", "look", "finish"];
    assert_eq!(
        names.iter().flatten().copied().collect::<Vec<_>>(),
        exported
    );
    assert_eq!(names.len(), exported.len() + 1);
    let seen = callers.iter().find(|c| c["symbol"].is_null()).unwrap();
    assert_eq!(seen["name"], "main::seen");
    assert_eq!(seen["evidence"], "assumed");
    assert_eq!(seen["promises"][0]["parameter"], "_n");
    for c in callers.iter().filter(|c| c["symbol"].is_string()) {
        for p in c["promises"].as_array().unwrap() {
            assert!(functions.contains(p["says"].as_str().unwrap()), "{p}");
        }
    }
    let imported = report["assumptions"].as_array().unwrap();
    let imported = imported.iter().find(|a| a["name"] == "main::list_free");
    let imported = imported.unwrap();
    assert_eq!(imported["prototype_evidence"], "compiler");
    assert_eq!(imported["evidence"], "assumed");
}

/// `foreign.report`: `trusted` before a struct of an import is a claim that
/// nobody checks, so a report lists it and a dependency needs approval for it.
#[test]
fn a_claim_about_a_foreign_struct_is_reported_and_needs_approval() {
    let w = Workspace::new();
    let import = "import c \"list.h\" {\n\
         pub trusted \"a list keeps nothing outside itself\" struct list;\n\
         pub struct other;\n\
         }\n";
    w.write("list.h", "struct list; struct other;");
    w.write("main.prvb", format!("{import}fn main() {{}}"));
    success(w.run(&["check", "--trust-report", "report.json", "main.prvb"]));
    let report: Value =
        serde_json::from_slice(&fs::read(w.0.join("report.json")).unwrap()).unwrap();
    let claims = report["claims"].as_array().unwrap();
    // the one that std makes comes first
    let [of_std, claim] = claims.as_slice() else {
        panic!("{claims:?}")
    };
    assert_eq!(of_std["name"], "CStr");
    assert_eq!(claim["name"], "list");
    assert_eq!(claim["kind"], "any-thread");
    assert_eq!(
        claim["source"]["reason"],
        "a list keeps nothing outside itself"
    );
    let input = claim["source"]["input"].as_u64().unwrap() as usize;
    let path = report["inputs"][input]["path"].as_str().unwrap();
    assert!(path.ends_with("main.prvb"), "{path}");

    fs::create_dir_all(w.0.join("app/src")).unwrap();
    fs::create_dir_all(w.0.join("hal/src")).unwrap();
    w.write(
        "hal/Proverb.toml",
        "[package]\nname=\"hal\"\nversion=\"1.4.2\"",
    );
    w.write("hal/src/list.h", "struct list; struct other;");
    w.write(
        "hal/src/lib.prvb",
        format!("{import}pub fn value() -> u32 {{ 42 }}"),
    );
    w.write("app/src/lib.prvb", "pub fn value() -> u32 { hal::value() }");
    let manifest = |approval: &str| {
        w.write(
            "app/Proverb.toml",
            format!("[package]\nname=\"app\"\n[dependencies]\nhal={{path=\"../hal\"{approval}}}"),
        );
    };
    manifest("");
    let missing = w.run(&["check", "app"]);
    assert!(!missing.status.success(), "{}", text(&missing));
    for part in ["P0905", "(trusted struct `list` in "] {
        assert!(text(&missing).contains(part), "{}", text(&missing));
    }
    manifest(", trusted = \"=1.4.2\"");
    success(w.run(&["check", "app"]));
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
import c "stdlib.h" { trusted "matches the documented rand interface" fn rand() -> i32; }
pub fn value() -> u32 { 42u32 }
"#,
    );
    w.write("app/src/main.prvb", "fn main() {}");
    w.write(
        "app/src/lib.prvb",
        "#[test] fn test_value() needs(Abort) { assert(hal::value() == 42u32); }",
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
        "fn main() needs(Abort) { assert(hal::value() == 42u32); }",
    );
    manifest("dependencies", "");
    let missing = w.run(&["run", "app", "--bin", "app"]);
    assert!(!missing.status.success() && text(&missing).contains("P0905"));
    manifest("dependencies", ", trusted = \"=1.4.2\"");
    success(w.run(&["run", "app", "--bin", "app"]));

    // An approved dependency's import is bound to the C function its
    // header declares, found when linking (owner decision 5).
    w.write(
        "hal/src/lib.prvb",
        r#"
import c "stdlib.h" { trusted "matches the documented rand interface" fn rand() -> i32; }
pub fn value() -> u32 { let _number = rand(); 42u32 }
"#,
    );
    success(w.run(&["check", "app", "--bin", "app"]));
    success(w.run(&["run", "app", "--bin", "app"]));
    // a declaration the header contradicts is not checked, so not built
    w.write(
        "hal/src/lib.prvb",
        r#"
import c "stdlib.h" { trusted "matches the documented rand interface" fn rand() -> u32; }
pub fn value() -> u32 { if rand() == 0u32 { 0u32 } else { 42u32 } }
"#,
    );
    let contradicted = w.run(&["build", "app", "--bin", "app"]);
    assert!(
        !contradicted.status.success() && text(&contradicted).contains("P0909"),
        "{}",
        text(&contradicted),
    );
}

/// `main.prvb`, linked with `c.c`, returns 42 on every backend and profile.
fn runs_with_c(w: &Workspace) {
    use std::os::unix::fs::PermissionsExt;
    success(
        Command::new("cc")
            .args(["-c", "c.c", "-o", "c.o"])
            .current_dir(&w.0)
            .output()
            .unwrap(),
    );
    // the C compiler, with the object added where it links
    let object = w.0.join("c.o");
    w.write(
        "cc",
        format!(
            "#!/bin/sh\nfor a; do case \"$a\" in -c|-fsyntax-only) exec cc \"$@\";; esac; done\nexec cc \"$@\" '{}'\n",
            object.display()
        ),
    );
    fs::set_permissions(w.0.join("cc"), fs::Permissions::from_mode(0o755)).unwrap();
    for backend in backends() {
        for profile in ["dev", "release"] {
            let run = w
                .command(&[
                    "run",
                    "main.prvb",
                    "--backend",
                    backend,
                    "--profile",
                    profile,
                ])
                .env("CC", w.0.join("cc"))
                .output()
                .unwrap();
            assert_eq!(
                run.status.code(),
                Some(42),
                "{backend} {profile}: {}",
                text(&run)
            );
        }
    }
}

/// A borrow reaches a C function as an address, and a slice as an address and a
/// length (`foreign.borrow`). C never sees a null for an empty one
/// (`foreign.borrow.empty`), and a borrowed result is a pointer.
#[test]
fn borrows_reach_c_functions() {
    let w = Workspace::new();
    w.write(
        "c.h",
        r#"
#include <stddef.h>
#include <stdint.h>
struct pair { int32_t a, b; };
int32_t first(const struct pair *p);
int32_t *second(struct pair *p);
int64_t sum(int32_t *xs, size_t n);
void fill(void *p, size_t n);
size_t zeros(const char *p, size_t n);
size_t text(const char *p, size_t n, size_t *nulls);
size_t wide(const uint64_t *p, size_t n);
"#,
    );
    w.write(
        "c.c",
        r#"
#include "c.h"
int32_t first(const struct pair *p) { return p->a; }
int32_t *second(struct pair *p) { return &p->b; }
int64_t sum(int32_t *xs, size_t n) { int64_t s = 0; while (n--) s += *xs++; return s; }
void fill(void *p, size_t n) { for (char *c = p; n--; c++) *c = 7; }
size_t zeros(const char *p, size_t n) { size_t s = 0; while (n--) s += !*p++; return s; }
size_t text(const char *p, size_t n, size_t *nulls) { *nulls += !p; return n; }
size_t wide(const uint64_t *p, size_t n) { return p && (uintptr_t)p % 8 == 0 ? n : 99; }
"#,
    );
    w.write(
        "main.prvb",
        r#"
import c "c.h" {
    #[derive(Copy)]
    pub struct pair { a: i32, b: i32 }
    trusted "reads a" fn first(p: &pair) -> i32;
    trusted "b, a part of p" fn second(p: &mut pair) -> &mut i32;
    trusted "adds, and writes to none" fn sum(xs: &[i32]) -> i64;
    trusted "writes sevens" fn fill(xs: &mut [u8]);
    trusted "counts zeros" fn zeros(xs: &[u8]) -> usize;
    trusted "the length, and counts null" fn text(s: &str, nulls: &mut usize) -> usize;
    trusted "the length, or 99 for an address no u64 has" fn wide(xs: &[u64]) -> usize;
}
fn main() -> u32 {
    let mut p = pair { a: 1, b: 2 };
    second(&mut p) = 40;
    if first(&p) != 1 || p.b != 40 { return 1; }
    let xs = [1i32, 2, 3];
    if sum(&xs[..]) != 6 || sum(&xs[1..]) != 5 { return 2; }
    let mut bytes = [0u8; 4];
    fill(&mut bytes[1..3]);
    if zeros(&bytes[..]) != 2 || bytes[1] != 7 { return 3; }
    let mut nulls = 0usize;
    if text(&"abc", &mut nulls) != 3 || text(&"", &mut nulls) != 0 || nulls != 0 { return 4; }
    let none: [u64; 0] = [];
    if wide(&none[..]) != 0 { return 5; }
    42
}
"#,
    );
    runs_with_c(&w);
}

/// Proverb lends and borrows an object that C makes, and proves with the
/// logical fields of its declaration (`foreign.object.foreign`,
/// `foreign.object.fields`).
#[test]
fn objects_of_c_are_borrowed() {
    let w = Workspace::new();
    w.write(
        "list.h",
        r#"
#include <stddef.h>
#include <stdint.h>
struct list;
struct list *list_of(uint32_t *key);
const struct list *list_shared(void);
void list_push(struct list *v, int32_t x);
size_t list_len(const struct list *v);
const int32_t *list_at(const struct list *v, size_t i);
"#,
    );
    w.write(
        "c.c",
        r#"
#include "list.h"
struct list { size_t n; int32_t x[8]; };
static struct list one;
struct list *list_of(uint32_t *key) { (void)key; return &one; }
const struct list *list_shared(void) { return &one; }
void list_push(struct list *v, int32_t x) { v->x[v->n++] = x; }
size_t list_len(const struct list *v) { return v->n; }
const int32_t *list_at(const struct list *v, size_t i) { return &v->x[i]; }
"#,
    );
    let declarations = r#"
import c "list.h" {
    pub struct list { pub len: Nat }

    trusted "the one list" fn list_of(key: &mut u32) -> &mut list;
    trusted "the one list" fn list_shared() -> &list;
    trusted "adds x" fn list_push(v: &mut list, x: i32) gives(@(final!(v).len === v.len + 1));
    trusted "the count" fn list_len(v: &list) -> (n: usize) gives(@(n === v.len));
    trusted "one item" fn list_at(v: &list, i: usize) -> &i32 needs(@(i < v.len));
}
"#;
    w.write(
        "main.prvb",
        format!(
            r#"{declarations}
fn fill(v: &mut list) -> i32 gives(@(final!(v).len === v.len + 2)) {{
    list_push(&mut v, 40);
    list_push(&mut v, 2);
    list_at(&v, 1)
}}
fn length(v: &list) -> (n: usize) gives(@(n === v.len)) {{ list_len(&v) }}
fn main() -> u32 {{
    let mut key = 0u32;
    let second = {{ let v = &mut list_of(&mut key); fill(&mut v) }};
    if second == 2 && length(&list_shared()) == 2 {{ 42 }} else {{ 1 }}
}}
"#
        ),
    );
    runs_with_c(&w);
    // equal fields do not make equal objects: C knows more than they say
    for (body, proves) in [
        ("needs(@(v === w)) gives(@(w === v)) {}", true),
        ("needs(@(v.len === w.len)) gives(@(v === w)) {}", false),
        ("gives(@(v === w)) {}", false),
    ] {
        w.write(
            "main.prvb",
            format!("{declarations}fn f(v: &list, w: &list) {body}\nfn main() -> u32 {{ 42 }}\n"),
        );
        let check = w.run(&["check", "main.prvb"]);
        assert_eq!(check.status.success(), proves, "{body}\n{}", text(&check));
        assert!(proves || text(&check).contains("P0312"), "{}", text(&check));
    }
}

/// A permission ties a statement to the database that it points to. C sees
/// neither the permission nor the number they share.
#[test]
fn objects_of_c_keep_others() {
    let w = Workspace::new();
    w.write(
        "db.h",
        r#"
#include <stdint.h>
struct db;
struct stmt;
struct db *db_open(int32_t rows);
struct stmt *db_prepare(struct db *d);
int32_t stmt_step(struct stmt *s);
void stmt_end(struct stmt *s);
int32_t db_close(struct db *d);
"#,
    );
    w.write(
        "c.c",
        r#"
#include <stdlib.h>
#include "db.h"
struct db { int32_t rows, open; };
struct stmt { struct db *of; };
struct db *db_open(int32_t rows) {
    struct db *d = malloc(sizeof *d);
    d->rows = rows;
    d->open = 0;
    return d;
}
struct stmt *db_prepare(struct db *d) {
    struct stmt *s = malloc(sizeof *s);
    s->of = d;
    d->open++;
    return s;
}
int32_t stmt_step(struct stmt *s) { return s->of->rows--; }
void stmt_end(struct stmt *s) { s->of->open--; free(s); }
int32_t db_close(struct db *d) { int32_t open = d->open; free(d); return open; }
"#,
    );
    w.write(
        "main.prvb",
        r#"use std::ffi::Foreign;
use std::perm::Fungible;

#[derive(Phantom, !Discard)]
struct Connected<id: Nat> { _seal: () }

impl<id: Nat> Fungible for Connected<id> {
    fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ }
}

import c "db.h" {
    trusted "a database keeps nothing outside itself"
    struct db<id: Nat>;
    trusted "a statement changes its database, for which each function takes the permission"
    struct stmt<id: Nat>;

    trusted "opens a database"
    fn db_open(rows: i32) -> (id: Nat, right: Connected<id>, d: Foreign<db<id>>);
    trusted "the statement keeps a pointer to the database"
    fn db_prepare<id: Nat>(d: &mut db<id>) -> Foreign<stmt<id>> needs(&mut Connected<id>);
    trusted "changes the database that the statement was made for"
    fn stmt_step<id: Nat>(s: &mut stmt<id>) -> i32 needs(&mut Connected<id>);
    trusted "ends the statement"
    fn stmt_end<id: Nat>(s: Foreign<stmt<id>>) needs(&mut Connected<id>);
    trusted "ends the database"
    fn db_close<id: Nat>(d: Foreign<db<id>>) -> i32 needs(right: Connected<id>);
}

fn main() -> u32 {
    let (id, mut right, mut d) = db_open(7);
    let mut first = db_prepare(&mut d.get_mut());
    let mut second = db_prepare(&mut d.get_mut());
    let a = stmt_step(&mut first.get_mut());
    let b = stmt_step(&mut second.get_mut());
    stmt_end(first);
    stmt_end(second);
    let open = db_close(d);
    if a == 7 && b == 6 && open == 0 { 42 } else { 1 }
}
"#,
    );
    runs_with_c(&w);
}

/// C calls functions of Proverb with a context that it only passes on
/// (`foreign.callback`, `foreign.callback.generic`): whatever the context is, C
/// has one address that is not null.
#[test]
fn c_calls_back_with_a_context() {
    let w = Workspace::new();
    w.write(
        "sort.h",
        r#"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
void sort_by(uint32_t *items, size_t n, void *ctx,
             bool (*less)(void *, const uint32_t *, const uint32_t *));
uint32_t each(const uint32_t *items, size_t n, void *ctx,
              void (*f)(void *, const uint32_t *), void (*done)(void *));
int compare(uint32_t a, uint32_t b, int (*by)(const uint32_t *, const uint32_t *));
uint32_t c_twice(uint32_t x);
uint32_t apply(uint32_t (*f)(uint32_t), uint32_t x);
"#,
    );
    w.write(
        "c.c",
        r#"
#include "sort.h"
void sort_by(uint32_t *items, size_t n, void *ctx,
             bool (*less)(void *, const uint32_t *, const uint32_t *)) {
    for (size_t i = 1; i < n; i++)
        for (size_t j = i; j > 0 && less(ctx, &items[j], &items[j - 1]); j--) {
            uint32_t t = items[j];
            items[j] = items[j - 1];
            items[j - 1] = t;
        }
}
uint32_t each(const uint32_t *items, size_t n, void *ctx,
              void (*f)(void *, const uint32_t *), void (*done)(void *)) {
    if (!ctx) return 1;
    for (size_t i = 0; i < n; i++) f(ctx, &items[i]);
    if (done) done(ctx);
    return 0;
}
int compare(uint32_t a, uint32_t b, int (*by)(const uint32_t *, const uint32_t *)) {
    return by(&a, &b);
}
uint32_t c_twice(uint32_t x) { return 2 * x; }
uint32_t apply(uint32_t (*f)(uint32_t), uint32_t x) { return f(x); }
"#,
    );
    w.write(
        "main.prvb",
        r#"import c "sort.h" {
    trusted "calls less with ctx and two of the items, only during the call"
    fn sort_by<C>(items: &mut [u32], ctx: &mut C, less: extern fn(&mut C, &u32, &u32) -> bool);
    trusted "calls f with ctx and each item, and then done"
    fn each<C>(items: &[u32], ctx: &mut C, f: extern fn(&mut C, &u32),
               done: Option<extern fn(&mut C)>) -> u32;
    trusted "calls by once"
    fn compare(a: u32, b: u32, by: extern fn(&u32, &u32) -> i32) -> i32;
    trusted "twice x" fn c_twice(x: u32) -> u32;
    trusted "f of x" fn apply(f: extern fn(u32) -> u32, x: u32) -> u32;
}

pub trait Visit { fn item(&mut self, x: &u32); }
extern fn visit<V: Visit>(v: &mut V, x: &u32) { v.item(&x) }

struct Order<T> { calls: T, down: bool }
extern fn ordered(o: &mut Order<u32>, a: &u32, b: &u32) -> bool {
    o.calls = o.calls.wrapping_add(1);
    if o.down { b < a } else { a < b }
}

struct Last { x: u32, ended: bool }
impl Visit for Last { fn item(&mut self, x: &u32) { self.x = x; } }
extern fn ended(l: &mut Last) { l.ended = true; }

struct Nothing { }
impl Visit for Nothing { fn item(&mut self, x: &u32) { } }

#[derive(Phantom)]
struct Silent { }
impl Visit for Silent { fn item(&mut self, x: &u32) { } }

impl Visit for (u32, u64) {
    fn item(&mut self, x: &u32) {
        self.0 = self.0.wrapping_add(x);
        self.1 = self.1.wrapping_add(1);
    }
}
// the two places of `t` need not lie side by side here
fn total(items: &[u32], t: &mut (u32, u64)) -> u32 { each(&items, &mut t, visit, None) }

extern fn by_value(a: &u32, b: &u32) -> i32 { if a < b { -1 } else if a == b { 0 } else { 1 } }
extern fn next(x: u32) -> u32 { x.wrapping_add(1) }

fn main() -> u32 {
    let mut items = [3u32, 1, 2];
    let mut o = Order { calls: 0u32, down: false };
    sort_by(&mut items[..], &mut o, ordered);
    let up = items[0] == 1 && items[1] == 2 && items[2] == 3 && o.calls > 0;
    o.down = true;
    sort_by(&mut items[..], &mut o, ordered);
    let down = items[0] == 3 && items[2] == 1;

    let mut last = Last { x: 0, ended: false };
    let a = each(&items[..], &mut last, visit, Some(ended));
    let mut nothing = Nothing { };
    let b = each(&items[..], &mut nothing, visit, None);
    let mut silent = Silent { };
    let c = each(&items[..], &mut silent, visit, None);
    let mut t = (0u32, 0u64);
    let d = total(&items[..], &mut t);
    let visited = a == 0 && b == 0 && c == 0 && d == 0
        && last.x == 1 && last.ended && t.0 == 6 && t.1 == 3;

    let f: extern fn(u32) -> u32 = c_twice;
    let named = apply(f, 4) == 8 && apply(next, 4) == 5
        && compare(1, 2, by_value) == -1 && compare(2, 2, by_value) == 0;
    if up && down && visited && named { 42 } else { 1 }
}
"#,
    );
    runs_with_c(&w);
}

/// C keeps a context in a box and lends it to a callback later, and calls
/// functions whose types its header writes out (`foreign.callback.type`).
#[test]
fn c_keeps_a_context_and_types_its_callbacks() {
    let w = Workspace::new();
    w.write(
        "events.h",
        r#"
#include <stddef.h>
#include <stdint.h>
struct job;
void on_event(void *ctx, uint32_t (*run)(void *, uint32_t));
uint32_t fire(uint32_t n);
uint32_t with_job(struct job *j, uint32_t (*run)(struct job *, const char *, size_t));
"#,
    );
    w.write(
        "c.c",
        r#"
#include "events.h"
static void *kept;
static uint32_t (*kept_run)(void *, uint32_t);
void on_event(void *ctx, uint32_t (*run)(void *, uint32_t)) {
    kept = ctx;
    kept_run = run;
}
uint32_t fire(uint32_t n) { return kept_run(kept, n); }
uint32_t with_job(struct job *j, uint32_t (*run)(struct job *, const char *, size_t)) {
    return run(j, "four", 4);
}
"#,
    );
    w.write(
        "main.prvb",
        r#"use std::alloc::Malloc;
use std::boxed::Box;

import c "events.h" {
    trusted "keeps ctx, and lends it to run"
    fn on_event<C>(ctx: Box<C, Malloc>, run: extern fn(&mut C, u32) -> u32);
    trusted "calls run" fn fire(n: u32) -> u32;
    trusted "calls run once" fn with_job(j: &mut job, run: extern fn(&mut job, &str) -> u32) -> u32;
}

struct job { sum: u32 }
extern fn add(j: &mut job, n: u32) -> u32 {
    j.sum = j.sum.wrapping_add(n);
    j.sum
}
extern fn text(j: &mut job, s: &str) -> u32 {
    j.sum = u32::truncate(s.len());
    j.sum
}

fn main() -> u32 needs(Heap, Abort) {
    let mut j = job { sum: 1 };
    let named = with_job(&mut j, text) == 4 && j.sum == 4;
    on_event(Box::new(j).or_abort(), add);
    let ran = fire(10) == 14 && fire(20) == 34;
    if named && ran { 42 } else { 1 }
}
"#,
    );
    runs_with_c(&w);
}

/// A library gives out a table of functions, as the comparators of a database
/// are, and Proverb code calls what is in it (`foreign.frame`).
#[test]
fn proverb_calls_the_functions_in_a_table_of_c() {
    let w = Workspace::new();
    w.write(
        "order.h",
        r#"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
struct order {
    int32_t (*compare)(const uint8_t *, size_t, const uint8_t *, size_t);
    void (*note)(void *, uint32_t);
};
struct order bytewise(void);
"#,
    );
    w.write(
        "c.c",
        r#"
#include "order.h"
#include <string.h>
static int32_t compare(const uint8_t *a, size_t n, const uint8_t *b, size_t m) {
    int r = memcmp(a, b, n < m ? n : m);
    return r ? (r < 0 ? -1 : 1) : (n > m) - (n < m);
}
static void note(void *sum, uint32_t by) { *(uint32_t *)sum += by; }
struct order bytewise(void) { return (struct order){compare, note}; }
"#,
    );
    w.write(
        "main.prvb",
        r#"import c "order.h" {
    #[derive(Copy)]
    pub struct order {
        pub compare: extern fn(&[u8], &[u8]) -> i32,
        pub note: extern fn(&mut u32, u32),
    }
    trusted "gives functions that keep to their types" fn bytewise() -> order;
}

fn compare(by: order, a: &[u8], b: &[u8], count: &mut u32) -> i32 {
    let note = by.note;
    note(&mut count, 20);
    let compare = by.compare;
    compare(&a, &b)
}

fn main() -> u32 {
    let by = bytewise();
    let mut n = 2u32;
    let one = [1u8, 2];
    let two = [1u8, 3];
    let less = compare(by, &one[..], &two[..], &mut n) == -1;
    let same = compare(by, &one[..], &one[..], &mut n) == 0;
    if less && same { n } else { 1 }
}
"#,
    );
    runs_with_c(&w);
}

/// The structs that a header declares may hold arrays (`foreign.value.struct`).
/// They cross as C passes them, in registers or in memory, both ways.
#[test]
fn structs_of_c_with_arrays_cross_by_value() {
    let w = Workspace::new();
    let header = r#"
#include <stdint.h>
struct tiny { uint8_t b[3]; };
struct key { uint8_t bytes[4]; uint32_t n; };
struct pair { uint64_t w[2]; };
struct odd { uint16_t a[3]; uint8_t c; uint32_t d[2]; };
struct grid { uint16_t cell[2][3]; int64_t at; uint8_t *text[2]; };
struct large { uint8_t b[17]; struct key keys[2]; };
struct tiny tiny_next(struct tiny t);
struct key key_next(struct key k, uint32_t by);
struct pair pair_swap(uint32_t a, struct pair p);
struct odd odd_next(struct odd o);
struct grid grid_next(struct grid g);
uint8_t *grid_text(void);
uint8_t grid_read(struct grid g);
struct large large_next(struct large l, struct key k);
"#;
    w.write("arrays.h", header);
    w.write(
        "c.c",
        r#"
#include "arrays.h"
struct tiny tiny_next(struct tiny t) { t.b[2] += t.b[0]; return t; }
struct key key_next(struct key k, uint32_t by) { k.bytes[3] += k.bytes[1]; k.n += by; return k; }
struct pair pair_swap(uint32_t a, struct pair p) {
    uint64_t t = p.w[0];
    p.w[0] = p.w[1] + a;
    p.w[1] = t;
    return p;
}
struct odd odd_next(struct odd o) { o.a[2] += o.c; o.d[1] += o.a[0]; return o; }
struct grid grid_next(struct grid g) { g.cell[1][2] += g.cell[0][1]; g.at = -g.at; return g; }
uint8_t *grid_text(void) { static uint8_t text = 7; return &text; }
uint8_t grid_read(struct grid g) { return *g.text[0] + *g.text[1]; }
struct large large_next(struct large l, struct key k) {
    l.b[16] += 1;
    l.keys[1] = k;
    return l;
}
"#,
    );
    let source = r#"import c "arrays.h" {
    #[derive(Copy)] pub struct tiny { b: [u8; 3] }
    #[derive(Copy)] pub struct key { bytes: [u8; 4], n: u32 }
    #[derive(Copy)] pub struct pair { w: [u64; 2] }
    #[derive(Copy)] pub struct odd { a: [u16; 3], c: u8, d: [u32; 2] }
    #[derive(Copy)] pub struct grid { cell: [[u16; 3]; 2], at: i64, text: [Ptr<u8>; 2] }
    #[derive(Copy)] pub struct large { b: [u8; 17], keys: [key; 2] }
    trusted "adds b[0] to b[2]" fn tiny_next(t: tiny) -> tiny;
    trusted "adds bytes[1] to bytes[3], and by to n" fn key_next(k: key, by: u32) -> key;
    trusted "swaps, and adds a to the first" fn pair_swap(a: u32, p: pair) -> pair;
    trusted "adds c to a[2], and a[0] to d[1]" fn odd_next(o: odd) -> odd;
    trusted "adds cell[0][1] to cell[1][2], and negates at" fn grid_next(g: grid) -> grid;
    trusted "the address of a 7" fn grid_text() -> Ptr<u8>;
    trusted "adds what text points to" fn grid_read(g: grid) -> u8;
    trusted "adds 1 to b[16], and puts k in keys[1]" fn large_next(l: large, k: key) -> large;
}

fn main() -> u32 {
    let t = tiny_next(tiny { b: [1, 2, 3] });
    let k = key_next(key { bytes: [1, 2, 3, 4], n: 5 }, 6);
    let p = pair_swap(1, pair { w: [10, 20] });
    let o = odd_next(odd { a: [1, 2, 3], c: 4, d: [5, 6] });
    let at = grid_text();
    let g = grid_next(grid { cell: [[1, 2, 3], [4, 5, 6]], at: 9, text: [at, at] });
    let l = large_next(large { b: [3; 17], keys: [k, k] }, key { bytes: [9, 8, 7, 6], n: 5 });
    let first = t.b[0] == 1 && t.b[1] == 2 && t.b[2] == 4;
    let second = k.bytes[0] == 1 && k.bytes[3] == 6 && k.n == 11;
    let third = p.w[0] == 21 && p.w[1] == 10;
    let fourth = o.a[2] == 7 && o.c == 4 && o.d[0] == 5 && o.d[1] == 7;
    let fifth = g.cell[0][0] == 1 && g.cell[1][2] == 8 && g.at == -9
        && grid_read(g) == 14;
    let sixth = l.b[0] == 3 && l.b[16] == 4 && l.keys[0].n == 11 && l.keys[1].bytes[0] == 9
        && l.keys[1].n == 5;
    if first && second && third && fourth && fifth && sixth { 42 } else { 1 }
}
"#;
    w.write("main.prvb", source);
    runs_with_c(&w);
    // the header has the last word on the length and the element
    for (c, field) in [
        ("uint8_t bytes[5]; uint32_t n;", "bytes"),
        ("int8_t bytes[4]; uint32_t n;", "bytes"),
        ("uint32_t bytes; uint32_t n;", "bytes"),
    ] {
        w.write(
            "arrays.h",
            header.replace("uint8_t bytes[4]; uint32_t n;", c),
        );
        let bad = w.run(&["check", "main.prvb"]);
        let shown = text(&bad);
        assert!(!bad.status.success(), "{c}: {shown}");
        assert!(shown.contains("P0909") && shown.contains(field), "{shown}");
    }
}

/// An object that C makes for Proverb to end (`foreign.own`,
/// `foreign.own.cross`): it comes and goes as one pointer, in imports and in
/// exports, and contracts follow its logical fields.
#[test]
fn objects_of_c_are_owned() {
    let w = Workspace::new();
    w.write(
        "list.h",
        r#"
#include <stddef.h>
#include <stdint.h>
struct list;
struct key { int32_t bits; };
struct list *list_new(void);
void list_push(struct list *v, int32_t x);
size_t list_len(const struct list *v);
int32_t list_last(const struct list *v);
void list_free(void *v);
void list_end(struct list *v);
struct key *key_new(void);
void key_free(struct key *k);
int32_t left(void);
int32_t drive(void);
"#,
    );
    w.write(
        "c.c",
        r#"
#include <stdlib.h>
#include "list.h"
struct list { size_t n; int32_t x[8]; };
static int32_t alive;
struct list *list_new(void) { alive++; return calloc(1, sizeof(struct list)); }
void list_push(struct list *v, int32_t x) { v->x[v->n++] = x; }
size_t list_len(const struct list *v) { return v->n; }
int32_t list_last(const struct list *v) { return v->x[v->n - 1]; }
void list_free(void *v) { alive--; free(v); }
struct key *key_new(void) { struct key *k = malloc(sizeof *k); alive++; k->bits = 5; return k; }
void key_free(struct key *k) { alive--; free(k); }
int32_t left(void) { return alive; }
extern struct list *pushed(struct list *v, int32_t x);
extern size_t finish(struct list *v);
int32_t drive(void) {
    struct list *v = pushed(pushed(list_new(), 1), 2);
    return finish(v) == 2 && alive == 0 ? 42 : 1;
}
"#,
    );
    let declarations = r#"
use std::ffi::Foreign;

import c "list.h" {
    pub struct list { pub len: Nat }
    #[derive(Copy)]
    pub trusted "a key is one block of memory, and the C heap has its own lock"
    struct key { pub bits: i32 }

    trusted "an empty list" fn list_new() -> (v: Foreign<list>) gives(@(v.value().len === 0));
    trusted "adds x" fn list_push(v: &mut list, x: i32) gives(@(final!(v).len === v.len + 1));
    trusted "the count" fn list_len(v: &list) -> (n: usize) gives(@(n === v.len));
    trusted "the last item" fn list_last(v: &list) -> i32 needs(@(0 < v.len));
    trusted "ends the list" fn list_free(v: Foreign<list>);
    trusted "a new key" fn key_new() -> Foreign<key>;
    trusted "ends the key" fn key_free(k: Foreign<key>);
    trusted "how many live" fn left() -> i32;
    trusted "calls the two exports" fn drive() -> i32;
}
"#;
    let exports = r#"
pub extern fn pushed(v: Foreign<list>, x: i32) -> Foreign<list> {
    let mut v = v;
    list_push(&mut v.get_mut(), x);
    v
}
pub extern fn finish(v: Foreign<list>) -> usize {
    let n = list_len(&v.get());
    list_free(v);
    n
}
"#;
    w.write(
        "main.prvb",
        format!(
            r#"{declarations}{exports}
fn push_two(v: &mut Foreign<list>) gives(@(final!(v).value().len === v.value().len + 2)) {{
    list_push(&mut v.get_mut(), 40);
    list_push(&mut v.get_mut(), 2);
}}
fn counted() -> (n: usize) gives(@(n === 2)) {{
    let mut v = list_new();
    push_two(&mut v);
    let n = list_len(&v.get());
    list_free(v);
    n
}}
fn last() -> i32 {{
    let mut v = list_new();
    push_two(&mut v);
    let x = list_last(&v.get());
    list_free(v);
    x
}}
fn bits() -> i32 {{
    let mut k = key_new();
    k.get_mut().bits = 9;
    let b = k.get().bits;
    key_free(k);
    b
}}
fn main() -> u32 {{
    if counted() != 2 || last() != 2 || bits() != 9 || left() != 0 {{ return 1; }}
    if drive() == 42 {{ 42 }} else {{ 2 }}
}}
"#
        ),
    );
    runs_with_c(&w);
    success(w.run(&["build", "--emit", "header", "-o", "out.h", "main.prvb"]));
    let header = std::fs::read_to_string(w.0.join("out.h")).unwrap();
    for line in [
        "struct list;\n",
        "struct list *pushed(struct list *v, int32_t x);",
        "size_t finish(struct list *v);",
    ] {
        assert!(header.contains(line), "no `{line}` in\n{header}");
    }
    for (code, expected) in [
        // the duty to end it
        (
            "fn f() { let v = list_new(); }",
            "P0311]: a linear value would be discarded here",
        ),
        (
            "fn f(v: Foreign<list>) { list_free(v); list_free(v); }",
            "P0310]: this value is no longer available",
        ),
        // only foreign code makes one
        (
            "fn f(v: &Foreign<list>) -> Ptr<list> { v.pointer }",
            "P0204]: the field `pointer` of `Foreign` is visible only in its module",
        ),
        (
            "fn f(p: Ptr<list>) -> Foreign<list> { Foreign { pointer: p } }",
            "P0204]: the field `pointer` of `Foreign` is visible only in its module",
        ),
        (
            "struct mine { x: u32 } fn f(v: Foreign<mine>) -> Foreign<mine> { v }",
            "P0335]: `Foreign` holds what foreign code made, and `mine` is a Proverb type",
        ),
        (
            "fn f(v: &Foreign<u32>) {}",
            "P0335]: `Foreign` takes a type that an `import` declares",
        ),
        (
            "fn f<T>(v: &Foreign<T>) {}",
            "P0335]: `Foreign` takes a type that an `import` declares",
        ),
        // C has no name for where a `Foreign` is kept
        (
            "pub extern fn f(v: &Foreign<list>) {}",
            "parameter `v`: `Foreign<list>` has no name in C",
        ),
        (
            "import c \"list.h\" { trusted \"t\" fn list_end(v: Foreign<key>); }",
            "`Foreign<key>` does not match `struct list *`",
        ),
    ] {
        w.write(
            "main.prvb",
            format!("{declarations}{code}\nfn main() -> u32 {{ 42 }}\n"),
        );
        let check = w.run(&["check", "main.prvb"]);
        assert!(
            !check.status.success() && text(&check).contains(expected),
            "{code}\n{}",
            text(&check)
        );
    }
}

/// An object of Proverb that C keeps and gives back (`foreign.own.cross`), and
/// an owner that may be missing: each is one pointer.
#[test]
fn boxes_and_missing_owners_are_pointers_to_c() {
    let w = Workspace::new();
    w.write(
        "keep.h",
        r#"
#include <stdbool.h>
#include <stdint.h>
struct Parser;
struct list;
void keep(struct Parser *p);
struct Parser *give_back(void);
void *any(void *p);
struct list *list_try(bool ok);
int32_t list_end(struct list *v);
int32_t *address(int32_t *p);
void list_close(struct list *v);
int32_t drive(void);
"#,
    );
    w.write(
        "c.c",
        r#"
#include <stdlib.h>
#include "keep.h"
struct list { int32_t x; };
static struct Parser *kept;
void keep(struct Parser *p) { kept = p; }
struct Parser *give_back(void) { struct Parser *p = kept; kept = NULL; return p; }
void *any(void *p) { return p; }
struct list *list_try(bool ok) {
    struct list *v = ok ? malloc(sizeof *v) : NULL;
    if (v) v->x = 3;
    return v;
}
int32_t list_end(struct list *v) { int32_t x = v ? v->x : 0; free(v); return x; }
int32_t *address(int32_t *p) { return p; }
extern struct Parser *parser_new(int32_t depth);
extern int32_t parser_free(struct Parser *p);
extern struct list *passed(struct list *v);
int32_t drive(void) {
    if (parser_free(NULL) != 0 || parser_free(parser_new(8)) != 8 || passed(NULL)) return 1;
    return list_end(passed(list_try(true)));
}
"#,
    );
    let declarations = r#"
use std::boxed::Box;
use std::ffi::Foreign;
use std::perm::{Abort, Heap};

pub struct Parser { depth: i32 }

import c "keep.h" {
    pub struct list;
    trusted "keeps it until it is asked for" fn keep(p: Box<Parser, Malloc>);
    trusted "gives what it kept, once" fn give_back() -> Option<Box<Parser, Malloc>>;
    trusted "gives back what it takes" fn any(p: Option<Box<Parser, Malloc>>) -> Option<Box<Parser, Malloc>>;
    trusted "a new list, or none" fn list_try(ok: bool) -> Option<Foreign<list>>;
    trusted "ends the list, if there is one" fn list_end(v: Option<Foreign<list>>) -> i32;
    trusted "gives back what it takes" fn address(p: Option<Ptr<i32>>) -> Option<Ptr<i32>>;
    trusted "calls the exports" fn drive() -> i32;
}
"#;
    w.write(
        "main.prvb",
        format!(
            r#"{declarations}
pub extern fn parser_new(depth: i32) -> Box<Parser, Malloc> needs(&Heap, &Abort) {{
    Box::new(Parser {{ depth }}).or_abort()
}}
pub extern fn parser_free(p: Option<Box<Parser, Malloc>>) -> i32 {{ depth(p) }}
pub extern fn passed(v: Option<Foreign<list>>) -> Option<Foreign<list>> {{ v }}

fn depth(p: Option<Box<Parser, Malloc>>) -> i32 {{
    match p {{ Some(b) => {{ b.into_inner().depth }} None => {{ 0 }} }}
}}
fn main() -> u32 needs(Heap, Abort) {{
    if depth(give_back()) != 0 {{ return 1; }}
    keep(Box::new(Parser {{ depth: 5 }}).or_abort());
    if depth(any(give_back())) != 5 || depth(any(None)) != 0 {{ return 2; }}
    if list_end(list_try(true)) != 3 || list_end(list_try(false)) != 0 {{ return 3; }}
    match address(None) {{ Some(_) => {{ return 4; }} None => {{}} }}
    if drive() == 3 {{ 42 }} else {{ 5 }}
}}
"#
        ),
    );
    runs_with_c(&w);
    // a box that C gives back is dropped, and freed, like any box
    w.write(
        "main.prvb",
        format!("{declarations}fn f() {{ let p = give_back(); }}\nfn main() -> u32 {{ 42 }}\n"),
    );
    let check = w.run(&["check", "main.prvb"]);
    assert!(check.status.success(), "{}", text(&check));
    for (code, expected) in [
        (
            "fn f(p: Box<Parser, Malloc>) -> i32 { keep(p); p.get().depth }",
            "P0310]: this value is no longer available",
        ),
        // a `Box` comes back alone
        (
            "import c \"keep.h\" { trusted \"t\" fn other() -> (p: Box<Parser, Malloc>, n: Nat); }",
            "P0290]: a trusted declaration outside `std::boxed` cannot give `Box`",
        ),
        (
            "pub extern fn f(p: Option<u32>) {}",
            "parameter `p`: `Option<u32>` crosses only as a result",
        ),
        (
            "pub extern fn f(p: Option<Option<Ptr<u32>>>) {}",
            "parameter `p`: `Option<Option<Ptr<u32>>>` crosses only as a result",
        ),
        (
            "pub extern fn f(p: Box<(u32, u32), Malloc>) {}",
            "parameter `p`: `(u32, u32)` cannot cross to foreign code",
        ),
        (
            "pub struct Pair<T> { a: T } pub extern fn f(p: Box<Pair<u32>, Malloc>) {}",
            "parameter `p`: `Pair<u32>` has no name in C",
        ),
        (
            "import c \"keep.h\" { trusted \"t\" fn list_close(v: Box<Parser, Malloc>); }",
            "`Box<Parser, Malloc>` does not match `struct list *`",
        ),
    ] {
        w.write(
            "main.prvb",
            format!("{declarations}{code}\nfn main() -> u32 {{ 42 }}\n"),
        );
        let check = w.run(&["check", "main.prvb"]);
        assert!(
            !check.status.success() && text(&check).contains(expected),
            "{code}\n{}",
            text(&check)
        );
    }
}

/// An exported function returns an `Option` or a `Result` to C as a struct of a
/// tag and a union, which the generated header declares (`foreign.result`).
#[test]
fn options_and_results_are_structs_to_c() {
    let w = Workspace::new();
    w.write(
        "drive.h",
        "#include <stdint.h>\nuint32_t drive(const uint8_t *p, uint32_t n);\n",
    );
    let declarations = r#"
use std::boxed::Box;
use std::perm::{Abort, Heap};

#[derive(Copy)]
pub extern struct Point { x: u32, y: u64, z: u64 }
pub struct Parser { depth: u32 }
"#;
    w.write(
        "main.prvb",
        format!(
            r#"{declarations}
import c "drive.h" {{
    trusted "calls the exports" fn drive(p: &u8, n: u32) -> u32;
}}

pub extern fn first(d: &[u8]) -> Option<u8> {{ if d.len() == 0 {{ None }} else {{ Some(d[0]) }} }}
pub extern fn trailer(d: &[u8]) -> Result<usize, u8> {{
    if d.len() < 5 {{ Err(7) }} else {{ Ok(d.len() - 5) }}
}}
pub extern fn check(ok: bool) -> Result<(), ()> {{ if ok {{ Ok(()) }} else {{ Err(()) }} }}
pub extern fn point(n: u32) -> Option<Point> {{
    if n == 0 {{ None }} else {{ Some(Point {{ x: n, y: 9, z: 11 }}) }}
}}
pub extern fn nested(n: u32) -> Option<Result<u16, i64>> {{
    if n == 0 {{ return None; }}
    if n == 1 {{ Some(Ok(300)) }} else {{ Some(Err(-5)) }}
}}
pub extern fn address(p: Option<Ptr<u32>>) -> Result<Option<Ptr<u32>>, u8> {{ Ok(p) }}
pub extern fn parser_new(depth: u32) -> Result<Box<Parser, Malloc>, u32> needs(&Heap, &Abort) {{
    if depth == 0 {{ Err(42) }} else {{ Ok(Box::new(Parser {{ depth }}).or_abort()) }}
}}
// `Ok` is one pointer and `Err` holds nothing, yet it is no `Option`
pub extern fn parser_check(p: Box<Parser, Malloc>) -> Result<Box<Parser, Malloc>, ()> {{ Ok(p) }}
pub extern fn parser_free(p: Box<Parser, Malloc>) -> u32 {{ p.into_inner().depth }}

// Proverb code gets the value itself
fn inside(d: &[u8; 6]) -> u32 {{
    match trailer(&d[..]) {{ Ok(n) => {{ if n == 1 {{ 1 }} else {{ 2 }} }} Err(_) => {{ 0 }} }}
}}
fn main() -> u32 {{
    let bytes = [3u8, 1, 4, 1, 5, 9];
    if inside(&bytes) != 1 {{ return 1; }}
    drive(&bytes[0], 6)
}}
"#
        ),
    );
    success(w.run(&["build", "--emit", "header", "-o", "out.h", "main.prvb"]));
    let header = std::fs::read_to_string(w.0.join("out.h")).unwrap();
    for line in [
        "typedef struct Option_u8 { uint8_t tag; union { uint8_t some; }; } Option_u8;",
        "typedef struct Result_usize_u8 { uint8_t tag; union { size_t ok; uint8_t err; }; } Result_usize_u8;",
        "typedef struct Result_unit_unit { uint8_t tag; } Result_unit_unit;",
        "union { Result_u16_i64 some; }; } Option_Result_u16_i64;",
        "union { struct Parser *ok; uint32_t err; }; } Result_Box_Parser_u32;",
        "Option_u8 first(const uint8_t *d, size_t d_len);",
        "#define PROVERB_Option_u8\n",
    ] {
        assert!(header.contains(line), "no `{line}` in\n{header}");
    }
    for name in ["Option_Point", "Result_Box_Parser_unit"] {
        assert!(!header.contains(&format!("PROVERB_{name}")), "{header}");
    }
    w.write(
        "c.c",
        r#"
#include "out.h"
#include "drive.h"
uint32_t drive(const uint8_t *p, uint32_t n) {
    Option_u8 a = first(p, n);
    if (a.tag != 0 || a.some != 3 || first(p, 0).tag != 1) return 2;
    Result_usize_u8 b = trailer(p, n), c = trailer(p, 2);
    if (b.tag != 0 || b.ok != 1 || c.tag != 1 || c.err != 7) return 3;
    if (check(true).tag != 0 || check(false).tag != 1) return 4;
    Option_Point q = point(8);
    if (q.tag != 0 || q.some.x != 8 || q.some.y != 9 || q.some.z != 11 || point(0).tag != 1) return 5;
    Option_Result_u16_i64 x = nested(1), y = nested(2);
    if (nested(0).tag != 1 || x.tag != 0 || x.some.tag != 0 || x.some.ok != 300) return 6;
    if (y.tag != 0 || y.some.tag != 1 || y.some.err != -5) return 7;
    uint32_t word = 0;
    if (address(&word).ok != &word || address(NULL).tag != 0 || address(NULL).ok) return 8;
    Result_Box_Parser_u32 none = parser_new(0), some = parser_new(42);
    if (none.tag != 1 || none.err != 42 || some.tag != 0) return 9;
    Result_Box_Parser_unit same = parser_check(some.ok);
    if (same.tag != 0 || same.ok != some.ok) return 10;
    return parser_free(same.ok);
}
"#,
    );
    runs_with_c(&w);
    for (code, expected) in [
        // nothing is said about how one lies in memory
        (
            "pub extern fn f(p: Option<u32>) {}",
            "parameter `p`: `Option<u32>` crosses only as a result",
        ),
        (
            "pub extern fn f(p: &mut Result<u32, ()>) {}",
            "parameter `p`: `Result<u32, ()>` crosses only as a result",
        ),
        (
            "#[derive(Copy)] pub extern struct S { a: Option<u32> }",
            "field `a`: `Option` cannot cross to foreign code by value",
        ),
        (
            "pub extern fn f() -> Option<(u32, u32)> { None }",
            "result: `(u32, u32)` cannot cross to foreign code",
        ),
        (
            "pub extern fn f() -> Result<u32, Parser> { Ok(1) }",
            "result: `Parser` crosses only behind a pointer",
        ),
        (
            "pub extern fn f() -> Option<u8> { None } pub extern struct Option_u8 { a: u32 }",
            "P0331]: the C header has one name, `Option_u8`, for two things",
        ),
    ] {
        w.write(
            "main.prvb",
            format!("{declarations}{code}\nfn main() -> u32 {{ 42 }}\n"),
        );
        let check = w.run(&["check", "main.prvb"]);
        assert!(
            !check.status.success() && text(&check).contains(expected),
            "{code}\n{}",
            text(&check)
        );
    }
}

/// An `extern enum` (`foreign.value.enum`) is its tag to C, or a struct of its
/// tag and a union, wherever a plain value stands.
#[test]
fn extern_enums_are_tags_and_structs_to_c() {
    let w = Workspace::new();
    w.write("drive.h", "#include <stdint.h>\nuint32_t drive(void);\n");
    // `u8` numbers 256 variants
    let many: Vec<_> = (0..256).map(|i| format!("V{i}")).collect();
    let many = many.join(", ");
    w.write(
        "main.prvb",
        format!(
            r#"
import c "drive.h" {{ trusted "calls the exports" fn drive() -> u32; }}

#[repr(u8)] #[derive(Copy)]
pub extern enum Kind {{ Deletion, Value }}
#[repr(i64)] #[derive(Copy)]
pub extern enum Wide {{ A, B, C }}
#[repr(C, u8)] #[derive(Copy)]
pub extern enum Shape {{ Dot, FarAway(u64), Pair(u16, Kind), Placed(Point) }}
#[derive(Copy)]
pub extern struct Point {{ x: u32, kind: Kind, hidden: Hidden }}
#[repr(u16)] #[derive(Copy)]
extern enum Hidden {{ No, Yes }}
#[repr(C, usize)] #[derive(Copy)]
pub extern enum Large {{ None, Some(u8) }}
#[repr(u8)] #[derive(Copy)]
pub extern enum Many {{ {many} }}

pub extern fn other(k: Kind) -> Kind {{
    match k {{ Kind::Value => Kind::Deletion, Kind::Deletion => Kind::Value }}
}}
pub extern fn flip(k: &mut Kind) {{ k = other(k); }}
pub extern fn wide(w: Wide) -> u32 {{ match w {{ Wide::A => 1, Wide::B => 2, Wide::C => 3 }} }}
pub extern fn second(ks: &[Kind]) -> Option<Kind> {{
    if ks.len() < 2 {{ None }} else {{ Some(ks[1]) }}
}}
pub extern fn check(n: u32) -> Result<u32, Kind> {{ if n == 0 {{ Err(Kind::Value) }} else {{ Ok(n) }} }}
pub extern fn shape(n: u32) -> Shape {{
    if n == 0 {{ return Shape::Dot; }}
    if n == 1 {{ return Shape::FarAway(1 << 40); }}
    if n == 2 {{ return Shape::Pair(500, Kind::Value); }}
    Shape::Placed(Point {{ x: n, kind: Kind::Value, hidden: Hidden::Yes }})
}}
pub extern fn sum(s: Shape) -> u64 {{
    match s {{
        Shape::Dot => 0,
        Shape::FarAway(n) => n,
        Shape::Pair(a, k) => {{ let n = match k {{ Kind::Value => 1, Kind::Deletion => 0 }}; (a as u64).wrapping_add(n) }}
        Shape::Placed(p) => {{ let n = match p.hidden {{ Hidden::Yes => 1, Hidden::No => 0 }}; (p.x as u64).wrapping_add(n) }}
    }}
}}
pub extern fn large(l: &Large) -> u32 {{ match l {{ Large::None => 0, Large::Some(n) => n as u32 }} }}
pub extern fn many(m: Many) -> u32 {{ match m {{ Many::V0 => 1, Many::V255 => 2, _ => 3 }} }}

fn main() -> u32 {{ drive() }}
"#
        ),
    );
    success(w.run(&["build", "--emit", "header", "-o", "out.h", "main.prvb"]));
    let header = std::fs::read_to_string(w.0.join("out.h")).unwrap();
    for line in [
        "typedef uint8_t Kind;",
        "enum { Kind_Deletion = 0, Kind_Value = 1 };",
        "typedef int64_t Wide;",
        "Kind other(Kind k);",
        "void flip(Kind *k);",
        "Option_Kind second(const Kind *ks, size_t ks_len);",
        "union { Kind some; }; } Option_Kind;",
        "union { uint32_t ok; Kind err; }; } Result_u32_Kind;",
        " far_away;\n",
        " _0; Kind _1; } pair;\n",
        "uint64_t sum(Shape s);",
    ] {
        assert!(header.contains(line), "no `{line}` in\n{header}");
    }
    assert!(!header.contains("Hidden"), "{header}");
    w.write(
        "c.c",
        r#"
#include "out.h"
#include "drive.h"
uint32_t drive(void) {
    Kind k = Kind_Value, ks[2] = {Kind_Deletion, Kind_Value};
    if (sizeof(Kind) != 1 || sizeof(Wide) != 8 || sizeof(Shape) != 16) return 2;
    flip(&k);
    if (k != Kind_Deletion || other(k) != Kind_Value) return 3;
    if (wide(Wide_A) != 1 || wide(Wide_C) != 3) return 4;
    if (second(ks, 2).some != Kind_Value || second(ks, 1).tag != 1) return 5;
    if (check(0).err != Kind_Value || check(9).ok != 9) return 6;
    Shape dot = shape(0), far = shape(1), pair = shape(2), placed = shape(7);
    if (dot.tag != Shape_Dot || far.tag != Shape_FarAway || far.far_away != 1ull << 40) return 7;
    if (pair.pair._0 != 500 || pair.pair._1 != Kind_Value) return 8;
    if (placed.placed.x != 7 || placed.placed.kind != Kind_Value) return 9;
    if (sum(dot) != 0 || sum(far) != 1ull << 40 || sum(pair) != 501 || sum(placed) != 8) return 10;
    Large l = {.tag = Large_Some, .some = 200};
    if (sizeof l != 16 || large(&l) != 200) return 11;
    if (many(Many_V0) != 1 || many(Many_V255) != 2 || many(Many_V128) != 3) return 12;
    return 42;
}
"#,
    );
    runs_with_c(&w);
    for (code, expected) in [
        (
            "#[derive(Copy)] extern enum E { A, B }",
            "an `extern enum` names the type of its tag with `repr`",
        ),
        (
            "#[repr(u8)] extern enum E { A, B }",
            "extern types must be Copy",
        ),
        (
            "#[repr(u8)] #[derive(Copy)] extern enum E { A, B(u32) }",
            "P0296]: `B` has a payload with bytes",
        ),
        (
            "#[repr(u128)] #[derive(Copy)] extern enum E { A, B }",
            "P0296]: a tag has at most 64 bits",
        ),
        (
            "#[repr(u8)] #[derive(Copy)] extern enum E { }",
            "P0296]: `E` has no stored variant",
        ),
        (
            "struct P { x: u32 } #[repr(C, u8)] #[derive(Copy)] extern enum E { A, B((u32, u32)) }",
            "variant `B`: `(u32, u32)` cannot cross to foreign code",
        ),
        (
            "#[repr(u8)] #[derive(Copy)] pub extern enum E { A } #[derive(Copy)] pub extern struct E_A { x: u32 }",
            "P0331]: the C header has one name, `E_A`, for two things",
        ),
    ] {
        w.write("main.prvb", format!("{code}\nfn main() -> u32 {{ 42 }}\n"));
        let check = w.run(&["check", "main.prvb"]);
        assert!(
            !check.status.success() && text(&check).contains(expected),
            "{code}\n{}",
            text(&check)
        );
    }
}

/// A bad tag that C hands to an `extern enum` aborts, in development and in
/// release, on every backend: by value, in a struct, behind `&`, in a
/// slice, and written through `&mut` during a callback. The match that
/// reads the tag is checked because C can write it, so the abort is the
/// tag check, not an undefined behaviour.
#[test]
fn a_bad_tag_from_c_aborts() {
    use std::os::unix::process::ExitStatusExt;
    // `probe` calls one export with a bad tag. Each case is its own
    // program, since the abort ends the run. The fourth field is the
    // extra import and header declaration the callback case needs.
    let cases: &[(&str, &str, &str, &str, &str)] = &[
        (
            "by value",
            r#"
#[repr(u8)] #[derive(Copy)]
pub extern enum Kind { Deletion, Value }
pub extern fn show(k: Kind) -> u32 {
    match k { Kind::Deletion => 0, Kind::Value => 1 }
}
"#,
            "",
            "",
            "uint32_t probe(void) { return show((Kind)7); }",
        ),
        (
            "in a struct",
            r#"
#[repr(u8)] #[derive(Copy)]
pub extern enum Kind { Deletion, Value }
#[derive(Copy)]
pub extern struct Holder { k: Kind }
pub extern fn show_holder(h: Holder) -> u32 {
    match h.k { Kind::Deletion => 0, Kind::Value => 1 }
}
"#,
            "",
            "",
            "uint32_t probe(void) { Holder h = { .k = (Kind)7 }; return show_holder(h); }",
        ),
        (
            "behind &",
            r#"
#[repr(u8)] #[derive(Copy)]
pub extern enum Kind { Deletion, Value }
pub extern fn show_ref(k: &Kind) -> u32 {
    match k { Kind::Deletion => 0, Kind::Value => 1 }
}
"#,
            "",
            "",
            "uint32_t probe(void) { Kind k = (Kind)7; return show_ref(&k); }",
        ),
        (
            "in a slice",
            r#"
#[repr(u8)] #[derive(Copy)]
pub extern enum Kind { Deletion, Value }
pub extern fn show_slice(ks: &[Kind]) -> u32 {
    if ks.len() < 1 { 0 } else { match ks[0] { Kind::Deletion => 0, Kind::Value => 1 } }
}
"#,
            "",
            "",
            "uint32_t probe(void) { Kind ks[1] = { (Kind)7 }; return show_slice(ks, 1); }",
        ),
        (
            "through &mut during a callback",
            r#"
#[repr(u8)] #[derive(Copy)]
pub extern enum Kind { Deletion, Value }
pub extern fn show_mut(k: &mut Kind) -> u32 {
    match k { Kind::Deletion => 0, Kind::Value => 1 }
}
"#,
            r#"    trusted "writes a bad tag through ctx, then calls f with ctx"
    fn poke<C>(ctx: &mut C, f: extern fn(&mut C) -> u32) -> u32;"#,
            "uint32_t poke(void *ctx, uint32_t (*f)(void *));",
            r#"
uint32_t poke(void *ctx, uint32_t (*f)(void *)) {
    *(uint8_t *)ctx = 7;
    return f(ctx);
}
uint32_t probe(void) { Kind k = Kind_Deletion; poke(&k, (uint32_t (*)(void *))show_mut); return 42; }
"#,
        ),
    ];
    for (name, exports, import_extra, extra_header, c_body) in cases {
        let w = Workspace::new();
        w.write(
            "probe.h",
            format!("#include <stdint.h>\nuint32_t probe(void);\n{extra_header}"),
        );
        w.write(
            "main.prvb",
            format!(
                r#"import c "probe.h" {{
    trusted "calls the exports with a bad tag" fn probe() -> u32;
{import_extra}}}

{exports}
fn main() -> u32 {{ probe() }}
"#
            ),
        );
        success(w.run(&["build", "--emit", "header", "-o", "out.h", "main.prvb"]));
        w.write(
            "c.c",
            format!("#include \"out.h\"\n#include \"probe.h\"\n{c_body}\n"),
        );
        success(
            Command::new("cc")
                .args(["-c", "c.c", "-o", "c.o"])
                .current_dir(&w.0)
                .output()
                .unwrap(),
        );
        use std::os::unix::fs::PermissionsExt;
        let object = w.0.join("c.o");
        w.write(
            "cc",
            format!(
                "#!/bin/sh\nfor a; do case \"$a\" in -c|-fsyntax-only) exec cc \"$@\";; esac; done\nexec cc \"$@\" '{}'\n",
                object.display()
            ),
        );
        fs::set_permissions(w.0.join("cc"), PermissionsExt::from_mode(0o755)).unwrap();
        for backend in backends() {
            for profile in ["dev", "release"] {
                let run = w
                    .command(&[
                        "run",
                        "main.prvb",
                        "--backend",
                        backend,
                        "--profile",
                        profile,
                    ])
                    .env("CC", w.0.join("cc"))
                    .output()
                    .unwrap();
                assert_eq!(
                    run.status.signal(),
                    Some(6),
                    "{name} {backend} {profile}: {}",
                    text(&run)
                );
                assert!(
                    text(&run).contains("proverb: invalid enum tag"),
                    "{name} {backend} {profile}: {}",
                    text(&run)
                );
            }
        }
    }
}

/// `_` knows that equal structs have equal fields, where a goal or a fact
/// reads a field of one of them, and follows a chain of such equations.
#[test]
fn equal_structs_have_equal_fields() {
    let w = Workspace::new();
    for (contract, proves) in [
        ("needs(@(q === p)) gives(@(q.x === p.x))", true),
        ("needs(@(p === q)) gives(@(q.a === p.a))", true),
        (
            "needs(@(q === p), @(p.a === 4)) gives(@(q.a + 1 === 5))",
            true,
        ),
        ("needs(@(q === p), @(p === r)) gives(@(q.a === r.a))", true),
        ("needs(@(q === p)) gives(@(q.x === r.x))", false),
        ("needs(@(q === p)) gives(@(q.a === p.b))", false),
        ("needs(@(q.a === p.a)) gives(@(q === p))", false),
        ("needs(@(q === p)) gives(@(q.a === p.a + 1))", false),
    ] {
        w.write(
            "main.prvb",
            format!(
                "struct P {{ x: u32, a: Nat, b: Nat }}\n\
                 fn f(p: &P, q: &P, r: &P) {contract} {{}}\nfn main() -> u32 {{ 42 }}\n"
            ),
        );
        let check = w.run(&["check", "main.prvb"]);
        assert_eq!(
            check.status.success(),
            proves,
            "{contract}\n{}",
            text(&check)
        );
        assert!(proves || text(&check).contains("P0312"), "{}", text(&check));
    }
}

/// What a borrow may differ in from its header, and what an error says about
/// the rest (`foreign.borrow.header`).
#[test]
fn a_borrow_is_checked_against_its_header() {
    let w = Workspace::new();
    w.write(
        "c.h",
        "#include <stddef.h>\n#include <stdint.h>\nstruct pair { int32_t a, b; };\n\
         int32_t one(int32_t *p);\nconst void *any(void *p);\nint32_t *lend(struct pair *p);\n\
         void bytes(const signed char *p, size_t n, void *q, size_t m);\n\
         void items(int32_t *p, size_t n);\nvoid ints(const int32_t *p, int n);\n\
         size_t find(const char *p, size_t n, int (*test)(int, int));\n",
    );
    let check = |declarations: &str| {
        w.write(
            "main.prvb",
            format!(
                "import c \"c.h\" {{\n#[derive(Copy)] pub struct pair {{ a: i32, b: i32 }}\n{declarations}\n}}\nfn main() -> u32 {{ 42 }}\n"
            ),
        );
        w.run(&["check", "main.prvb"])
    };
    success(check(
        "trusted \"t\" fn one(p: &i32) -> i32;\n\
         trusted \"t\" fn any(p: &pair) -> &pair;\n\
         trusted \"t\" fn lend(p: &mut pair) -> &mut i32;\n\
         trusted \"t\" fn bytes(p: &[u8], q: &mut [u8]);\n\
         trusted \"t\" fn items(p: &[i32]);",
    ));
    for (declaration, expected) in [
        (
            "one(p: &u32) -> i32",
            vec!["`&u32` does not match `int32_t *`"],
        ),
        // a parameter that is no borrow has the header's type and no other
        (
            "one(p: &i32) -> i64",
            vec![
                "`one` does not have this prototype",
                "`c.h` has `int32_t one(int32_t *)`",
            ],
        ),
        (
            "lend(p: &mut pair) -> &mut u32",
            vec!["`&mut u32` does not match `int32_t *`"],
        ),
        (
            "any(p: &mut pair) -> &mut pair",
            vec!["`&mut pair` does not match `const void *`"],
        ),
        (
            "bytes(p: &mut [u8], q: &[u8])",
            vec!["`&mut [u8]` does not match `const signed char *`"],
        ),
        ("items(p: &str)", vec!["`&str` does not match `int32_t *`"]),
        (
            "items(p: &i32)",
            vec![
                "`items` does not have this prototype",
                "`c.h` has `void items(int32_t *, size_t)`",
            ],
        ),
        (
            "ints(p: &[i32])",
            vec!["the length of a slice is a `size_t`, and `ints` takes `int`"],
        ),
        (
            "find(p: &str, n: usize) -> usize",
            vec![
                "`find` does not have this prototype",
                "`c.h` has `size_t find(",
            ],
        ),
        (
            "absent(p: &str) -> usize",
            vec!["`absent` does not have this prototype"],
        ),
        (
            "lend(p: &mut pair) -> &[i32]",
            vec!["a C function cannot return a borrowed slice or text"],
        ),
    ] {
        let out = check(&format!("trusted \"t\" fn {declaration};"));
        assert!(!out.status.success(), "{declaration}");
        for e in expected {
            assert!(text(&out).contains(e), "{declaration}\n{}", text(&out));
        }
        assert_eq!(text(&out).matches("error[").count(), 1, "{}", text(&out));
    }
}

/// The type of a callback in a header (`foreign.callback.type`): where it writes
/// out what a `void *` stands for, only the name of a function has that type.
#[test]
fn a_callback_is_checked_against_its_header() {
    let w = Workspace::new();
    w.write(
        "c.h",
        "#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\nstruct state;\n\
         typedef bool (*test)(void *, const int32_t *);\n\
         void each(void *ctx, void (*f)(void *, const int32_t *));\n\
         bool any(void *ctx, test f);\n\
         void posted(void *ctx, void (*f)(struct state *, int32_t));\n\
         void number(void *ctx, void (*f)(size_t, int32_t));\n\
         void fixed(void *ctx, void (*f)(const struct state *, int32_t));\n\
         void maybe(void (*f)(int32_t));\n\
         void sort(void *ctx, void (*f)(void *, const void *));\n\
         void items(void (*f)(const int32_t *, size_t));\n",
    );
    let check = |declaration: &str, body: &str| {
        w.write(
            "main.prvb",
            format!(
                "import c \"c.h\" {{\ntrusted \"t\" fn {declaration};\n}}\n\
                 extern fn seen<T>(_c: &mut T, _x: &i32) {{ }}\n\
                 extern fn found(_c: &mut u64, _x: &i32) -> bool {{ true }}\n\
                 extern fn told(_c: &mut u64, _x: i32) {{ }}\n\
                 extern fn one(_x: i32) {{ }}\n\
                 extern fn all(_x: &[i32]) {{ }}\n\
                 fn main() -> u32 {{ let mut n = 0u64; {body} 42 }}\n"
            ),
        );
        w.run(&["check", "main.prvb"])
    };
    let each = "each<C>(ctx: &mut C, f: extern fn(&mut C, &i32))";
    let posted = "posted<C>(ctx: &mut C, f: extern fn(&mut C, i32))";
    let maybe = "maybe(f: Option<extern fn(i32)>)";
    let variable = "let f: extern fn(&mut u64, i32) = told; posted(&mut n, f);";
    for (declaration, body) in [
        (each, "each(&mut n, seen);"),
        // C's type is the one that every such pointer has
        (
            "sort<C>(ctx: &mut C, f: extern fn(&mut C, &i32))",
            "let f: extern fn(&mut u64, &i32) = seen; sort(&mut n, f);",
        ),
        (
            "any<C>(ctx: &mut C, f: extern fn(&mut C, &i32) -> bool) -> bool",
            "let _ = any(&mut n, found);",
        ),
        // what `C` stands for may be behind any pointer
        (posted, "posted(&mut n, told);"),
        (maybe, "maybe(Some(one)); maybe(None);"),
        ("items(f: extern fn(&[i32]))", "items(all);"),
    ] {
        success(check(declaration, body));
    }
    for (declaration, body, expected) in [
        (
            "each<C>(ctx: &mut C, f: extern fn(&mut C, &u32))",
            "",
            "`extern fn(&mut C, &u32)` does not match `void (*)(void *, const int32_t *)`",
        ),
        (
            "each<C>(ctx: &mut C, f: extern fn(&mut C, &i32) -> bool)",
            "",
            "`extern fn(&mut C, &i32) -> bool` does not match `void (*)(void *, const int32_t *)`",
        ),
        (
            "each<C>(ctx: &mut C, f: extern fn(&mut C, &mut i32))",
            "",
            "`extern fn(&mut C, &mut i32)` does not match `void (*)(void *, const int32_t *)`",
        ),
        (
            "items(f: extern fn(&i32))",
            "",
            "`extern fn(&i32)` does not match `void (*)(const int32_t *, size_t)`",
        ),
        (
            "number<C>(ctx: &mut C, f: extern fn(&mut C, i32))",
            "",
            "`extern fn(&mut C, i32)` does not match `void (*)(size_t, int32_t)`",
        ),
        (
            "fixed<C>(ctx: &mut C, f: extern fn(&mut C, i32))",
            "",
            "`extern fn(&mut C, i32)` does not match `void (*)(const struct state *, int32_t)`",
        ),
        (
            posted,
            variable,
            "this argument does not have the C type that `posted` takes",
        ),
    ] {
        let out = check(declaration, body);
        assert!(!out.status.success(), "{declaration} {body}");
        assert!(text(&out).contains(expected), "{}", text(&out));
        assert_eq!(text(&out).matches("error[").count(), 1, "{}", text(&out));
    }
}

/// `const Ptr<T>` in an import block is C's `const T *`, which the header
/// check compares exactly; the mark adds no type (D126, M1-615).
#[test]
fn a_const_mark_spells_a_pointer_to_const() {
    let w = Workspace::new();
    let check = |source: &str| {
        w.write("main.prvb", source);
        w.run(&["check", "main.prvb"])
    };
    let import = |params: &str| {
        format!(
            "use std::ffi::{{c_char, c_int}};\n\
             import c \"string.h\" {{ trusted \"C standard\" fn strlen(s: {params}) -> usize; }}\n\
             import c \"unistd.h\" {{ trusted \"POSIX\" fn execv(path: const Ptr<c_char>, argv: const Ptr<Ptr<c_char>>) -> c_int; }}\n\
             fn main() -> u32 {{ 42u32 }}\n"
        )
    };
    // `size_t strlen(const char *s)`, `int execv(const char *, char *const [])`
    success(check(&import("const Ptr<c_char>")));
    // without the mark, `char *` is not `const char *`
    let unmarked = check(&import("Ptr<c_char>"));
    assert!(
        !unmarked.status.success() && text(&unmarked).contains("P0909"),
        "{}",
        text(&unmarked)
    );
    // the mark on the inner pointer is `const char **`, not `char *const *`
    let inner = check(
        "use std::ffi::{c_char, c_int};\n\
         import c \"unistd.h\" { trusted \"POSIX\" fn execv(path: const Ptr<c_char>, argv: Ptr<const Ptr<c_char>>) -> c_int; }\n\
         fn main() -> u32 { 42u32 }\n",
    );
    assert!(
        !inner.status.success() && text(&inner).contains("P0909"),
        "{}",
        text(&inner)
    );
    // the mark outside an import block, and on a type that is not `Ptr`
    for source in [
        "use std::ffi::c_char;\nfn length(s: const Ptr<c_char>) -> usize { 0usize }\nfn main() -> u32 { 42u32 }\n",
        "use std::ffi::c_int;\nimport c \"stdlib.h\" { trusted \"C standard\" fn abs(n: const c_int) -> c_int; }\nfn main() -> u32 { 42u32 }\n",
    ] {
        let misused = check(source);
        assert!(
            !misused.status.success() && text(&misused).contains("P0131"),
            "{}",
            text(&misused)
        );
    }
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
    success(w.run(&["build", "--manifest-path", "hello-world.prvb"]));
    assert!(state.join(&entry).join("target/dev/hello-world").is_file());
    assert_eq!(names(&w.0), ["hello-world.prvb"]);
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
fn replacement_std_clients_can_use_declared_laws_but_not_hidden_bodies() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("custom")).unwrap();
    w.write(
        "custom/lib.prvb",
        r#"pub spec mod hidden {
    pub logic fn tag() -> Nat;
    pub logic fn positive() -> @(tag() > 0);
}
impl mod hidden {
    logic fn tag() -> Nat { 7 }
    logic fn positive() -> @(tag() > 0) { _ }
}
"#,
    );
    let std = w.0.join("custom");
    let args = ["check", "--std", std.to_str().unwrap(), "main.prvb"];
    w.write("main.prvb", "use std::hidden::{tag, positive};\nlogic fn ok() -> @(tag() > 0) { positive() }\nfn main() {}\n");
    success(w.run(&args));
    for body in [
        "logic fn leak() -> @(tag() === 7) { _ }\nfn main() {}",
        "fn main() { prove!(tag() === 7); }",
    ] {
        w.write("main.prvb", format!("use std::hidden::tag;\n{body}\n"));
        let rejected = w.run(&args);
        assert!(!rejected.status.success());
        let message = text(&rejected);
        assert!(
            message.contains("P0312") && message.contains("main.prvb:2:"),
            "{message}"
        );
    }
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

/// The proofs of `Arc` need the order that each of its steps names
/// (`mach.atomic.step`): with a weaker one, std isn't accepted.
#[test]
fn a_weaker_order_in_arc_is_refused() {
    let weaker = [
        // what the other owners did comes before the last one drops
        ("            Release {},", "            Relaxed {},"),
        ("fence_acquiring(Acquire {}, more)", "acquired(more)"),
        // a new owner sees the value that the others wrote
        ("            Acquire {},", "            Relaxed {},"),
    ];
    std::thread::scope(|threads| {
        for (order, weak) in weaker {
            threads.spawn(move || {
                let w = Workspace::new();
                let std = w.0.join("std");
                copy_sources(
                    concat!(env!("CARGO_MANIFEST_DIR"), "/../../../std").as_ref(),
                    &std,
                );
                let arc = std.join("sync/arc_impl.prvb");
                let text = fs::read_to_string(&arc).unwrap();
                assert_eq!(text.matches(order).count(), 1, "`{order}` in {arc:?}");
                fs::write(&arc, text.replace(order, weak)).unwrap();
                w.write("main.prvb", "fn main() {}\n");
                let out = w.run(&["check", "--std", "std", "main.prvb"]);
                let message = String::from_utf8_lossy(&out.stderr);
                assert!(!out.status.success(), "`{weak}` is accepted");
                assert!(message.contains("arc_impl.prvb"), "{message}");
                assert!(message.contains("P0312"), "{message}");
            });
        }
    });
}

/// A body that depends on the whole program is checked again after every
/// edit of it. The examples use closures, scopes, loops and trait values.
#[test]
fn no_body_of_the_examples_depends_on_the_whole_program() {
    let w = Workspace::new();
    let examples = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let examples = examples.join("../../../examples/iterators");
    for part in ["src", "tests"] {
        copy_sources(&examples.join(part), &w.0.join(part));
    }
    fs::copy(examples.join("Proverb.toml"), w.0.join("Proverb.toml")).unwrap();
    let mut build = w.command(&["test", "--no-run"]);
    let output = build.env("PROVERB_WIDE_READS", "1").output().unwrap();
    let log = text(&output);
    let wide = "bodies whose check read the whole program: ";
    let counts: Vec<_> = log.lines().filter_map(|l| l.strip_prefix(wide)).collect();
    assert!(
        counts.len() > 10 && counts.iter().all(|n| *n == "0"),
        "{log}"
    );
}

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

#[test]
fn std_tests_select_checkout_sources_and_propagate_failures() {
    let w = Workspace::new();
    assert!(!w.run(&["test", "--std"]).status.success());
    copy_sources(&root().join("std"), &w.0.join("std"));
    let file = "std/test/tests.prvb";
    // Change only the on-disk test module. The installed compiler has
    // neither this test nor even the original test source.
    w.write(
        file,
        r#"
use std::test::{expect, TestResult};
#[test]
fn fails() -> TestResult { expect(false) }
#[test]
fn passes() -> TestResult { expect(true) }
"#,
    );
    let list = success(w.run(&["test", "--std", "--", "--list"]));
    assert!(
        String::from_utf8_lossy(&list.stdout).contains("test::tests::fails: test"),
        "{}",
        String::from_utf8_lossy(&list.stdout)
    );
    success(w.run(&[
        "test",
        "--std",
        "test::tests::passes",
        "--",
        "--exact",
        "--require-match",
    ]));
    let fail = w.run(&["test", "--std", "test::tests::fails"]);
    assert!(!fail.status.success());
    assert!(
        String::from_utf8_lossy(&fail.stdout).contains("test::tests::fails"),
        "{}",
        String::from_utf8_lossy(&fail.stdout)
    );
    let conflict = w.run(&["test", "--std", "--lib"]);
    assert_eq!(conflict.status.code(), Some(2));
}

#[test]
fn chapter13_uses_the_selected_library_from_resolution_through_execution() {
    let src = Workspace::new();
    let library = Workspace::new();
    copy_sources(
        &PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../std"),
        &library.0,
    );
    let ops = fs::read_to_string(library.0.join("ops.prvb")).unwrap();
    src.write(
        "main.prvb",
        "use std::ops::revision; fn main() -> u32 { revision() }",
    );
    for expected in [17, 23] {
        library.write(
            "ops.prvb",
            format!("{ops}\npub fn revision() -> u32 {{ {expected}u32 }}\n"),
        );
        let out = src.run(&[
            "run",
            "--backend",
            "c",
            "--std",
            library.0.to_str().unwrap(),
            "main.prvb",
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
    let run = w.run(&["run", "--backend", "c", "main.prvb"]);
    assert_eq!(run.status.code(), Some(42), "{}", text(&run));
    let check = ["check", "--executable", "main.prvb"];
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
    // nor can a program call the function that makes the roots for the entry
    for (source, code) in [
        ("fn main() { let (a, h, g) = std::perm::start(); }", "P0102"),
        (
            "use std::perm::start; fn main() { let (a, h, g) = start(); }",
            "P0103",
        ),
    ] {
        w.write("main.prvb", source);
        let out = w.run(&check);
        assert_eq!(out.status.code(), Some(1));
        assert!(text(&out).contains(code), "{}", text(&out));
        assert!(text(&out).contains("`start`"), "{}", text(&out));
    }
}

#[test]
fn a_file_that_is_not_a_program_hides_the_errors_that_follow_from_it() {
    let w = Workspace::new();
    w.write(
        "Proverb.toml",
        "[package]\nname = \"broken\"\nversion = \"0.1.0\"\n",
    );
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("src/lib.prvb", "mod a; mod b;");
    w.write(
        "src/b.prvb",
        "use super::a::inner::f; fn g() -> u32 { f() }",
    );
    let inner = "pub mod inner { pub fn f() -> u32 { 1u32 } }";
    w.write("src/a.prvb", format!("{inner} fn h( -> u32 {{ 1u32 }}"));
    let out = w.run(&["check", "--lib"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(text(&out).contains("P0010"), "{}", text(&out));
    assert!(!text(&out).contains("P0103"), "{}", text(&out));
    assert!(!text(&out).contains("src/b.prvb"), "{}", text(&out));
    w.write("src/a.prvb", format!("{inner} fn h() -> u32 {{ 1u32 }}"));
    success(w.run(&["check", "--lib"]));
}

#[test]
fn chapter13_reports_the_admitted_environment_and_actual_grants() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        "use std::perm::Abort; fn main() -> u32 needs(Abort) { 42u32 }",
    );
    let args = ["check", "--trust-report", "proofs.json", "main.prvb"];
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
    // std's `start` grants `main` the roots it takes, as ordinary
    // parameters (`fn.entry.roots`)
    assert_eq!(
        report["grants"].as_array().map(|g| g.len()),
        Some(1),
        "{report}"
    );
    // std::perm re-exports the authority. The report names its declaration.
    assert_eq!(
        report["grants"][0]["named"]["name"],
        "foundation::perm::Abort"
    );
    assert!(report["entry"].as_str().unwrap().ends_with("main"));
    let out = w.run(&["check", "--trust-report", "main.prvb", "main.prvb"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(text(&out).contains("would overwrite an input"));
}

#[test]
fn chapter13_checks_generic_addresses_passed_to_accessors() {
    let w = Workspace::new();
    for (ty, callback, grows) in [
        ("T", "deep", false),
        ("Wrap<T>", "deep", true),
        ("Wrap<T>", "callback", true),
    ] {
        let local = if callback == "callback" {
            "let callback: fn(Wrap<T>) -> u32 = deep;"
        } else {
            ""
        };
        w.write(
            "main.prvb",
            format!(
                "struct Wrap<T> {{ v: T }}
             fn pick<U>(x: &u32, _f: fn(U) -> u32) -> &u32 {{ x }}
             fn deep<T>(_value: T) -> u32 {{
                 let n = 42u32;
                 {local}
                 let held = &pick<{ty}>(&n, {callback});
                 held
             }}"
            ),
        );
        for profile in ["dev", "release"] {
            let out = w.run(&["check", "--profile", profile, "main.prvb"]);
            if grows {
                assert_eq!(out.status.code(), Some(1), "{}", text(&out));
                assert!(text(&out).contains("P0237"), "{}", text(&out));
            } else {
                success(out);
            }
        }
    }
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
            let out = w.run(&["check", "--profile", profile, "main.prvb"]);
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
    let args = ["check", "main.prvb"];
    for (src, code) in [
        ("fn unused() -> u32;", "P0115"),
        ("fn claim() -> u32 gives(@(false));", "P0115"),
        ("fn claim() -> u32; fn call() -> u32 { claim() }", "P0115"),
        ("fn later() -> u32 { .. }", "P0111"),
        (
            r#"import c "cache.h" { fn reset_cache(); } fn f() { reset_cache(); }"#,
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
    // an unused import without `trusted` is accepted once its header
    // confirms it (`trust.import.check`)
    w.write("cache.h", "void unused(void);\n");
    w.write(
        "main.prvb",
        r#"import c "cache.h" { fn unused(); } fn main() {}"#,
    );
    success(w.run(&args));
}

#[test]
fn test_build_json_includes_diagnostics_and_never_runs_a_guest() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"suite\"\n");
    let args = ["test", "--json", "--no-run", "--offline"];
    w.write("src/lib.prvb", "fn outer() { #[test] fn inner() {} }");
    let rejected = w.run(&args);
    assert_eq!(rejected.status.code(), Some(1), "{}", text(&rejected));
    let events = |out: &Output| {
        String::from_utf8_lossy(&out.stdout)
            .lines()
            .map(|line| serde_json::from_str::<Value>(line).unwrap())
            .collect::<Vec<_>>()
    };
    assert!(
        events(&rejected).iter().any(|d| {
            d["code"] == "P0018"
                && d["message"] == "a test must be a module-level function"
                && d["help"][0]["text"]
                    .as_str()
                    .is_some_and(|h| h.contains("#[test]"))
                && d["file"]
                    .as_str()
                    .is_some_and(|f| f.ends_with("src/lib.prvb"))
        }),
        "{}",
        text(&rejected)
    );
    w.write(
        "src/lib.prvb",
        "struct Bad {} #[test] fn wrong() -> Bad { Bad {} }",
    );
    let rejected = w.run(&args);
    assert_eq!(rejected.status.code(), Some(1), "{}", text(&rejected));
    assert!(
        events(&rejected).iter().any(|d| {
            d["code"] == "P0904"
                && d["message"].as_str().is_some_and(|m| {
                    m.contains("test result does not implement std::test::Termination")
                })
        }),
        "{}",
        text(&rejected)
    );
    w.write("src/lib.prvb", "#[test] fn wrong(x: u32) {}");
    let rejected = w.run(&args);
    assert_eq!(rejected.status.code(), Some(1), "{}", text(&rejected));
    assert!(
        !text(&rejected).contains("test result does not implement"),
        "{}",
        text(&rejected)
    );
    w.write("src/lib.prvb", "#[test] fn passes() {}");
    let built = success(w.run(&args));
    let rows = events(&built);
    assert!(
        rows.iter().any(|d| d["event"] == "built"),
        "{}",
        text(&built)
    );
    assert!(rows.iter().all(|d| d["event"] != "finished"));
}

#[test]
fn chapter13_checks_unused_initializers() {
    let w = Workspace::new();
    let args = ["check", "main.prvb"];
    for (src, code) in [
        ("const BAD: u32 = true;", "P0200"),
        ("static BAD: u32 = true;", "P0200"),
        ("const BAD: u32 = 4u32 / 0u32;", "P0207"),
        (
            "#[derive(!Discard)] struct Ticket {} static T: Ticket = Ticket {};",
            "P0227",
        ),
        ("static NONE: u32 = 4u32 / 0u32;", "P0207"),
        ("static mut CELL: u32 = true;", "P0200"),
        ("static X: u32 = 3u32; const Y: u32 = X;", "P0330"),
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
        "const X: u32 = 42u32; const Y: u32 = X; static PENDING: u32 = 3u32; \
         static mut CELL: u32 = 3u32; fn main() {}",
    );
    success(w.run(&args));
}

#[test]
fn chapter13_constructor_facts_require_sameness_across_edits() {
    let w = Workspace::new();
    // `==` on a `May` is not known to be sameness, as it is on an `Option`
    // (`logic.hole.laws`)
    let run = |op: &str| {
        w.write(
            "main.prvb",
            format!(
                "use std::logical::PartialEquiv;
                 #[derive(Model(derive(PartialEquiv)))]
                 enum May {{ No, Yes(u32) }}
                 fn get(m: May) -> u32 needs(@(matches!(m, May::Yes(_)))) {{ 1 }}
                 fn wrap(m: May, x: u32) -> u32 needs(h: @(m {op} May::Yes(x))) {{ get(m) }}
                 fn some(m: Option<u32>) -> u32 needs(@(matches!(m, Some(_)))) {{ 1 }}
                 fn both(m: Option<u32>, x: u32) -> u32 needs(h: @(m == Some(x))) {{ some(m) }}"
            ),
        );
        w.run(&["check", "main.prvb"])
    };
    for forget in [false, true] {
        success(run("==="));
        if forget {
            w.forget();
        }
        let out = run("==");
        assert_eq!(out.status.code(), Some(1), "{}", text(&out));
        assert!(
            text(&out).contains("error[P0312]: cannot prove the condition required by this call"),
            "{}",
            text(&out)
        );
    }
    success(run("==="));
}

#[test]
fn chapter13_wrong_arithmetic_proof_reports_the_obligation() {
    let w = Workspace::new();
    for (ty, op, expected) in [
        ("u32", "+", "a + b < pow2(32)"),
        ("usize", "*", "a * b < pow2(usize::BITS)"),
        ("i16", "/", "b != 0 && !(a == -pow2(16 - 1) && b == -1)"),
        ("u8", "-", "b <= a"),
    ] {
        w.write(
            "main.prvb",
            format!("fn f(a: {ty}, b: {ty}, h: @(a < 10)) -> {ty} {{ a {op} b by h }}"),
        );
        let out = w.run(&["check", "main.prvb"]);
        let msg = text(&out);
        assert!(
            !out.status.success()
                && msg.contains("P0312")
                && msg.contains(&format!("does not prove `{expected}`")),
            "{msg}"
        );

        w.write(
            "main.prvb",
            format!("fn f(a: {ty}, b: {ty}) -> {ty} {{ a {op} b }}"),
        );
        let out = w.run(&["check", "main.prvb"]);
        let msg = text(&out);
        assert!(
            !out.status.success()
                && msg.contains("P0312")
                && msg.contains(&format!("cannot prove `{expected}`"))
                && msg.contains("`by`"),
            "{msg}"
        );
    }
}

#[test]
fn chapter13_pointer_width_proofs_are_target_independent() {
    let w = Workspace::new();
    for bits in [32, 64] {
        let width = bits.to_string();
        let width = width.as_str();
        let check = |ty: &str, bits: &str| {
            w.write(
                "main.prvb",
                format!(
                    "use std::logical::pow2;
                fn next(i: {ty}, h: @(i + 1 < pow2({bits}))) -> {ty} {{ i + 1 by h }}"
                ),
            );
            w.run(&["check", "--pointer-width", width, "main.prvb"])
        };
        success(check("usize", "usize::BITS"));
        success(check("usize", "isize::BITS"));
        success(check("usize", "usize::BITS + 0"));
        w.write("main.prvb", "use std::logical::pow2;
            logic fn same(i: Nat, h: @(i + 1 < pow2(usize::BITS))) -> @(i + 1 < pow2(usize::BITS)) { h }
            fn next(i: usize, h: @(i + 1 < pow2(usize::BITS))) -> usize { i + 1 by same(i, h) }");
        success(w.run(&["check", "--pointer-width", width, "main.prvb"]));
        let signed = |exp: &str| {
            w.write("main.prvb", format!("use std::logical::pow2;
              fn sum(a: isize, b: isize, h: @(-pow2({exp}) <= a + b && a + b < pow2({exp}))) -> isize {{
                a + b by h
              }}"));
            w.run(&["check", "--pointer-width", width, "main.prvb"])
        };
        success(signed("usize::BITS - 1"));
        for exponent in [(bits - 1).to_string(), format!("{width} - 1")] {
            let wrong = signed(&exponent);
            assert!(
                !wrong.status.success() && text(&wrong).contains("P0312"),
                "{}",
                text(&wrong)
            );
        }
        let fixed = format!("u{width}");
        success(check(&fixed, width));
        let wrong = check(&fixed, "usize::BITS");
        assert!(
            !wrong.status.success() && text(&wrong).contains("P0312"),
            "{}",
            text(&wrong)
        );
        for bits in [width, &format!("{width} + 0")] {
            let wrong = check("usize", bits);
            let msg = text(&wrong);
            assert!(
                !wrong.status.success() && msg.contains("P0312") && msg.contains("usize::BITS"),
                "{msg}"
            );
        }
    }
}

#[test]
fn chapter13_named_let_preserves_only_nonmoving_scrutinees() {
    let w = Workspace::new();
    let check = |after_move: &str| {
        w.write(
            "main.prvb",
            format!(
                "struct Kept {{ n: u32 }}
                 fn get(m: Option<u32>, x: u32) -> u32 needs(@(m === Some(x))) {{ x }}
                 fn copied(m: Option<u32>) -> u32 {{
                     h: let Some(x) = m else {{ return 0; }};
                     get(m, x)#(h)
                 }}
                 fn moved(m: Option<Kept>) -> Kept {{
                     let Some(x) = m else {{ return Kept {{ n: 0 }}; }};
                     {after_move}
                 }}"
            ),
        );
        w.run(&["check", "main.prvb"])
    };
    success(check("x"));
    let wrong = check("match m { Some(y) => y, None => x }");
    assert!(
        !wrong.status.success() && text(&wrong).contains("P0310"),
        "{}",
        text(&wrong)
    );
}

#[test]
fn chapter13_named_alternatives_pass_the_arm_proof_to_the_shared_body() {
    let w = Workspace::new();
    let check = |last: u32| {
        w.write(
            "main.prvb",
            format!(
                "fn edge(n: u32) -> u32 needs(@(matches!(n, 0 | {last}))) {{ n }}
                 fn f(n: u32) -> u32 {{
                     match n {{
                         h: 0 | 255 => edge(n)#(h),
                         _ => 1,
                     }}
                 }}"
            ),
        );
        w.run(&["check", "main.prvb"])
    };
    success(check(255));
    let wrong = check(254);
    assert!(
        !wrong.status.success()
            && text(&wrong).contains("P0200")
            && text(&wrong).contains("expected logical type"),
        "{}",
        text(&wrong)
    );
}

#[test]
fn chapter13_linear_proves_only_from_the_facts_of_this_check() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"proofs\"\n");
    let check = |bound: &str, goal: &str, procedure: &str| {
        w.write(
            "src/lib.prvb",
            format!(
                "fn trans(a: u32, b: u32, c: u32) needs(@(a < b), @({bound})) {{
                let _h = prove!({goal}){procedure};
            }}"
            ),
        );
        w.run(&["check", "--verify-incremental"])
    };
    // Two strict inequalities imply a gap of at least two.
    for goal in ["a < c", "a + 2 <= c", "a < b && a + 2 <= c"] {
        for procedure in ["", " by linear"] {
            if goal.contains("&&") && !procedure.is_empty() {
                continue;
            }
            success(check("b < c", goal, procedure));
            let bad = check("c < b", goal, procedure);
            assert!(
                !bad.status.success() && text(&bad).contains("P0312"),
                "{}",
                text(&bad)
            );
            success(check("b < c", goal, procedure));
        }
    }
}

#[test]
fn chapter13_linear_uses_asserted_and_returned_decisions() {
    let w = Workspace::new();
    let check = |condition: &str| {
        w.write(
            "main.prvb",
            format!(
                "fn require(c: bool) needs(&Abort) gives(@c) {{ if !c {{ abort!() }} }}
             fn total(a: u32, b: u32) -> u32 needs(&Abort) {{
                 assert({condition});
                 a + b
             }}
             fn difference(a: u32, b: u32) -> u32 needs(&Abort) {{
                 let ok = a < b;
                 require(ok);
                 b - a
             }}
             fn increment(a: u32) -> u32 needs(&Abort) {{
                 assert(a == 3u32);
                 a + 1u32
             }}"
            ),
        );
        w.run(&["check", "main.prvb"])
    };
    success(check("a <= 4294967295u32 - b"));
    let wrong = check("a <= 4294967295u32");
    assert!(
        !wrong.status.success() && text(&wrong).contains("P0312") && text(&wrong).contains("a + b"),
        "{}",
        text(&wrong)
    );
}

#[test]
fn chapter13_linear_uses_known_layout_measurements_as_coefficients() {
    let w = Workspace::new();
    let check = |ty: &str| {
        w.write(
            "main.prvb",
            format!(
                r#"use foundation::logical::Nat;
use foundation::mem::{{layout_size, layout_align}};
logic fn width<T>(a: Nat, b: Nat, h: @(a === b * layout_size<{ty}>())) -> @(a === 2 * b) {{
    prove!(_) by linear
}}
logic fn stride(a: Nat, b: Nat, h: @(a === layout_align<[u32; 4]>() * b)) -> @(a === b * 4) {{
    prove!(_) by linear
}}"#
            ),
        );
        w.run(&["check", "main.prvb"])
    };
    success(check("u16"));
    for ty in ["u32", "T"] {
        let wrong = check(ty);
        assert!(
            !wrong.status.success() && text(&wrong).contains("P0312"),
            "{}",
            text(&wrong)
        );
    }
}

#[test]
fn chapter13_linear_uses_the_library_power_at_a_numeral() {
    let w = Workspace::new();
    let check = |bits| {
        w.write(
            "main.prvb",
            format!(
                "use std::logical::pow2;
             fn seven() -> (r: u32) gives(@(r === 7)) {{ 7 }}
             fn inc() -> u32 {{
                 let s = seven();
                 let h = prove!(s + 1 < pow2({bits})) by linear;
                 s + 1 by h
             }}
             fn total(a: u32, b: u32, c: u32, h: @(a + b + c < pow2(32))) -> u32 {{
                 a + b + c by h
             }}"
            ),
        );
        w.run(&["check", "main.prvb"])
    };
    success(check(32));
    let wrong = check(3);
    assert!(
        !wrong.status.success() && text(&wrong).contains("P0312"),
        "{}",
        text(&wrong)
    );
}

#[test]
fn chapter13_logical_parameter_equality_is_reflexive() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        "fn f<T: Logical>(a: &T) -> @(snap!(a) === snap!(a)) { _ }",
    );
    success(w.run(&["check", "main.prvb"]));
}

#[test]
fn chapter13_logical_parameter_captures_agree_in_proofs() {
    let w = Workspace::new();
    let args = ["check", "main.prvb"];
    w.write(
        "main.prvb",
        "fn captures<T: Logical>(a: &T) -> @(snap!(a) === model!(a)) {
            prove!(snap!(a) === a);
            _
        }
        fn field<T: Logical>(pair: &(T, T)) -> @(snap!(pair.0) === snap!(pair.0)) { _ }
        fn value<T: Logical>(a: T) -> @(snap!(a) === a) { _ }",
    );
    success(w.run(&args));

    w.write(
        "main.prvb",
        "fn distinct<T: Logical>(a: &T, b: &T) -> @(snap!(a) === snap!(b)) { _ }",
    );
    let out = w.run(&args);
    assert!(
        !out.status.success() && text(&out).contains("P0312"),
        "{}",
        text(&out)
    );
}

#[test]
fn chapter13_generic_length_proofs_distinguish_const_binders() {
    let w = Workspace::new();
    let args = ["check", "main.prvb"];
    let src = "fn get<const N: usize, const M: usize>(xs: [u32; N], _ys: [u32; M], i: usize, h: @(i < N)) -> u32 {
            xs[i] by h
        }";
    w.write("main.prvb", src);
    success(w.run(&args));
    w.write("main.prvb", src.replace("i < N", "i < M"));
    let out = w.run(&args);
    assert!(
        !out.status.success()
            && text(&out).contains("P0312")
            && text(&out).contains("i < xs.len()"),
        "{}",
        text(&out)
    );
}

/// GCC 12 and 13 lose a pointer that a call finds in a structure it is
/// passed straight from behind another pointer (`copied` in the C
/// backend's `emit.rs`), so the call is passed a local copy.
#[test]
fn c_calls_take_a_structure_behind_a_pointer_from_a_local() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        "use std::lifetime::{Lifetime, RefMut};
struct Slot<k: Lifetime> { r: Option<RefMut<k, u32>> }
fn same<k: Lifetime>(r: Option<RefMut<k, u32>>) -> Option<RefMut<k, u32>> { r }
fn take<k: Lifetime>(s: &mut Slot<k>) -> Option<RefMut<k, u32>> {
    let x = same(s.r);
    s.r = None;
    x
}
fn main() -> u32 {
    let mut v = 1u32;
    {
        using v.lend_mut() as r {
            let mut s = Slot { r: Some(r) };
            match take(&mut s) {
                Some(mut item) => { item.deref_mut() = 7; },
                None => {},
            }
        }
    }
    v
}
",
    );
    for profile in ["dev", "release"] {
        let ran = w.run(&["run", "main.prvb", "--backend", "c", "--profile", profile]);
        assert_eq!(ran.status.code(), Some(7), "{profile}: {}", text(&ran));
    }
    success(w.run(&[
        "build",
        "main.prvb",
        "--backend",
        "c",
        "--emit",
        "c",
        "-o",
        "main.c",
    ]));
    let c = fs::read_to_string(w.0.join("main.c")).unwrap();
    // The indirect load is a byte copy. The argument is still a local,
    // evaluated before the call. Its type number depends on erasure.
    assert!(
        c.lines()
            .any(|line| line.contains(" pv_arg0 = pv_read") && line.ends_with("(&(s->r));")),
        "{c}"
    );
    assert!(c.contains("(pv_arg0);"), "{c}");
}

/// A place whose type has no value at run time is returned as nothing, from
/// a shared body too.
#[test]
fn a_function_returns_a_borrowed_permission() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write(
        "Proverb.toml",
        "[package]\nname = \"returned_permission\"\n",
    );
    w.write(
        "src/main.prvb",
        include_str!("../../elab/tests/returned-permission.prvb"),
    );
    for backend in backends() {
        for profile in ["dev", "release"] {
            let out = w.run(&["run", "--backend", backend, "--profile", profile]);
            assert_eq!(
                out.status.code(),
                Some(42),
                "{backend} {profile}: {}",
                text(&out)
            );
        }
    }
}

#[test]
fn index_and_range_need_bounds_proofs() {
    let w = Workspace::new();
    for (source, access) in [
        ("fn f(a: &[u32], i: usize) -> u32 { a[i] }", "a[i]"),
        (
            "fn f() -> u32 { let a = [10u32, 20]; a[4294967296] }",
            "a[4294967296]",
        ),
        (
            "fn size(a: &[u32]) -> usize { a.len() } fn f(a: &[u32], i: usize) -> usize { size(&a[..i]) }",
            "a[..i]",
        ),
        (
            "fn f(a: &[u32], i: usize, j: usize) -> u32 needs(@(i < a.len())) { let x = a[i]; let y = a[j]; x + y }",
            "a[j]",
        ),
        (
            "fn f(a: &[u32], i: usize, x: u32) -> u32 { if x < 3 && a[i] < 5 { 1 } else { 2 } }",
            "a[i]",
        ),
        (
            "fn f(a: &[u32], i: usize) -> u32 { if h: a[i] < 5 { 1 } else { 2 } }",
            "a[i]",
        ),
    ] {
        w.write("main.prvb", source);
        let out = w.run(&["check", "main.prvb"]);
        let rendered = text(&out);
        assert!(
            !out.status.success() && rendered.contains("P0312"),
            "{rendered}"
        );
        assert!(
            rendered.contains(&format!("cannot prove that `{access}` is in bounds")),
            "{rendered}"
        );
        assert!(
            rendered.contains("a bounds proof is needed here"),
            "{rendered}"
        );
        assert!(
            rendered.contains(&format!("main.prvb:1:{}", source.find(access).unwrap() + 1)),
            "{rendered}"
        );
    }
}

#[test]
fn a_bounds_failure_does_not_label_other_accesses() {
    // i < len entails 0 < len. The only missing proof is now the addition.
    let w = Workspace::new();
    w.write("main.prvb", "fn f(a: &[u32], i: usize) -> u32 needs(@(i < a.len())) { let x = a[i]; let y = a[0]; x + y }");
    let out = w.run(&["check", "main.prvb"]);
    let rendered = text(&out);
    assert!(
        !out.status.success() && rendered.contains("P0312"),
        "{rendered}"
    );
    assert!(
        rendered.contains("cannot prove `a + b < pow2(32)`"),
        "{rendered}"
    );
    assert!(!rendered.contains("a bounds proof"), "{rendered}");
}

/// GCC 12 and 13 took the write to change nothing: the slice
/// iterator is a structure read through a pointer into a call that returns
/// the element's address (`copied` in the C backend's `emit.rs`).
#[test]
fn a_write_through_an_iterated_element_survives_optimization() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        "use std::iter::Iterator;
fn main() -> u32 {
    let mut data = [1u32, 2, 3];
    {
        let view = &mut data[..];
        using view.lend_mut() as r {
            let mut it = r.iter_mut();
            match it.next() {
                Some(mut item) => { item.deref_mut() = 7; },
                None => {},
            }
        }
    }
    data[0]
}
",
    );
    for backend in ["c", "llvm", "cranelift"] {
        for profile in ["dev", "release"] {
            let out = w.run(&[
                "run",
                "main.prvb",
                "--backend",
                backend,
                "--profile",
                profile,
            ]);
            assert_eq!(
                out.status.code(),
                Some(7),
                "{backend} {profile}: {}",
                text(&out)
            );
        }
    }
}

#[test]
fn snapshot_of_a_full_slice_reads_the_current_elements() {
    let w = Workspace::new();
    let source = r#"use std::logical::{snapshots, length};

fn array<const N: usize>(a: &[u8; N]) {
    prove!(length(snapshots(snap!(a[..]))) === N);
}

fn slice(s: &[u8]) {
    prove!(snap!(s[..]) === snap!(s));
}

fn local() {
    let mut a = [1u8];
    let old = snap!(a[..]);
    {
        let named = &a[..];
        prove!(snap!(named) === old);
    }
    a[0] = 2;
    let named2 = &a[..];
    prove!(snap!(named2) === snap!(a[..]));
}
"#;
    let args = ["check", "main.prvb"];
    w.write("main.prvb", source);
    success(w.run(&args));

    // The pre-write snapshot cannot stand in for the post-write one.
    let stale = source.replace("snap!(named2) === snap!(a[..])", "snap!(named2) === old");
    w.write("main.prvb", &stale);
    let out = w.run(&args);
    let errors = text(&out);
    assert!(!out.status.success(), "{errors}");
    assert!(
        errors.contains("P0312") && errors.contains("named2"),
        "{errors}"
    );
}

#[test]
fn chapter13_slice_ranges_check_the_written_bounds() {
    let w = Workspace::new();
    let args = ["check", "main.prvb"];
    let src = "fn middle(xs: &[u32], a: usize, b: usize, h: @(a <= b && b <= xs.len())) -> &[u32] {
            &(xs[a..b] by h)
        }
        fn upto(xs: &[u32], a: usize, b: usize, h: @(a <= b + 1 && b < xs.len())) -> &[u32] {
            &(xs[a..=b] by h)
        }
        fn ends(xs: &[u32], a: usize, b: usize, ha: @(a <= xs.len()), hb: @(b <= xs.len())) -> (&[u32], &[u32]) {
            (&(xs[..b] by hb), &(xs[a..] by ha))
        }";
    w.write("main.prvb", src);
    success(w.run(&args));
    for wrong in [
        src.replace("..b] by hb", "..b] by ha"),
        src.replace("a..] by ha", "a..] by hb"),
        src.replace("a..b]", "b..a]"),
        src.replace("a..=b]", "a..b]"),
        src.replace("b < xs.len()", "b <= xs.len()"),
    ] {
        w.write("main.prvb", wrong);
        let out = w.run(&args);
        assert!(
            !out.status.success() && text(&out).contains("P0312"),
            "{}",
            text(&out)
        );
    }
}

#[test]
fn chapter13_proof_tuple_projection_uses_the_selected_component() {
    let w = Workspace::new();
    let args = ["check", "main.prvb"];
    let src = "use std::logical::pow2;
        fn sum(a: u32, b: u32, hs: (@(a + b < pow2(32)), @(a < 10))) -> u32 {
            a + b by hs.0
        }";
    for good in [
        src.to_owned(),
        src.replace(
            "@(a + b < pow2(32)), @(a < 10)",
            "@(a < 10), @(a + b < pow2(32))",
        )
        .replace("hs.0", "hs.1"),
    ] {
        w.write("main.prvb", good);
        success(w.run(&args));
    }
    w.write("main.prvb", src.replace("hs.0", "hs.1"));
    let out = w.run(&args);
    assert!(
        !out.status.success() && text(&out).contains("P0312"),
        "{}",
        text(&out)
    );
}

#[test]
fn chapter13_compound_assignment_uses_the_proved_element_snapshot() {
    let w = Workspace::new();
    let args = ["check", "main.prvb"];
    let src = "use std::logical::pow2;
        fn bump(xs: &mut [u32], i: usize, hi: @(i < xs.len()), ha: @(xs[i] + 1 < pow2(32))) {
            (xs[i] by hi) += 1 by ha;
        }";
    w.write("main.prvb", src);
    success(w.run(&args));
    w.write("main.prvb", src.replace("xs[i] + 1", "xs[i] + 2"));
    let out = w.run(&args);
    assert!(
        !out.status.success() && text(&out).contains("P0312"),
        "{}",
        text(&out)
    );
}

#[test]
fn chapter13_compound_assignment_evaluates_the_place_once() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        "use std::logical::pow2;
         fn bump(n: u32, h: @(n + 1 < pow2(32))) -> u32 {
             let mut x = n;
             x += 1 by h;
             x
         }
         fn main() -> u32 {
             let mut flag = false;
             let mut xs = [40u32, 0u32];
             xs[{ flag = !flag; 0usize }] ^= 2u32;
             if flag { xs[0] } else { 1 }
         }",
    );
    for backend in backends() {
        let run = w.run(&["run", "--backend", backend, "main.prvb"]);
        assert_eq!(run.status.code(), Some(42), "{}", text(&run));
    }
}

#[test]
fn chapter13_preserves_the_proved_operand_across_comparison_links() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        "use std::logical::pow2;
         fn inside(lo: u32, i: u32, n: u32, h: @(i + 1 < pow2(32))) -> bool {
             lo <= (i + 1 by h) < n
         }",
    );
    success(w.run(&["check", "main.prvb"]));
}

#[test]
fn chapter13_derived_records_use_only_the_selected_component_contracts() {
    let w = Workspace::new();
    let args = ["check", "main.prvb"];
    w.write(
        "main.prvb",
        "use std::cmp::PartialEq as Equal;
        use std::logical::PartialEquiv;
        #[derive(Model(derive(PartialEquiv)), Equal)]
        struct Bits { enabled: bool, count: u32 }
        impl Bits { fn eq(&self, _other: &Self) -> bool { false } }
        #[derive(Model(derive(PartialEquiv)), Equal)]
        struct Outer { first: Bits, second: Bits }
        #[derive(Model(derive(PartialEquiv)), Equal)]
        enum Maybe { Empty, Value(u32) }
        fn same(a: Maybe, b: Maybe) -> bool { a == b }",
    );
    success(w.run(&args));

    for bad in [
        // Even a handwritten copy of the derived definition is opaque.
        "use std::logical::{ModelOf, PartialEquiv};
         use std::proof::Goal;
         #[derive(Model, PartialEq)] struct Pair { x: u32, y: u32 }
         impl PartialEquiv for ModelOf<Pair> {
             logic fn equiv(a: Self, b: Self) -> Prop { a.x == b.x && a.y == b.y }
             logic fn symm(a: Self, b: Self, h: @(a == b)) -> @(b == a) { prove!(_) by |g: Goal| g.search(names!(<Self as PartialEquiv>::equiv)) }
             logic fn trans(a: Self, b: Self, c: Self, h1: @(a == b), h2: @(b == c)) -> @(a == c) { prove!(_) by |g: Goal| g.search(names!(<Self as PartialEquiv>::equiv)) }
         }",
        "use std::logical::{ModelOf, PartialEquiv};
         use std::proof::Goal;
         #[derive(Model, PartialEq)] struct R { x: u32, y: u32 }
         impl PartialEquiv for ModelOf<R> {
             logic fn equiv(a: Self, b: Self) -> Prop { a.x == b.x }
             logic fn symm(a: Self, b: Self, h: @(a == b)) -> @(b == a) { prove!(_) by |g: Goal| g.search(names!(<Self as PartialEquiv>::equiv)) }
             logic fn trans(a: Self, b: Self, c: Self, h1: @(a == b), h2: @(b == c)) -> @(a == c) { prove!(_) by |g: Goal| g.search(names!(<Self as PartialEquiv>::equiv)) }
         }",
        "logic fn equiv(a: Nat, b: Nat) -> Prop { a === a && b === b }
         fn bad() { prove!(equiv(1,2)); }",
    ] {
        w.write("main.prvb", bad);
        let out = w.run(&args);
        assert!(
            !out.status.success() && text(&out).contains("P0312"),
            "{}",
            text(&out)
        );
    }
}

#[test]
fn chapter13_generic_comparisons_receive_inherited_evidence() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        "use std::logical::{PartialEquiv, Equiv};
         logic fn generic<T: Logical + Copy + Equiv>(a:T,b:T) -> Prop { a == b }
         logic fn through<T: Logical + Copy + Equiv>(a:T,b:T) -> Prop { generic(a,b) }
         logic fn direct<T: Logical + Copy + Equiv + PartialEquiv>(a:T,b:T) -> Prop { generic(a,b) }
         logic fn concrete(a:Nat,b:Nat) -> Prop { through(a,b) }",
    );
    success(w.run(&["check", "main.prvb"]));
}

#[test]
fn chapter13_checks_the_implementation_of_a_derived_relation() {
    let w = Workspace::new();
    let source = "use std::logical::{PartialEquiv, ModelOf};
        #[derive(Logical, Copy, PartialEquiv)]
        struct Pair { x: Nat, y: Nat }
        logic fn pairs(a:Pair,b:Pair)->Prop { a == b }
        logic fn witness(a:Pair,b:Pair,h:@(a == b))->@(Pair::equiv(a,b)) { h }
        #[derive(Model(derive(PartialEquiv)))]
        struct Tagged { tag: u32 }
        logic fn tags(a:ModelOf<Tagged>,b:ModelOf<Tagged>)->Prop {a == b}";
    w.write("main.prvb", source);
    let args = ["check", "main.prvb"];
    success(w.run(&args));
    w.write(
        "main.prvb",
        source.replace("@(Pair::equiv(a,b))", "@(a === b)"),
    );
    let wrong = w.run(&args);
    assert!(
        !wrong.status.success() && text(&wrong).contains("P0312"),
        "{}",
        text(&wrong)
    );

    // A generated comparison cannot satisfy a neighboring derive request.
    w.write(
        "main.prvb",
        "use std::logical::PartialEquiv;
        trait Untouched {}
        #[derive(Logical, Copy, PartialEquiv, Untouched)]
        struct Pair { x: Nat, y: Nat }",
    );
    let missing = w.run(&args);
    assert!(
        !missing.status.success() && text(&missing).contains("deriving `Untouched`"),
        "{}",
        text(&missing)
    );
}

#[test]
fn chapter13_model_comparisons_keep_selected_evidence() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        "use std::logical::PartialEquiv;
         logic fn mixed<T: Logical + Copy + PartialEquiv>(a:T, b:T, c:T) -> Prop { a === b == c }
         fn array(a: &[u32; 2], b: &[u32; 2]) needs(h: @(a == b)) { prove!(a == b); }",
    );
    success(w.run(&["check", "main.prvb"]));
}

#[test]
fn chapter13_keeps_path_borrows_until_their_lexical_exit() {
    let w = Workspace::new();
    let pair = "struct Pair { x: u32, y: u32 }";
    let slot = "enum Slot { Empty, Full(u32) }";
    let args = ["check", "main.prvb"];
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
        let out = w.run(&["check", "main.prvb"]);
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
    let args = ["check", "main.prvb"];
    let ticket = "#[derive(!Discard)] struct Ticket { id: u32 }";
    for body in [
        "fn lose(t: Ticket) {}",
        "struct Auto { t: Ticket } impl Drop for Auto { type Needs = (); type NeedsMut = (); type Gives = (); fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {} }",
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

#[test]
fn chapter13_test_bridges_are_checked_before_selection() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"suite\"\n");
    w.write(
        "src/lib.prvb",
        r#"
        #[test] fn passes() {}
        mod inner { #[test] fn reports() -> Result<(), u32> { Err(4294967295u32) } }
    "#,
    );
    let run = |selection: &str| {
        w.run(&[
            "test",
            selection,
            "--",
            "--exact",
            "--require-match",
            "--format",
            "json",
        ])
    };
    let passed = success(run("passes"));
    assert!(String::from_utf8_lossy(&passed.stdout).contains("\"status\":\"ok\""));
    let failed = run("inner::reports");
    assert!(!failed.status.success());
    assert!(
        String::from_utf8_lossy(&failed.stdout).contains("\"code\":4294967295"),
        "{}",
        text(&failed)
    );
    w.write(
        "src/lib.prvb",
        "#[test] fn passes() {} #[test] fn other() { let x = 4294967295u32 + 1u32; }",
    );
    let bad = run("passes");
    assert!(
        !bad.status.success() && text(&bad).contains("P0312"),
        "{}",
        text(&bad)
    );
    assert!(bad.stdout.is_empty());
}

#[test]
fn chapter13_rechecks_inherited_associated_types_after_a_trait_edit() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"suite\"\n");
    w.write(
        "src/lib.prvb",
        "mod values; use values::Value;
         struct S {} impl Value<u32> for S {}
         fn read(x: <S as Value<u32>>::Output) -> u32 { x }",
    );
    let run = |default: &str| {
        w.write(
            "src/values.prvb",
            format!("pub(crate) trait Value<A> {{ type Output = {default}; }}"),
        );
        w.run(&["check", "--timings", "--verify-incremental"])
    };
    for forget in [false, true] {
        success(run("A"));
        assert_reuse(&success(run("A")), "typed-body", 1, 0);
        if forget {
            w.forget();
        }
        let out = run("bool");
        assert_eq!(out.status.code(), Some(1), "{}", text(&out));
        assert!(text(&out).contains("P0200"), "{}", text(&out));
    }
    assert_eq!(reuse_counts(&success(run("A")), "typed-body").1, 1);
    assert_reuse(&success(run("A")), "typed-body", 1, 0);
}

#[test]
fn chapter13_kv_remaps_logical_calls_and_rechecks_opened_equations() {
    for verify in [false, true] {
        let w = Workspace::new();
        fs::create_dir(w.0.join("src")).unwrap();
        w.write("Proverb.toml", "[package]\nname = \"proof_replay\"\n");
        let check = |prefix: &str, value: &str, ty: &str| {
            w.write(
                "src/lib.prvb",
                format!(
                    "{prefix}logic fn zero() -> {ty} {{ {value} }}
                     logic fn law() -> @(zero() === 0) {{ prove!(zero() === unfold!(zero())) }}"
                ),
            );
            let mut args = vec!["check", "--timings"];
            if verify {
                args.push("--verify-incremental");
            }
            w.command(&args).output().unwrap()
        };
        let cold = success(check("", "0", "Nat"));
        assert_reuse(&cold, "typed-body", 0, 2);
        let prefix = "fn before() {}\n";
        let moved = success(check(prefix, "0", "Nat"));
        assert_reuse(&moved, "typed-body", 2, 1);
        assert_reuse(&moved, "typed-export", 0, 3);
        let stale = check(prefix, "1", "Nat");
        assert_reuse(&stale, "typed-body", 2, 1);
        assert!(
            !stale.status.success() && text(&stale).contains("P0312"),
            "{}",
            text(&stale)
        );
        let invalid = check(prefix, "true", "bool");
        assert!(
            !invalid.status.success() && text(&invalid).contains("P0200"),
            "{}",
            text(&invalid)
        );
        assert_reuse(&invalid, "typed-body", 1, 2);
        assert_reuse(&success(check(prefix, "0", "Nat")), "typed-body", 3, 0);
    }
}

#[test]
fn chapter13_kv_replays_typed_bodies_across_processes() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"suite\"\n");
    let check = || w.run(&["check", "--timings", "--verify-incremental"]);
    w.write(
        "src/lib.prvb",
        "fn leaf() -> u32 { 1u32 } fn caller() -> u32 { leaf() }",
    );
    let cold = success(check());
    let (_, typed) = reuse_counts(&cold, "typed-body");
    assert!(typed >= 2, "{}", text(&cold));
    assert!(w.0.join(DATABASE).join("SHARDS").exists());
    assert_reuse(&cold, "typed-export", 0, 2);
    let warm = success(check());
    assert_reuse(&warm, "typed-body", typed, 0);
    // Replaying types still hands both functions to export.
    assert_reuse(&warm, "typed-export", 0, 2);
    w.write(
        "src/lib.prvb",
        "fn leaf() -> u32 { 2u32 } fn caller() -> u32 { leaf() }",
    );
    assert_reuse(&success(check()), "typed-body", typed - 1, 1);
    w.write(
        "src/lib.prvb",
        "fn leaf() -> u32 { 4294967295u32 + 1u32 } fn caller() -> u32 { leaf() }",
    );
    let invalid = check();
    assert!(
        !invalid.status.success() && text(&invalid).contains("P0312"),
        "{}",
        text(&invalid)
    );
}

#[cfg(jit)]
#[test]
fn chapter13_jitter_reuses_callers_and_checks_before_guest_execution() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"suite\"\n");
    let run = || {
        w.command(&[
            "test",
            "--jit",
            "--release",
            "--cache",
            "--timings",
            "probe",
            "--",
            "--exact",
            "--require-match",
            "--format",
            "json",
        ])
        .output()
        .unwrap()
    };
    let edit = |body: &str, other: &str| {
        w.write(
            "src/lib.prvb",
            format!(
                r#"
        {other}
        fn leaf() -> u32 {{ {body} }}
        fn caller(take: bool) -> u32 {{ if take {{ leaf() }} else {{ untaken() }} }}
        #[test] fn probe() -> Result<(),u32> {{ Err(caller(true)) }}
    "#
            ),
        )
    };
    edit("37u32", "fn untaken() -> u32 { 10u32 }");
    let cold = run();
    let report = |out: &Output, code: u32| {
        assert!(!out.status.success());
        assert!(
            String::from_utf8_lossy(&out.stdout).contains(&format!("\"code\":{code}")),
            "{}",
            text(out)
        );
    };
    report(&cold, 37);
    let (hits, compiled) = reuse_counts(&cold, "jitter-object");
    assert_eq!(hits, 0);
    assert!(compiled >= 3);
    let warm = run();
    report(&warm, 37);
    assert_reuse(&warm, "jitter-object", compiled, 0);
    let resolved = text(&warm);
    let fields: Vec<_> = resolved
        .lines()
        .find(|l| l.contains("jitter-unit"))
        .unwrap()
        .split_whitespace()
        .collect();
    assert_eq!(fields[1].parse::<usize>().unwrap(), compiled);
    assert!(fields[3].parse::<usize>().unwrap() > compiled, "{resolved}");
    edit("37u32", "fn untaken() -> u32 { 19u32 }");
    let untaken = run();
    report(&untaken, 37);
    assert_reuse(&untaken, "jitter-object", compiled, 0);
    edit(
        "4294967295u32",
        "#[test] fn unrelated() {} fn untaken() -> u32 { 19u32 }",
    );
    let changed = run();
    report(&changed, u32::MAX);
    assert_reuse(&changed, "jitter-object", compiled - 1, 1);
    edit("42u32", "fn untaken() -> u32 { 4294967295u32 + 1u32 }");
    let invalid = run();
    assert!(
        !invalid.status.success() && text(&invalid).contains("P0312"),
        "{}",
        text(&invalid)
    );
    assert!(invalid.stdout.is_empty());
    assert!(!text(&invalid).contains("jitter-prepare"));

    // The selected code is back at its original value and has warm native
    // objects. An unreachable failed proof must still prevent every launch.
    edit(
        "37u32",
        "fn untaken() -> u32 { 10u32 } fn obligation() -> u32 gives(@(false)) { 7u32 }",
    );
    let rejected = run();
    assert!(
        !rejected.status.success() && text(&rejected).contains("P0312"),
        "{}",
        text(&rejected)
    );
    assert!(rejected.stdout.is_empty());
    assert!(!text(&rejected).contains("jitter-prepare"));

    // Only the proof depends on the opened body. Changing it invalidates
    // admission even with every native object present. Updating the law
    // restores admission without invalidating the runtime units.
    for (increment, expected) in [(1, 1), (2, 1), (2, 2)] {
        edit(
            "37u32",
            &format!(
                "fn untaken() -> u32 {{ 10u32 }}
             logic fn next(n: Nat) -> Nat {{ n + {increment} }}
             logic fn law(n: Nat) -> @(unfold!(next(n)) === n + {expected}) {{ _ }}"
            ),
        );
        let result = run();
        if increment == expected {
            report(&result, 37);
            assert_reuse(&result, "jitter-object", compiled, 0);
        } else {
            assert!(
                !result.status.success() && text(&result).contains("P0312"),
                "{}",
                text(&result)
            );
            assert!(result.stdout.is_empty() && !text(&result).contains("jitter-prepare"));
        }
    }

    edit("37u32", "fn untaken() -> u32 { 10u32 }");
    let restored = run();
    report(&restored, 37);
    assert_reuse(&restored, "jitter-object", compiled, 0);
}

/// A program in memory ends as its executable does, and has the streams and
/// the process of its command.
#[cfg(jit)]
#[test]
fn chapter13_jitter_runs_programs_like_their_executables() {
    use std::os::unix::process::ExitStatusExt;
    let w = Workspace::new();
    w.write("Proverb.toml", "[package]\nname = \"app\"\n");
    fs::create_dir(w.0.join("src")).unwrap();
    let table = r#"
        struct Two<T> { a: T, b: T }
        fn pair<T>(a: T, b: T) -> Two<T> { Two { a, b } }
        fn last<T: Copy>(a: T, b: T) -> T { let both = pair(a, b); let r = &both; r.b }
        trait Step { fn step(self, x: u32) -> u32; }
        impl Step for usize { fn step(self, x: u32) -> u32 { x.wrapping_add(1u32) } }
        impl Step for u64 { fn step(self, x: u32) -> u32 { x.wrapping_add(2u32) } }
        fn via<T: Step>(by: T, x: u32) -> u32 { by.step(x) }
        static LAST: u32 = 30u32;
        fn wide(x: u128) -> u128 { x / 3u128 }
        fn again(stop: bool) -> u32 { if stop { 0u32 } else { main() } }
        fn main() -> u32 {
            let x = via(0usize, via(0u64, last(1u32, LAST)));
            x.wrapping_add(again(wide(9u128) == 3u128)).wrapping_add(256u32)
        }"#;
    for (source, code, signal) in [
        (table, Some(33), None),
        ("fn main() {}", Some(0), None),
        (
            "use std::perm::Abort; fn main() needs(Abort) { abort!(); }",
            None,
            Some(6),
        ),
        (
            "fn deep(n: u32) -> u32 { deep(n.wrapping_add(1u32)).wrapping_add(n) }
             fn main() -> u32 { deep(0u32) }",
            None,
            Some(11),
        ),
    ] {
        w.write("src/main.prvb", source);
        let _ = fs::remove_dir_all(w.0.join("target/dev"));
        let mut said = vec![];
        for flags in [&["--jit"][..], &["--jit", "--no-cache"], &[], &["--aot"]] {
            let out = w.run(&[&["run"][..], flags].concat());
            let log = text(&out);
            assert_eq!(out.status.code(), code, "{flags:?} {log}");
            assert_eq!(out.status.signal(), signal, "{flags:?} {log}");
            let aot = flags == ["--aot"];
            assert_eq!(log.contains(" in memory "), !aot, "{log}");
            assert_eq!(w.0.join("target/dev").exists(), aot);
            let (_, rest) = log.split_once("Built ").unwrap();
            said.push(rest.split_once('\n').unwrap().1.to_owned());
        }
        assert!(said.iter().all(|s| *s == said[3]), "{said:?}");
    }
}

/// What C prints is written when the program ends, wherever it runs.
#[cfg(jit)]
#[test]
fn a_program_in_memory_calls_the_c_library() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"suite\"\n");
    let program = |change: &str| {
        w.write(
            "src/main.prvb",
            format!(
                r#"import c "ctype.h" {{ trusted "C standard" fn {change}(c: i32) -> i32; }}
                import c "stdio.h" {{ trusted "C standard" fn putchar(c: i32) -> i32; }}
                #[derive(Copy)] struct Pair {{ left: f32, right: f64 }}
                fn bits(p: &Pair) -> bool {{
                    p.left.to_bits() == 0x7fc12345u32
                        && p.right.to_bits() == 0x7ff8_0000_0000_0042u64
                }}
                fn pair(left: f32) -> Pair {{
                    Pair {{ left, right: f64::from_bits(0x7ff8_0000_0000_0042) }}
                }}
                fn main() -> u32 {{
                    let _h = putchar({change}(104i32));
                    let pair = pair(f32::from_bits(0x7fc12345));
                    if bits(&pair) {{ 42u32 }} else {{ 1u32 }}
                }}"#
            ),
        );
    };
    let run = |flag: &str, printed: &str| {
        let out = w.run(&["run", flag]);
        assert_eq!(out.status.code(), Some(42), "{}", text(&out));
        assert_eq!(String::from_utf8_lossy(&out.stdout), printed);
        assert_eq!(text(&out).contains(" in memory "), flag == "--jit");
    };
    program("toupper");
    run("--jit", "H");
    run("--aot", "H");
    program("tolower");
    run("--jit", "h");
}

#[cfg(jit)]
#[test]
fn chapter13_jitter_preserves_integer_widths_across_calls_and_data() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"suite\"\n");
    w.write(
        "src/lib.prvb",
        r#"
        static LIMIT: u64 = 18446744073709551615u64;
        fn below(x: i8, y: i8) -> bool { x < y }
        fn wide(x: u64) -> bool { x == LIMIT && (x & 255u64) == 255u64 }
        fn signed(x: i128) -> bool {
            x / 3i128 == -6148914691236517206i128 && x % 3i128 == -1i128
        }
        fn unsigned(x: u128) -> bool {
            x / 3u128 == 6148914691236517206u128 && x % 3u128 == 1u128
        }
        fn half(x: u32) -> u32 { x / 2u32 }
        fn rem(x: u32) -> u32 { x % 2u32 }
        fn shift(x: u32) -> u32 { x >> 1u32 }
        fn flag(x: u8) -> bool {
            let (n, overflow) = x.overflowing_add(1u8);
            overflow && n == 0u8
        }
        fn hidden() -> bool { 2u16 < 3u16 }
        #[test] fn probe() -> Result<(), u32> {
            if below(-1i8, 0i8) && wide(18446744073709551615u64) && hidden()
                && signed(-18446744073709551619i128) && unsigned(18446744073709551619u128)
                && half(85u32) == shift(85u32) && rem(85u32) == 1u32 && flag(255u8) {
                Err(half(85u32))
            } else { Err(11u32) }
        }"#,
    );
    let run = |flags: &[&str]| {
        let out = w
            .command(
                &[
                    &["test"][..],
                    flags,
                    &["--release", "--cache", "--timings", "--json"],
                ]
                .concat(),
            )
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "{}", text(&out));
        assert!(
            String::from_utf8_lossy(&out.stdout).contains("\"code\":42"),
            "{}",
            text(&out)
        );
        assert!(!text(&out).contains("jitter-fallback"), "{}", text(&out));
        out
    };
    let cold = run(&["--jit"]);
    let (hits, total) = reuse_counts(&cold, "jitter-object");
    assert_eq!(hits, 0);
    assert!(total >= 4);
    assert_reuse(&run(&["--jit"]), "jitter-object", total, 0);
    run(&[]);
}

/// An array or a slice whose elements are their own models.
#[test]
fn slices_of_bools_are_lent_and_read() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"bool_elements\"\n");
    w.write(
        "src/main.prvb",
        include_str!("../../elab/tests/bool-elements.prvb"),
    );
    for backend in backends() {
        for profile in ["dev", "release"] {
            let out = w.run(&["run", "--backend", backend, "--profile", profile]);
            assert_eq!(
                out.status.code(),
                Some(42),
                "{backend} {profile}: {}",
                text(&out)
            );
        }
    }
}

#[cfg(jit)]
#[test]
fn chapter13_jitter_packs_array_literals_repetition_and_borrowed_elements() {
    check_jitter_leaf_edit(1, |value| {
        format!(
            "fn end(xs: &[u32; 8]) -> u32 {{ xs[7] }}
             fn repeat(x: u32) -> [u32; 8] {{ [x; 8] }}
             fn literal() -> u32 {{ let x = [12u32, {value}u32]; x[1] }}
             #[test] fn probe() -> Result<(),u32> {{ let a = repeat(literal()); Err(end(&a)) }}"
        )
    });
}

#[cfg(jit)]
#[test]
fn chapter13_jitter_preserves_slice_bounds_and_reuses_the_reader() {
    check_jitter_leaf_edit(1, |value| {
        format!(
            "fn read(xs: &[u32]) -> u32 {{
                if xs.len() == 2usize {{ xs[1usize] }} else {{ 0u32 }}
            }}
            fn value() -> u32 {{
                let a = [3u32, 7u32, {value}u32, 9u32];
                if read(&a[..]) == 0u32 {{ read(&a[1usize..3usize]) }} else {{ 1u32 }}
            }}
            #[test] fn probe() -> Result<(),u32> {{ Err(value()) }}"
        )
    });
}

#[cfg(jit)]
#[test]
fn chapter13_jitter_demands_only_the_linked_readers_data() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"suite\"\n");
    w.write(
        "src/lib.prvb",
        "static USED: u32 = 42u32;
         static OTHER: u32 = 7u32;
         fn left() -> u32 { USED }
         fn right() -> u32 { OTHER }
         fn read(take: bool) -> u32 { if take { left() } else { right() } }
         #[test] fn probe() -> Result<(),u32> { Err(read(true)) }",
    );
    for _ in 0..2 {
        let (out, rows) = failing_reports(&w, &["--jit"]);
        assert!(rows.iter().any(|r| r["code"] == 42), "{rows:?}");
        let log = text(&out);
        // `USED`, and the layout of an enum that shared code is told of, but
        // not `OTHER`
        assert!(log.contains("2 of 3 plain initializers ready"), "{log}");
    }
}

#[cfg(jit)]
#[test]
fn chapter13_jitter_reuses_the_reader_of_changed_immutable_data() {
    check_jitter_leaf_edit(0, |value| {
        format!(
            "const VALUE: u32 = {value}u32;
         static ANSWER: u32 = VALUE;
         fn read() -> u32 {{ ANSWER }}
         fn caller() -> u32 {{ read() }}
         #[test] fn probe() -> Result<(),u32> {{ Err(caller()) }}"
        )
    });
}

#[cfg(jit)]
#[test]
fn chapter13_jitter_reuses_the_borrower_of_changed_immutable_data() {
    check_jitter_leaf_edit(0, |value| {
        format!(
            "static ANSWER: u32 = {value}u32;
             fn consume(x: &u32) -> u32 {{ x }}
             fn caller() -> u32 {{ consume(&ANSWER) }}
             #[test] fn probe() -> Result<(),u32> {{ Err(caller()) }}"
        )
    });
}

#[cfg(jit)]
#[test]
fn chapter13_jitter_reuses_the_caller_and_dispatcher_of_an_edited_callback() {
    check_jitter_leaf_edit(1, |value| {
        format!(
            "fn answer(x: u32) -> u32 {{ x | {value}u32 }}
         fn apply(f: fn(u32) -> u32, x: u32) -> u32 {{ f(x) }}
         #[test] fn probe() -> Result<(),u32> {{ Err(apply(answer, 0u32)) }}"
        )
    });
}

#[cfg(jit)]
fn check_jitter_leaf_edit(rebuilt: usize, source: impl Fn(u32) -> String) {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"suite\"\n");
    let edit = |value, extra: &str| {
        w.write("src/lib.prvb", format!("{extra}\n{}", source(value)));
    };
    let run = |flags: &[&str], code| {
        let out = w
            .command(
                &[
                    &["test"][..],
                    flags,
                    &[
                        "--release",
                        "--cache",
                        "--timings",
                        "--",
                        "--format",
                        "json",
                    ],
                ]
                .concat(),
            )
            .output()
            .unwrap();
        assert!(!out.status.success());
        assert!(
            String::from_utf8_lossy(&out.stdout).contains(&format!("\"code\":{code}")),
            "{}",
            text(&out)
        );
        assert!(!text(&out).contains("jitter-fallback"));
        out
    };
    edit(37, "");
    let cold = run(&["--jit"], 37);
    let (hits, count) = reuse_counts(&cold, "jitter-object");
    assert_eq!(hits, 0);
    assert!(count >= 3);
    let extra = "static UNRELATED: u32 = 9u32;";
    edit(37, extra);
    assert_reuse(&run(&["--jit"], 37), "jitter-object", count, 0);
    edit(42, extra);
    assert_reuse(
        &run(&["--jit"], 42),
        "jitter-object",
        count - rebuilt,
        rebuilt,
    );
    run(&[], 42);
    edit(37, "");
    assert_reuse(&run(&["--jit"], 37), "jitter-object", count, 0);
}

#[cfg(jit)]
fn failing_reports(w: &Workspace, opts: &[&str]) -> (Output, Vec<Value>) {
    failing_reports_with(w, opts, &["--test-threads", "2"])
}

#[cfg(jit)]
fn failing_reports_with(w: &Workspace, opts: &[&str], harness: &[&str]) -> (Output, Vec<Value>) {
    let mut args = vec!["test", "--timings"];
    args.extend_from_slice(opts);
    args.extend(["--", "--format", "json"]);
    args.extend_from_slice(harness);
    let out = w.command(&args).output().unwrap();
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    let rows: Vec<Value> = String::from_utf8(out.stdout.clone())
        .unwrap()
        .lines()
        .map(|line| {
            let mut event: Value = serde_json::from_str(line).unwrap();
            event.as_object_mut().unwrap().remove("duration_seconds");
            event
        })
        .collect();
    (out, rows)
}

#[cfg(jit)]
#[test]
fn chapter13_jitter_erases_nested_shared_loans_like_aot() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"suite\"\n");
    let src =
        include_str!("../../../../litmus/perm-record/shared-permission-tuples-erase.accept.prvb");
    w.write(
        "src/lib.prvb",
        format!("{src}\n#[test] fn probe() -> Result<(), u32> {{ Err(main()) }}"),
    );
    let (cold, lazy) = failing_reports(&w, &["--jit", "--verify-incremental"]);
    assert!(lazy.iter().any(|row| row["code"] == 42), "{lazy:?}");
    let (hits, emitted) = reuse_counts(&cold, "jitter-object");
    assert_eq!(hits, 0);
    assert!(emitted > 0);
    let (warm, cached) = failing_reports(&w, &["--jit", "--verify-incremental"]);
    assert_reuse(&warm, "jitter-object", emitted, 0);
    assert_eq!(cached, lazy);
    let (_, eager) = failing_reports(&w, &["--aot"]);
    assert_eq!(eager, lazy);
}

#[cfg(jit)]
#[test]
fn chapter13_jitter_shares_generic_tables_across_native_readers() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"suite\"\n");
    let src = r#"
        trait Tag { fn tag(self) -> u32; }
        impl Tag for usize { fn tag(self) -> u32 { 10u32 } }
        impl Tag for u64 { fn tag(self) -> u32 { 42u32 } }
        fn via<T: Tag>(x: T) -> u32 { x.tag() }
        fn first() -> u32 { via(0usize) }
        fn second() -> u32 { via(1usize) }
        fn third() -> u32 { via(0u64) }
        #[test] fn probe() -> Result<(), u32> {
            if first() == 10u32 && second() == 10u32 { Err(third()) } else { Err(1u32) }
        }
    "#;
    w.write("src/lib.prvb", src);
    let (cold, lazy) = failing_reports(&w, &["--jit"]);
    assert!(lazy.iter().any(|row| row["code"] == 42), "{lazy:?}");
    let log = text(&cold);
    let relocations = log
        .lines()
        .find_map(|line| {
            line.strip_suffix(" function relocations")?
                .split_whitespace()
                .last()?
                .parse::<usize>()
                .ok()
        })
        .unwrap_or_default();
    assert!(relocations >= 2, "{log}");
    // Other selected tables (for instance from std) need not be imported.
    let tables = |log: &str| -> (usize, usize) {
        let (prefix, _) = log
            .split_once(" tables ready")
            .unwrap_or_else(|| panic!("{log}"));
        let (_, counts) = prefix.rsplit_once(", ").unwrap();
        let (ready, selected) = counts.split_once(" of ").unwrap();
        (ready.parse().unwrap(), selected.parse().unwrap())
    };
    let (ready, selected) = tables(&log);
    assert!(ready >= 2 && ready <= selected, "{log}");
    let (warm, cached) = failing_reports(&w, &["--jit"]);
    assert_eq!(tables(&text(&warm)), (ready, selected));
    assert_eq!(cached, lazy);
    let (hits, emitted) = reuse_counts(&cold, "jitter-object");
    assert_eq!(hits, 0);
    assert!(emitted > 0);
    assert_reuse(&warm, "jitter-object", emitted, 0);
    let (_, eager) = failing_reports(&w, &["--aot"]);
    assert_eq!(lazy, eager);

    // The unentered reader remains eligible. Its private tables must not
    // cross the wire. The sharing policy determines how many it needs.
    w.write(
        "src/lib.prvb",
        src.replace("second() == 10u32", "second() == 11u32"),
    );
    let (out, skipped) = failing_reports(&w, &["--jit"]);
    let (loaded, eligible) = tables(&text(&out));
    assert_eq!(eligible, selected, "{}", text(&out));
    assert!(loaded > 0 && loaded < ready, "{}", text(&out));
    assert!(skipped.iter().any(|row| row["code"] == 1), "{skipped:?}");
    assert_eq!(skipped, failing_reports(&w, &["--aot"]).1);
}

#[cfg(jit)]
#[test]
fn chapter13_jitter_reports_child_aborts_and_continues_without_fallback() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"suite\"\n");
    w.write(
        "src/lib.prvb",
        r#"
        use std::perm::Abort;
        fn stop() needs(&Abort) { abort!(); }
        #[test] fn a_nested() needs(Abort) { stop(); }
        #[test] fn b_assert() needs(Abort) { assert(false); }
        #[test] fn c_passes() {}
        #[test] fn d_reports() -> Result<(),u32> { Err(37u32) }
    "#,
    );
    let run = |flags: &[&str], jobs: &str| {
        let (out, mut rows) = failing_reports_with(
            &w,
            &[flags, &["--release", "--cache", "-j", jobs]].concat(),
            &["--test-threads", jobs],
        );
        // The host may collect a core for either child, even under
        // ulimit -c 0. Compare the signal and all guest output exactly.
        for row in &mut rows {
            if row["diagnostic"] == "signal: 6 (SIGABRT) (core dumped)" {
                row["diagnostic"] = "signal: 6 (SIGABRT)".into();
            }
        }
        (out, rows)
    };
    let (_, eager) = run(&[], "1");
    let aborts = eager
        .iter()
        .filter(|r| {
            r["event"] == "finished"
                && r["diagnostic"]
                    .as_str()
                    .is_some_and(|d| d.contains("SIGABRT"))
                && r["stderr"]["text"] == "proverb: explicit abort\n"
        })
        .count();
    assert_eq!(aborts, 2, "{eager:?}");
    assert!(
        eager
            .iter()
            .any(|r| r["name"] == "c_passes" && r["status"] == "ok")
    );
    assert!(eager.iter().any(|r| r["code"] == 37));
    for jobs in ["1", "2"] {
        let (out, lazy) = run(&["--jit"], jobs);
        let log = text(&out);
        assert!(
            log.contains("jitter-object") && !log.contains("jitter-fallback"),
            "{log}"
        );
        assert_eq!(lazy, eager, "{log}");
    }
}

#[cfg(jit)]
#[test]
fn chapter13_jitter_and_aot_report_timeout_and_run_the_next_test() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"suite\"\n");
    w.write(
        "src/lib.prvb",
        "#[test] fn hangs() { while true {} }\n#[test] fn later() {}",
    );
    let run = |flags: &[&str]| {
        failing_reports_with(
            &w,
            &[flags, &["--release", "--cache", "-j", "2"]].concat(),
            &["--timeout", "1s", "--test-threads", "1"],
        )
    };
    let (out, lazy) = run(&["--jit"]);
    assert!(text(&out).contains("jitter-object"), "{}", text(&out));
    assert_eq!(lazy[0]["name"], "hangs");
    assert_eq!(lazy[0]["status"], "failed");
    assert_eq!(lazy[0]["diagnostic"], "timeout");
    assert_eq!(lazy[1]["name"], "later");
    assert_eq!(lazy[1]["status"], "ok");
    assert_eq!(lazy, run(&[]).1);
}

#[cfg(jit)]
#[test]
fn chapter13_jitter_qualifies_only_the_selected_callback_signatures() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"suite\"\n");
    w.write(
        "src/lib.prvb",
        r#"
        fn one(x: i16) -> i16 { x | 2i16 }
        fn two(x: i16) -> i16 { x | 1i16 }
        fn pick(b: bool) -> fn(i16) -> i16 { if b { one } else { two } }
        fn apply(f: fn(i16) -> i16) -> i16 { f(40i16) }
        #[test] fn callback_true() -> Result<(), u32> {
            if apply(pick(true)) == 42i16 { Err(42u32) } else { Err(99u32) }
        }
        #[test] fn callback_false() -> Result<(), u32> {
            if apply(pick(false)) == 41i16 { Err(41u32) } else { Err(99u32) }
        }
        fn change(x: &mut u32) { x = 42u32; }
        fn read(x: &u32) -> u32 { x }
        fn borrow(f: fn(&mut u32), g: fn(&u32) -> u32) -> u32 {
            let mut v = 37u32;
            f(&mut v);
            g(&v)
        }
        #[test] fn callback_borrows() -> Result<(), u32> { Err(borrow(change, read)) }

        struct X { n: u32 }
        fn n(x: X) -> u32 { x.n }
        fn dispatch(f: fn(X) -> u32) -> u32 { f(X { n: 42u32 }) }
        #[test] fn aggregate() -> Result<(), u32> { Err(dispatch(n)) }
        fn create(x: u32) -> X { X { n: x } }
        fn invoke(f: fn(u32) -> X) -> X { f(43u32) }
        #[test] fn aggregate_return() -> Result<(), u32> { Err(n(invoke(create))) }

        struct Odd { a: u8, b: u8, c: u8, d: u8, e: u8 }
        fn get(o: Odd) -> u32 {
            if o.a == 31u8 && o.e == 35u8 { 45u32 } else { 99u32 }
        }
        fn odd(f: fn(Odd) -> u32) -> u32 {
            f(Odd { a: 31u8, b: 32u8, c: 33u8, d: 34u8, e: 35u8 })
        }
        #[test] fn aggregate_odd() -> Result<(), u32> { Err(odd(get)) }

        struct Pair { x: u64, y: u64 }
        fn pair(x: u64) -> Pair { Pair { x: x, y: 8u64 } }
        fn read_pair(f: fn(u64) -> Pair) -> u32 {
            let p = f(7u64);
            if p.x == 7u64 && p.y == 8u64 { 46u32 } else { 99u32 }
        }
        #[test] fn aggregate_pair() -> Result<(), u32> { Err(read_pair(pair)) }

        struct Large { x: u64, y: u64, z: u64 }
        fn read_large(x: Large) -> u32 {
            if x.x == x.y { 44u32 } else { 99u32 }
        }
        fn make_large(x: u64) -> Large { Large { x: x, y: 2u64, z: 0u64 } }
        fn wide(g: fn(u64) -> Large, f: fn(Large) -> u32) -> u32 { f(g(2u64)) }
        #[test] fn oversize() -> Result<(), u32> { Err(wide(make_large, read_large)) }
        "#,
    );
    for (filter, expected) in [
        ("callback_", &[42, 41, 42][..]),
        ("aggregate", &[42, 45, 46, 43][..]),
        ("oversize", &[44][..]),
    ] {
        let run = |flags: &[&str]| {
            failing_reports(
                &w,
                &[flags, &["--release", "--cache", "-j", "2", filter]].concat(),
            )
        };
        let (cold, reports) = run(&["--jit"]);
        let log = text(&cold);
        let codes: Vec<_> = reports
            .iter()
            .filter_map(|event| event["code"].as_u64())
            .collect();
        assert_eq!(codes, expected, "{reports:?}");
        assert!(log.contains("jitter-object"), "{log}");
        assert!(!log.contains("jitter-fallback"), "{log}");
        if filter == "oversize" {
            let (warm, cached) = run(&["--jit"]);
            assert_eq!(cached, reports);
            // Earlier filters can already have populated common helpers.
            assert!(reuse_counts(&cold, "jitter-object").1 > 0);
            let (hits, compiled) = reuse_counts(&warm, "jitter-object");
            assert!(hits > 0);
            assert_eq!(compiled, 0);
        }
        assert_eq!(reports, run(&[]).1);
    }
}

#[cfg(jit)]
#[test]
fn chapter13_jitter_and_aot_agree_on_selected_reports_and_fallback() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"suite\"\n");
    w.write(
        "src/lib.prvb",
        r#"
        #[test] fn passes() {}
        #[test] fn reports() -> Result<(),u32> { Err(37u32) }
    "#,
    );
    let run = |opts: &[&str]| {
        let (out, rows) = failing_reports(&w, opts);
        let log = text(&out);
        assert!(rows.iter().any(|r| r["code"] == 37), "{log}");
        let counts: Vec<_> = stage_counts(&log, "erased-instance").collect();
        // A comparison goes over the library without its tests too.
        let targets = 1 + usize::from(opts.contains(&"--verify-incremental"));
        assert_eq!(counts.len(), targets, "{log}");
        assert!(counts[0].1 > 0, "{counts:?}");
        (log, rows)
    };
    let (log, lazy) = run(&["--jit", "--release", "--cache", "-j", "2"]);
    assert!(log.contains("jitter-object"), "{log}");
    let (shared_log, shared) = run(&["--jit", "-j", "1"]);
    assert!(
        shared_log.contains("jitter-object") && !shared_log.contains("jitter-fallback"),
        "{shared_log}"
    );
    let (verified, eager) = run(&["--aot", "-j", "1", "--verify-incremental"]);
    assert!(verified.contains("verify-erasure"), "{verified}");
    assert_eq!(lazy, eager);
    assert_eq!(shared, eager);

    // What C can call is no unit. A cold selection must fall back before
    // starting any guest.
    w.write(
        "src/lib.prvb",
        r#"
        pub extern fn called(x: u32) -> u32 { x }
        #[test] fn passes() { let _x = called(1u32); }
        #[test] fn reports() -> Result<(),u32> { Err(37u32) }
    "#,
    );
    let (fallback, rows) = run(&["--jit", "--release", "--cache", "-j", "1"]);
    assert!(
        fallback.contains("jitter-fallback") && !fallback.contains("jitter-object"),
        "{fallback}"
    );
    assert_eq!(rows, eager);
}

#[cfg(jit)]
#[test]
fn chapter13_nested_shared_calls_use_one_slot_stack_per_test() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"suite\"\n");
    w.write(
        "src/lib.prvb",
        r#"
        struct Two<T> { a: T, b: T }
        fn pair<T>(a: T, b: T) -> Two<T> { Two { a, b } }
        fn id<T>(x: T) -> T { x }
        fn pick<T: Copy>(x: &Two<T>) -> T { x.b }
        fn last<T: Copy>(a: T, b: T) -> T {
            let both = pair(a, id(b));
            id(pick(&both))
        }
        #[test] fn left() -> Result<(),u32> { Err(last(17u32, 73u32)) }
        #[test] fn right() -> Result<(),u32> { Err(last(19u32, 42u32)) }
    "#,
    );
    // Run the lazy path before allowing eager executable reuse.
    let (cold, a) = failing_reports(&w, &["--jit"]);
    let (warm, b) = failing_reports(&w, &["--jit"]);
    let (_, eager) = failing_reports(&w, &["--aot"]);
    for out in [&cold, &warm] {
        let log = text(out);
        assert!(
            log.contains("jitter-object") && !log.contains("jitter-fallback"),
            "{log}"
        );
    }
    assert!(reuse_counts(&cold, "jitter-object").1 > 0);
    assert_eq!(reuse_counts(&warm, "jitter-object").1, 0);
    assert_eq!(a, eager);
    assert_eq!(b, eager);
    for (name, code) in [("left", 73), ("right", 42)] {
        assert!(
            a.iter()
                .any(|row| row["name"] == name && row["code"] == code)
        );
    }
}

#[cfg(jit)]
#[test]
fn chapter13_jitter_keeps_the_objects_of_each_codegen_profile() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"suite\"\n");
    w.write("src/lib.prvb", "fn leaf() {} #[test] fn probe() {leaf()}");
    let run = |profile: &str| {
        let out = w
            .command(&[
                "test",
                "--jit",
                "--cache",
                "--timings",
                "--profile",
                profile,
            ])
            .output()
            .unwrap();
        assert!(out.status.success(), "{}", text(&out));
        out
    };
    let (_, compiled) = reuse_counts(&run("dev"), "jitter-object");
    assert!(compiled > 0);
    assert_reuse(&run("release"), "jitter-object", 0, compiled);
    for profile in ["dev", "release"] {
        assert_reuse(&run(profile), "jitter-object", compiled, 0);
    }
}

#[test]
fn chapter13_test_entries_only_grant_explicit_roots() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname=\"suite\"\n");
    let edit = |need: &str, extra: &str| {
        w.write("src/lib.prvb",format!("use std::perm::Abort; #[test] fn check() needs({need}) {{ assert(true); }} #[test] fn ok() {{}} {extra}"));
    };
    edit("Abort", "");
    success(w.run(&["test", "check"]));
    edit("&Abort", "");
    let invalid = w.run(&["test", "ok", "--", "--list"]);
    assert!(!invalid.status.success());
    assert!(
        text(&invalid).contains("P0904")
            && text(&invalid).contains("test `check` takes its roots by value"),
        "{}",
        text(&invalid)
    );
    assert!(invalid.stdout.is_empty());
    edit("Abort, Abort", "");
    let duplicate = w.run(&["test", "ok"]);
    assert!(!duplicate.status.success());
    assert!(
        text(&duplicate).contains("P0904")
            && text(&duplicate).contains("test `check` may list each root once"),
        "{}",
        text(&duplicate)
    );
    edit("Abort", "#[cfg(test)] fn caller() { check(); }");
    let caller = w.run(&["test", "ok"]);
    assert!(!caller.status.success());
    assert!(
        text(&caller).contains("error[P0224]: no local of type `Abort` is in scope for this call")
            && text(&caller).contains("add it to this function's `needs`")
            && caller.stdout.is_empty(),
        "{}",
        text(&caller)
    );
}

#[test]
fn an_entry_asks_only_for_the_thread_it_runs_on() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname=\"suite\"\n");
    let edit = |signature: &str| {
        w.write(
            "src/lib.prvb",
            format!(
                "use std::perm::{{Abort, Heap}}; use std::thread::{{Current, ThreadId}}; \
             fn on<t: ThreadId>() needs(&Current<t>) {{}} #[test] fn check{signature} {{}}"
            ),
        );
    };
    for signature in [
        "<t: ThreadId>() needs(&Current<t>)",
        "<t: ThreadId>() needs(Heap, &Current<t>, Abort)",
        "() needs(&mut Suspend, Spawn)",
        "<t: ThreadId>() needs(&mut Suspend, Heap, &Current<t>)",
        "() needs(Deadlock, &mut Suspend)",
    ] {
        edit(signature);
        success(w.run(&["test"]));
        w.write("main.prvb", format!(
            "use std::perm::{{Abort, Heap}}; use std::thread::{{Current, ThreadId}}; fn main{signature} {{}}"
        ));
        success(w.run(&["check", "--executable", "main.prvb"]));
    }
    for (signature, test, main) in [
        (
            "<t: ThreadId>()",
            "without arguments",
            "but the thread it runs on",
        ),
        ("<T>()", "without arguments", "but the thread it runs on"),
        (
            "<t: ThreadId, u: ThreadId>() needs(&Current<t>, &Current<u>)",
            "without arguments",
            "but the thread it runs on",
        ),
        (
            "<t: ThreadId>() needs(&Current<t>, &Heap)",
            "takes its roots by value",
            "takes its roots by value",
        ),
        (
            "() needs(&Deadlock)",
            "takes its roots by value",
            "takes its roots by value",
        ),
        (
            "() needs(&Suspend)",
            "takes `Suspend` with `&mut`",
            "takes `Suspend` with `&mut`",
        ),
        (
            "<t: ThreadId>() needs(Current<t>)",
            "only lends its `Current`",
            "only lends its `Current`",
        ),
    ] {
        edit(signature);
        let out = w.run(&["test"]);
        assert!(!out.status.success());
        assert!(text(&out).contains(test), "{signature}: {}", text(&out));
        w.write("main.prvb", format!(
            "use std::perm::{{Abort, Heap}}; use std::thread::{{Current, ThreadId}}; fn main{signature} {{}}"
        ));
        let out = w.run(&["check", "--executable", "main.prvb"]);
        assert!(!out.status.success());
        assert!(text(&out).contains(main), "{signature}: {}", text(&out));
    }
}

// The waits reach the system's own sleep, also from code compiled in memory.
#[test]
fn a_test_may_wait_for_a_thread_that_it_started() {
    let program = include_str!("../../testkit/tests/source-runs/thread-turns.prvb");
    let main = "fn main() -> u32 needs(Abort, ";
    assert!(program.contains(main));
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname=\"suite\"\n");
    w.write(
        "src/lib.prvb",
        format!(
            "{}\n#[test]\nfn turns() needs(Abort, Heap, Spawn, Deadlock, &mut Suspend) \
             {{ if go() != 42 {{ std::ops::abort() }} }}\n",
            program.replace(main, "fn go() -> u32 needs(&Abort, ")
        ),
    );
    success(w.run(&["test"]));
}

/// A thread that waits sleeps until it is woken. A wait may also return at
/// once, so with a wrong system call programs still end well, but each waiting
/// thread keeps a core busy.
#[test]
fn a_waiting_thread_uses_no_core() {
    let w = Workspace::new();
    w.write(
        "c.h",
        "#include <stdint.h>\nint32_t usleep(uint32_t microseconds);\nuint64_t clock(void);\n",
    );
    w.write(
        "main.prvb",
        r#"
use std::alloc::Malloc;
use std::sync::{Acquire, Arc, Atomic, Release};
use std::task::{wait_until_woken, wake_all, wake_one};
use std::thread::{Current, Job, ThreadId, spawn};

import c "c.h" {
    trusted "lets this thread sleep" fn usleep(microseconds: u32) -> i32;
    trusted "the microseconds that this process has run on any core" fn clock() -> u64;
}

#[derive(!Discard)]
struct Sleeper { gate: Arc<Atomic<u32>>, deadlock: Deadlock }

impl Job for Sleeper {
    type Output = Arc<Atomic<u32>>;
    fn run<t: ThreadId>(self) -> Arc<Atomic<u32>> needs(&Current<t>, &mut Suspend) {
        let Sleeper { gate, deadlock } = self;
        let _right = &deadlock;
        while gate.get().load(Acquire {}) == 0 { wait_until_woken(&gate.get(), 0); }
        gate
    }
}

fn end(gate: Arc<Atomic<u32>>) needs(&Heap, m: &mut Malloc) {
    match gate.into_inner() {
        Some(n) => { let _ = n.into_inner(); }
        None => {}
    }
}

// The time that the process ran while a thread waited for half a second.
fn waited(all: bool, deadlock: Deadlock) -> u64 needs(&Abort, &Heap, &Spawn, m: &mut Malloc, &mut Suspend) {
    match Arc::new(Atomic::new(0u32)) {
        Err(_n) => std::ops::abort(),
        Ok(gate) => match spawn(Sleeper { gate: gate.clone(), deadlock }) {
            Err(_job) => std::ops::abort(),
            Ok(thread) => {
                let before = clock();
                let _ = usleep(500000);
                let ran = clock().wrapping_sub(before);
                gate.get().store(1, Release {});
                if all { wake_all(&gate.get()); } else { wake_one(&gate.get()); }
                end(thread.join());
                end(gate);
                ran
            }
        }
    }
}
fn main() -> u32 needs(Abort, Heap, Spawn, mut deadlock: Deadlock, &mut Suspend) {
    let mut _m = Malloc {};
    if waited(true, deadlock.duplicate()) > 20000 { return 1; }
    if waited(false, deadlock) > 20000 { return 2; }
    42
}
"#,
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
            assert_eq!(
                run.status.code(),
                Some(42),
                "{backend} {profile}: {}",
                text(&run)
            );
        }
    }
}

#[test]
fn chapter13_live_eager_requests_check_edits_and_recover() {
    exercise_live_requests(false, true);
}

#[cfg(jit)]
#[test]
fn chapter13_live_jitter_requests_check_edits_and_recover() {
    exercise_live_requests(true, true);
}

#[cfg(jit)]
#[test]
fn chapter13_live_jitter_keeps_memory_artifacts_across_images() {
    exercise_live_requests(true, false);
}

#[test]
fn chapter13_live_signature_adds_a_type_without_relocating_an_unchanged_body() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"shifted\"\n");
    let (mut child, mut request) = live_session(
        w.command(&[
            "test",
            "--session",
            "--timings",
            "--verify-incremental",
            "report",
        ]),
        w.0.join("stderr"),
    );
    let types = [
        ("u32", "0u32"),
        ("[u32; 773]", "[0u32; 773]"),
        ("u32", "0u32"),
    ];
    for (i, (ty, value)) in types.into_iter().enumerate() {
        w.write(
            "src/lib.prvb",
            format!(
                "fn first(_a:&{ty}) -> u32 {{ 1u32 }}
             fn later(_a:&[u32; 792]) -> u32 {{ 2u32 }}
             fn lent() -> u32 {{ let x: {ty} = {value}; first(&x) }}
             fn both() -> u32 {{ let x = [0u32; 792]; lent().wrapping_add(later(&x)) }}
             #[test] fn report() -> Result<(),u32> {{ Err(both().wrapping_add(39u32)) }}"
            ),
        );
        let (events, done) = request();
        let report = events.iter().find(|e| e["event"] == "finished").unwrap();
        assert_eq!(report["code"], 42);
        if i > 0 {
            let stages = done["stages"].as_array().unwrap();
            assert_eq!(
                revision_counts(stages, "verified-type-table"),
                [(1, 0), (1, 0)]
            );
            // Only `first` and its caller change. The new type comes before
            // the one that `later` uses in a clean build, but it does not
            // move that one.
            for kind in ["erased-instance", "linked-instance"] {
                let counts = revision_counts(stages, kind)[0];
                assert!(counts.0 > 0 && counts.1 == 2, "{kind}: {counts:?}");
            }
        }
    }
    drop(request);
    assert_eq!(child.wait().unwrap().code(), Some(1));
}

/// A number in `needs` is part of the runtime code, although the fact itself is
/// erased. `--verify-incremental` compares each revision with a clean build.
#[test]
fn chapter13_live_needs_edit_updates_the_limits_of_a_parameter() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"limits\"\n");
    let (mut child, mut request) = live_session(
        w.command(&[
            "test",
            "--session",
            "--timings",
            "--verify-incremental",
            "report",
        ]),
        w.0.join("stderr"),
    );
    for (needs, erased) in [
        ("n <= 100", None),
        ("n <= 200", Some(2)),
        // Only the proof in the caller changes.
        ("n <= 200 && n != 150", Some(1)),
        ("n <= 100", Some(2)),
    ] {
        w.write(
            "src/lib.prvb",
            format!(
                "fn unrelated() -> u32 {{ 7u32 }}
             fn limited(n: u32) -> u32 needs(@({needs})) {{ n }}
             #[test] fn report() -> Result<(),u32> {{ Err(limited(42u32)) }}"
            ),
        );
        let (events, done) = request();
        let report = events.iter().find(|e| e["event"] == "finished").unwrap();
        assert_eq!(report["code"], 42);
        if let Some(erased) = erased {
            let stages = done["stages"].as_array().unwrap();
            // the function and its caller
            assert_eq!(revision_counts(stages, "erased-instance")[0].1, erased);
        }
    }
    drop(request);
    assert_eq!(child.wait().unwrap().code(), Some(1));
}

#[test]
fn chapter13_live_signature_patch_keeps_unrelated_runtime_checks() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"signatures\"\n");
    let (mut child, mut request) = live_session(
        w.command(&[
            "test",
            "--session",
            "--timings",
            "--verify-incremental",
            "report",
        ]),
        w.0.join("stderr"),
    );
    for (ty, arg, code) in [
        ("u32", "42u32", 10),
        ("bool", "true", 11),
        ("u32", "42u32", 12),
    ] {
        w.write(
            "src/lib.prvb",
            format!(
                "fn unrelated() -> u32 {{ 7u32 }}
             fn leaf(_x:{ty}) -> u32 {{ {code}u32 }}
             #[test] fn report() -> Result<(),u32> {{ let _ = unrelated(); Err(leaf({arg})) }}"
            ),
        );
        let (events, done) = request();
        let report = events.iter().find(|e| e["event"] == "finished").unwrap();
        assert_eq!(report["code"], code);
        let stages = done["stages"].as_array().unwrap();
        let checks = revision_counts(stages, "verified-ir-body");
        assert_eq!(checks.len(), 2);
        if code != 10 {
            let linked = revision_counts(stages, "linked-instance");
            assert_eq!(linked, revision_counts(stages, "erased-instance"));
            // No test reaches anything in the library as others use it.
            assert_eq!((linked[0].1, linked[1]), (2, (0, 0)));
            assert_eq!(
                revision_counts(stages, "verified-type-table"),
                [(1, 0), (1, 0)]
            );
            assert_eq!(
                revision_counts(stages, "verified-foreign"),
                [(1, 0), (1, 0)]
            );
            // The caller changes too, and its bridge is published again.
            assert!(checks[0].0 > 0 && checks[0].1 >= 2, "{checks:?}");
            assert_eq!(checks[1], (0, 0));
        }
    }
    drop(request);
    assert_eq!(child.wait().unwrap().code(), Some(1));
}

#[cfg(jit)]
#[test]
fn chapter13_live_second_generic_caller_relocates_only_itself() {
    for jitter in [false, true] {
        let w = Workspace::new();
        fs::create_dir(w.0.join("src")).unwrap();
        w.write("Proverb.toml", "[package]\nname = \"edges\"\n");
        let mut args = vec!["test", "--session", "--timings", "--verify-incremental"];
        args.push(if jitter { "--jit" } else { "--aot" });
        args.push("report");
        let (mut child, mut request) = live_session(w.command(&args), w.0.join("stderr"));
        for code in 10..14 {
            let expr = if code % 2 == 1 {
                format!("identity({code}u32)")
            } else {
                format!("{code}u32")
            };
            w.write(
                "src/lib.prvb",
                format!(
                    "fn identity<T>(x:T)->T {{ x }}
                fn anchor()->u32 {{ identity(1u32) }}
                fn leaf()->u32 {{ {expr} }}
                #[test] fn report() -> Result<(),u32> {{ let _ = anchor(); Err(leaf()) }}"
                ),
            );
            let (events, done) = request();
            let reports: Vec<_> = events.iter().filter(|e| e["event"] == "finished").collect();
            assert_eq!(reports.len(), 1, "{events:?}");
            assert_eq!(reports[0]["code"], code);
            let stages = done["stages"].as_array().unwrap();
            assert_eq!(stages.iter().any(|s| s["stage"] == "jitter-unit"), jitter);
            let factory = revision_counts(stages, "jitter-factory");
            if jitter {
                assert_eq!(factory, [(u64::from(code > 10), u64::from(code == 10))]);
            } else {
                assert!(factory.is_empty());
            }
            if code > 10 {
                for name in ["erased-instance", "linked-instance"] {
                    let counts = revision_counts(stages, name);
                    assert_eq!((counts.len(), counts[1]), (2, (0, 0)));
                    assert!(counts[0].0 > 0 && counts[0].1 == 1, "{name} {counts:?}");
                }
            }
        }
        drop(request);
        assert_eq!(child.wait().unwrap().code(), Some(1));
    }
}

#[test]
fn chapter13_kv_source_revision_pins_the_module_set_and_checks_new_edges() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"sources\"\n");
    let root = "mod math;\nmod other;\nfn unused() -> u32 { self::math::answer() }\n#[test] fn report() -> Result<(),u32> { Err(self::math::answer()) }";
    let math = "pub fn old() -> u32 { 4u32 }\npub fn next() -> u32 { 5u32 }\npub fn answer() -> u32 { old() }";
    w.write("src/lib.prvb", root);
    w.write("src/math.prvb", math);
    w.write("src/other.prvb", "pub fn answer() -> u32 { 9u32 }");
    let run = |line: &str, expected: Option<u64>| {
        let command = w.command(&["test", "--session", "--timings"]);
        let (mut child, mut request) = live_requests(command, w.0.join("stderr"));
        let (events, done) = request(line);
        drop(request);
        child.wait().unwrap();
        let result = events
            .iter()
            .find(|e| e["event"] == "finished")
            .and_then(|e| e["code"].as_u64());
        assert_eq!(result, expected, "{events:?} {done}");
        if line.contains("missing") {
            assert!(
                events.iter().any(|e| e["code"] == "P0100"
                    && e["primary"]["start"] == math.rfind("old()").unwrap()
                    && e["primary"]["line"] == 3),
                "{events:?}"
            );
        }
        if expected.is_none() {
            assert_eq!(done["success"], false);
        }
        done
    };
    let base = run("run", Some(4));
    let id = base["snapshot"].as_str().unwrap();
    let start = math.rfind("old()").unwrap();
    let edit = |snapshot: &str, value: &str| {
        format!(
            "run {}",
            serde_json::json!({"base":0,"snapshot":snapshot,"path":"src/math.prvb","start":start,"end":start+5,"text":value})
        )
    };
    // The same proof fails in production and in tests. The speculative
    // frontend must never report it twice or publish a runnable revision.
    // Check recovery in the same process against the unedited disk source.
    let rejected = |jobs: &str| {
        let command = w.command(&["test", "--session", "--timings", "-j", jobs]);
        let (mut child, mut request) = live_requests(command, w.0.join("stderr"));
        let (events, done) = request(&edit(id, "prove!(false) by compute; next()"));
        assert_eq!(done["success"], false);
        assert!(done.get("snapshot").is_none());
        assert_eq!(events.len(), 1, "{events:?}");
        assert_eq!(events[0]["code"], "P0312");
        let (recovered, _) = request("run");
        assert!(
            recovered
                .iter()
                .any(|e| e["event"] == "finished" && e["code"] == 4),
            "{recovered:?}"
        );
        drop(request);
        child.wait().unwrap();
        events
    };
    assert_eq!(rejected("1"), rejected("2"));
    // An unrelated disk write must never enter an explicitly pinned input.
    w.write(
        "src/lib.prvb",
        root.replace("unused() -> u32", "unused() -> bool"),
    );
    let done = run(&edit(id, "next()"), Some(5));
    for s in done["stages"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|s| s["stage"] == "checked-components")
    {
        assert_eq!(s["available_modules"], 3);
        assert_eq!(s["modules"], 2);
        assert_eq!(s["omitted"], 4);
    }
    let switched = run(&edit(id, "crate::other::answer()"), Some(9));
    let activated: Vec<_> = switched["stages"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|s| s["stage"] == "checked-components")
        .map(|s| s["modules"].as_u64().unwrap())
        .collect();
    assert_eq!(activated, [3]);
    run(&edit(id, "missing()"), None);
    run(&edit(id, "false"), None);
    run(&edit(&"0".repeat(64), "next()"), None);
    run("run", None);
    w.write("src/lib.prvb", root);
    w.write("src/math.prvb", math.replace("{ old() }", "{ next() }"));
    let disk = run("run", Some(5));
    assert_eq!(
        disk["stages"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|s| s["stage"] == "checked-components")
            .count(),
        1
    );
    w.write(
        "src/math.prvb",
        math.replace("pub fn old", "fn old")
            .replace("pub fn answer", "fn answer"),
    );
    run("run", None);
}

#[test]
fn chapter13_kv_restart_checks_changed_private_components_and_recovers() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"islands\"\n");
    let write = |value: &str, ty: &str| {
        w.write(
            "src/lib.prvb",
            format!(
                "fn unrelated() -> u32 {{ 1u32 }}
             fn inner() -> u32 {{ 2u32 }}
             fn outer() -> u32 {{ inner() }}
             fn hidden() -> {ty} {{ {value} }}
             #[test] fn report() {{}}"
            ),
        );
    };
    for (value, ty, success, omitted) in [
        ("true", "u32", false, None), // failed checks leave no index
        ("3u32", "u32", true, None),
        ("false", "u32", false, Some(3)),
        ("outer()", "u32", true, Some(1)),
        ("3u32", "bool", false, None), // signature change
        ("4u32", "u32", true, Some(3)),
    ] {
        write(value, ty);
        let command = w.command(&["test", "--session", "--timings"]);
        let (mut child, mut request) = live_session(command, w.0.join("stderr"));
        let (events, done) = request();
        assert_eq!(done["success"], success, "{events:?}");
        let slices = done["stages"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|s| s["stage"] == "checked-components")
            .map(|s| s["omitted"].as_u64().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(
            slices,
            omitted.map_or_else(Vec::new, |n| vec![n]),
            "{value}"
        );
        if value == "4u32" {
            // Partial syntax is never reused as an ordinary whole-file
            // parent, even when the next edit touches a previously hidden row.
            let full = fs::read_to_string(w.0.join("src/lib.prvb")).unwrap();
            w.write("src/lib.prvb", full.replace("1u32", "false"));
            let (_, done) = request();
            assert_eq!(done["success"], false);
            write("5u32", "u32");
            assert_eq!(request().1["success"], true);
        }
        drop(request);
        assert_eq!(child.wait().unwrap().success(), success);
    }
}

#[test]
fn chapter13_kv_library_check_restarts_without_projecting_full_outputs() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"narrow\"\n");
    let check = |value: &str, flags: &[&str], ok: bool| {
        w.write(
            "src/lib.prvb",
            format!("fn a() -> u32 {{ {value} }} fn b() -> u32 {{ 2u32 }}"),
        );
        let output = w
            .command(&["check", "--timings-json", "report.json"])
            .args(flags)
            .output()
            .unwrap();
        assert_eq!(output.status.success(), ok, "{}", text(&output));
        let report: Value =
            serde_json::from_slice(&fs::read(w.0.join("report.json")).unwrap()).unwrap();
        report["stages"]
            .as_array()
            .unwrap()
            .iter()
            .any(|s| s["stage"] == "checked-components")
    };
    assert!(!check("1u32", &[], true));
    assert!(check("true", &[], false));
    assert!(!check("true", &["--verify-incremental"], false));
    assert!(check("3u32", &[], true));
    assert!(!check("4u32", &["--types"], true));
    assert!(!check("b()", &[], true));
}

#[test]
fn chapter13_kv_revision_pages_recheck_content_signatures_and_proofs() {
    for verify in [false, true] {
        let w = Workspace::new();
        fs::create_dir(w.0.join("src")).unwrap();
        w.write("Proverb.toml", "[package]\nname = \"restart\"\n");
        let restart = |ty: &str, value: &str, expected: Option<&str>| {
            w.write(
                "src/lib.prvb",
                format!(
                    "logic fn zero() -> {ty} {{ {value} }}
                 logic fn law() -> @(zero() === 0) {{ prove!(zero() === unfold!(zero())) }}
                 fn stable() -> u32 {{ 23u32 }}
                 #[test] fn report() {{}}"
                ),
            );
            let mut command = w.command(&["test", "--session", "--timings"]);
            if verify {
                command.arg("--verify-incremental");
            }
            let (mut child, mut request) = live_session(command, w.0.join("stderr"));
            let (events, done) = request();
            drop(request);
            assert_eq!(
                child.wait().unwrap().success(),
                expected.is_none(),
                "{events:?}"
            );
            assert_eq!(done["success"], expected.is_none(), "{events:?}");
            if let Some(code) = expected {
                assert!(events.iter().any(|e| e["code"] == code), "{events:?}");
            }
            done["stages"]
                .as_array()
                .unwrap()
                .iter()
                .find(|s| s["stage"] == "resident-bodies")
                .unwrap()
                .clone()
        };
        let first = restart("Nat", "0", None);
        assert_eq!(first["restart_writes"], 1);
        let stale = restart("Nat", "1", Some("P0312"));
        assert_eq!(stale["restart_matches"], 4, "{stale}");
        assert_eq!(stale["restart_writes"], 0);
        let repaired = restart("Nat", "0", None);
        assert_eq!(repaired["restart_matches"], 5, "{repaired}");
        let invalid = restart("bool", "true", Some("P0200"));
        assert_eq!(invalid["restart_matches"], 3, "{invalid}");
        restart("Nat", "0", None);
    }
}

#[test]
fn chapter13_live_sibling_replay_rechecks_equations_of_its_own() {
    for verify in [false, true] {
        let w = Workspace::new();
        fs::create_dir(w.0.join("src")).unwrap();
        w.write("Proverb.toml", "[package]\nname = \"sibling\"\n");
        let mut command = w.command(&["test", "--session", "--timings"]);
        if verify {
            command.arg("--verify-incremental");
        }
        let (mut child, mut request) = live_session(command, w.0.join("stderr"));
        for value in [1, 0] {
            w.write(
                "src/lib.prvb",
                format!(
                    "#[cfg(test)] logic fn zero() -> Nat {{ 0 }}
                 #[cfg(not(test))] logic fn zero() -> Nat {{ {value} }}
                 logic fn law() -> @(zero() === 0) {{ prove!(zero() === unfold!(zero())) }}
                 fn shared() -> u32 {{ 23u32 }}
                 #[test] fn report() {{}}"
                ),
            );
            let (events, done) = request();
            assert_eq!(done["success"], value == 0, "{events:?}");
            if value == 1 {
                assert!(events.iter().any(|e| e["code"] == "P0312"), "{events:?}");
                let memory = done["stages"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .filter(|s| s["stage"] == "resident-bodies")
                    .collect::<Vec<_>>();
                assert_eq!(memory.len(), 2);
                assert_eq!(memory[0]["hits"], 0);
                assert!(memory[1]["hits"].as_u64().unwrap() > 0);
            }
        }
        drop(request);
        assert!(child.wait().unwrap().success());
    }
}

#[test]
fn chapter13_live_logical_exports_still_require_current_proofs() {
    for verify in [false, true] {
        // A comparison goes over the library without its tests too.
        let targets = 1 + usize::from(verify);
        let w = Workspace::new();
        fs::create_dir(w.0.join("src")).unwrap();
        w.write("Proverb.toml", "[package]\nname = \"logical_exports\"\n");
        let mut args = vec!["test", "--session", "--timings"];
        if verify {
            args.push("--verify-incremental");
        }
        let command = w.command(&args);
        let (mut child, mut request) = live_session(command, w.0.join("stderr"));
        for (code, value) in [(1, 0), (2, 0), (3, 1), (4, 0)] {
            w.write(
                "src/lib.prvb",
                format!(
                    "logic fn zero() -> Nat {{ {value} }}
                 logic fn law() -> @(zero() === 0) {{ prove!(zero() === unfold!(zero())) }}
                 fn edit() -> u32 {{ {code}u32 }}
                 #[test] fn report() {{}}"
                ),
            );
            let (events, done) = request();
            let stages = done["stages"].as_array().unwrap();
            assert_eq!(done["success"], value == 0, "edit {code}: {events:?}");
            if code == 2 {
                let counts = revision_counts(stages, "typed-export");
                assert_eq!(counts.len(), targets);
                assert!(
                    counts.iter().all(|&(hits, work)| hits >= 2 && work == 1),
                    "{counts:?}"
                );
            }
            if value != 0 {
                // A retained type derivation for law cannot prove it under
                // the changed equation. No erasure or guest may run.
                assert_eq!(revision_counts(stages, "typed-export"), [(3, 2)]);
                assert!(revision_counts(stages, "erased-instance").is_empty());
                assert!(!events.iter().any(|e| e["event"] == "finished"));
                assert!(events.iter().any(|e| e["code"] == "P0312"), "{events:?}");
            }
        }
        drop(request);
        assert!(child.wait().unwrap().success());
    }
}

#[test]
fn chapter13_live_relocates_node_exports_but_refreshes_byte_positions() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"relocated\"\n");
    let command = w.command(&["test", "--session", "--timings", "report"]);
    let (mut child, mut request) = live_session(command, w.0.join("stderr"));
    for (i, value) in [11, 1234, 1235, 9, 11].into_iter().enumerate() {
        w.write("src/lib.prvb",format!("fn leaf() -> u32 {{ {value}u32 }} fn caller() -> u32 {{ leaf() }} #[test] fn report() -> Result<(),u32> {{ Err(caller()) }}"));
        let (events, done) = request();
        let report = events.iter().find(|e| e["event"] == "finished").unwrap();
        assert_eq!(report["code"], value);
        if i == 0 {
            continue;
        }
        let shifted = i != 2;
        let stages = done["stages"].as_array().unwrap();
        for (name, looks) in [
            // The files of the library without its tests are selected too.
            ("root-projections", 2),
            ("resolved-environment", 1),
            ("interface-revisions", 1),
        ] {
            let kept = vec![(1, 0); looks];
            assert_eq!(revision_counts(stages, name), kept, "{name} at {value}");
        }
        assert_eq!(revision_counts(stages, "typed-export"), [(3, 1)]);
        assert_eq!(revision_counts(stages, "elaborated-decl"), [(3, 1)]);
        for stage in stages.iter().filter(|s| s["stage"] == "resident-bodies") {
            assert_eq!(stage["declarations_reused"], true);
            assert_eq!(stage["visited"], 1);
            assert_eq!(stage["relocated_exports"].as_u64().unwrap() > 0, shifted);
        }
    }
    drop(request);
    assert_eq!(child.wait().unwrap().code(), Some(1));
}

#[test]
fn chapter13_live_exports_track_alternating_edits_in_one_file() {
    for verify in [false, true] {
        // A comparison goes over the library without its tests too.
        let targets = 1 + usize::from(verify);
        let w = Workspace::new();
        fs::create_dir(w.0.join("src")).unwrap();
        w.write("Proverb.toml", "[package]\nname = \"edits\"\n");
        let mut args = vec!["test", "--session", "--timings"];
        if verify {
            args.push("--verify-incremental");
        }
        args.push("report");
        let command = w.command(&args);
        let (mut child, mut request) = live_session(command, w.0.join("stderr"));
        // Same positions and token kinds throughout. Reverting a literal
        // can hit portable storage but must replace the last live tree.
        let mut retained = None;
        for (one, two, call, expected, misses, signature_hit) in [
            (11, 21, "one", 11, None, 0),
            (12, 21, "one", 12, Some(1), 1),
            (12, 22, "one", 12, Some(1), 1),
            (11, 22, "one", 11, Some(1), 1),
            (
                11,
                22,
                "two",
                22,
                (!verify).then_some(1),
                u64::from(!verify),
            ),
            (11, 21, "two", 21, Some(1), 1),
            (11, 21, "two", 21, Some(0), 1),
            (15, 23, "two", 23, Some(2), 1),
            (11, 21, "two", 21, Some(2), 1),
        ] {
            w.write(
                "src/lib.prvb",
                format!(
                    "fn one() -> u32 {{ {one}u32 }}
                 fn two() -> u32 {{ {two}u32 }}
                 fn pick() -> u32 {{ {call}() }}
                 #[test] fn report() -> Result<(),u32> {{ Err(pick()) }}"
                ),
            );
            let (events, done) = request();
            let reports: Vec<_> = events.iter().filter(|e| e["event"] == "finished").collect();
            assert_eq!(reports.len(), 1, "{events:?}");
            assert_eq!(reports[0]["code"], expected);
            if !verify {
                let projected = matches!(misses, Some(0 | 1));
                let expected = if projected { (1, 0) } else { (0, 1) };
                assert_eq!(
                    revision_counts(done["stages"].as_array().unwrap(), "root-projections"),
                    [expected; 2],
                    "{one} {two} {call}"
                );
            }
            if misses == Some(1) {
                assert_eq!(
                    revision_counts(done["stages"].as_array().unwrap(), "module-revisions"),
                    [(0, 1), (1, 0)]
                );
            }
            let bytes: Vec<_> = done["stages"]
                .as_array()
                .unwrap()
                .iter()
                .filter(|s| s["stage"] == "resident-bodies")
                .inspect(|s| {
                    // Fresh collection already populated the live file.
                    // A same-width call edit changes a resolved binding.
                    assert_eq!(s["signature_hits"], signature_hit, "{one} {two} {call}");
                    assert_eq!(s["declarations_reused"], signature_hit == 1 && !verify);
                })
                .inspect(|s| {
                    if !verify && let Some(n) = misses {
                        assert_eq!(s["sparse"], true, "{s}");
                        assert_eq!(s["visited"], n, "{s}");
                    }
                })
                .map(|s| s["source_bytes"].as_u64().unwrap())
                .collect();
            assert_eq!(bytes.len(), targets);
            assert!(bytes.iter().all(|&n| n > 0));
            if let Some(previous) = retained.replace(bytes.clone()) {
                assert_eq!(bytes, previous);
            }
            let counts = revision_counts(done["stages"].as_array().unwrap(), "typed-export");
            assert_eq!(counts.len(), targets);
            for (hits, rebuilt) in counts {
                if let Some(n) = misses {
                    assert_eq!(rebuilt, n, "{one} {two} {call}");
                } else {
                    // A changed binding invalidates the numbered namespace.
                    assert_eq!(hits, 0, "{one} {two} {call}");
                }
            }
        }
        drop(request);
        assert_eq!(child.wait().unwrap().code(), Some(1));
    }
}

#[test]
fn chapter13_live_some_recovers_after_cycle() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"opaque\"\n");
    let mut command = w.command(&["test", "--session", "--timings", "report"]);
    command.env("PROVERB_KV_DIR", w.0.join("db"));
    let (mut child, mut request) = live_session(command, w.0.join("stderr"));
    for body in ["h4()", "5u32", "6u32"] {
        w.write(
            "src/lib.prvb",
            format!(
                "trait Show {{ fn show(&self) -> u32; }}
             impl Show for u32 {{ fn show(&self) -> u32 {{ self }} }}
             fn h0() -> Some<|S: Show| -> S> {{ let x: Some<|S: Show| -> S> = h1(); x }}
             fn h1() -> Some<|S: Show| -> S> {{ 1u32 }}
             fn h4() -> Some<|S: Show| -> S> {{ {body} }}
             #[test] fn report() -> Result<(),u32> {{ Err(h0().show()) }}"
            ),
        );
        let (events, done) = request();
        if body == "h4()" {
            assert!(
                format!("{events:?}{done:?}").contains("P0298"),
                "{events:?} {done:?}"
            );
        } else {
            assert!(
                events
                    .iter()
                    .any(|e| e["event"] == "finished" && e["code"] == 1),
                "{events:?}"
            );
        }
    }
    drop(request);
    assert_eq!(child.wait().unwrap().code(), Some(1));
}

#[test]
fn chapter13_live_some_result_changes_the_callers_dispatch() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"opaque\"\n");
    let mut command = w.command(&["test", "--session", "--timings", "report"]);
    command.env("PROVERB_KV_DIR", w.0.join("db"));
    let (mut child, mut request) = live_session(command, w.0.join("stderr"));
    // Re-hide through a second declaration. The unchanged caller must
    // see the new representation. Unrelated edits must stay sparse too.
    let padding: String = (0..128)
        .map(|i| format!("fn pad{i}() -> u32 {{ 0 }}\n"))
        .collect();
    for (ty, other, literal, expected) in [
        ("u32", "u32", 0, 32),
        ("u32", "u32", 1, 32),
        ("u32", "u64", 1, 32),
        ("u64", "u64", 1, 64),
        ("u32", "u64", 1, 32),
    ] {
        w.write(
            "src/lib.prvb",
            format!(
                "trait Read {{ fn read(&self) -> u32; }}
                 impl Read for u32 {{ fn read(&self) -> u32 {{ 32 }} }}
                 impl Read for u64 {{ fn read(&self) -> u32 {{ 64 }} }}
                 fn hidden() -> Some<|S: Read| -> S> {{ 1{ty} }}
                 fn forward() -> Some<|S: Read| -> S> {{ hidden() }}
                 fn pick() -> u32 {{ forward().read() }}
                 fn other() -> {other} {{ {literal} }}
                 {padding}
                 #[test] fn report() -> Result<(),u32> {{ Err(pick()) }}"
            ),
        );
        let (events, done) = request();
        if literal != 0 {
            let stages = done["stages"].as_array().unwrap();
            let mut seen = 0;
            for stage in stages.iter().filter(|s| s["stage"] == "resident-bodies") {
                assert_eq!(stage["sparse"], true, "{stage}");
                assert!(stage["visited"].as_u64().unwrap() < 10, "{stage}");
                seen += 1;
            }
            // Without --verify-incremental the live driver checks only the test target.
            assert_eq!(seen, 1);
        }
        let reports: Vec<_> = events.iter().filter(|e| e["event"] == "finished").collect();
        assert_eq!(reports.len(), 1, "{events:?}");
        assert_eq!(reports[0]["code"], expected, "{ty}");
    }
    drop(request);
    assert_eq!(child.wait().unwrap().code(), Some(1));
}

#[test]
fn chapter13_live_rechecks_unselected_values_under_shared_declarations() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"untaken\"\n");
    let command = w.command(&["test", "--session", "--timings", "report"]);
    let (mut child, mut request) = live_session(command, w.0.join("stderr"));
    for (i, ty) in ["u32", "u64", "u32"].iter().enumerate() {
        w.write(
            "src/lib.prvb",
            format!(
                "fn unused() -> u32 {{ 7{ty} }} #[test] fn report() -> Result<(),u32> {{ Ok(()) }}"
            ),
        );
        let (events, done) = request();
        let stages = done["stages"].as_array().unwrap();
        assert_eq!(done["success"], i != 1, "{events:?}");
        let hits = stages
            .iter()
            .filter(|s| s["stage"] == "resident-bodies" && s["declarations_reused"] == true)
            .count();
        assert_eq!(hits, [0, 1, 1][i], "{done}");
        assert_eq!(events.iter().any(|e| e["event"] == "finished"), i != 1);
    }
    drop(request);
    assert!(child.wait().unwrap().success());
}

#[test]
fn chapter13_live_exports_require_current_positions_and_headers() {
    for verify in [false, true] {
        // A comparison goes over the library without its tests too.
        let targets = 1 + usize::from(verify);
        let w = Workspace::new();
        fs::create_dir(w.0.join("src")).unwrap();
        w.write("Proverb.toml", "[package]\nname = \"exports\"\n");
        let mut args = vec!["test", "--session", "--timings"];
        if verify {
            args.push("--verify-incremental");
        }
        args.push("report");
        let command = w.command(&args);
        let (mut child, mut request) = live_session(command, w.0.join("stderr"));
        for (code, arg, pad, retain, moved) in [
            (11, "x", "", false, false),
            (12, "x", "", true, false),
            (13, "y", "", false, false),
            (14, "y", "", true, false),
            (15, "y", "  ", true, true),
            (16, "y", "  ", true, false),
        ] {
            w.write(
                "src/lib.prvb",
                format!(
                    "{pad}fn edit() -> u32 {{ {code}u32 }}
                 fn relay({arg}: u32) -> u32 {{ {arg} }}
                 fn caller() -> u32 {{ relay(relay(relay(relay(edit())))) }}
                 #[test] fn report() -> Result<(),u32> {{ Err(caller()) }}"
                ),
            );
            let (events, done) = request();
            let reports: Vec<_> = events.iter().filter(|e| e["event"] == "finished").collect();
            assert_eq!(reports.len(), 1, "{events:?}");
            assert_eq!(reports[0]["code"], code);
            let stages = done["stages"].as_array().unwrap();
            // The resolution follows an edit to a header too.
            let hit = if code == 11 { (0, 1) } else { (1, 0) };
            assert_eq!(
                revision_counts(stages, "resolved-environment"),
                vec![hit; targets]
            );
            let counts = revision_counts(stages, "typed-export");
            assert_eq!(counts.len(), targets);
            for (hits, misses) in counts {
                // A check on the side collects the signatures again, and has
                // no export at the new positions to compare with.
                if retain && !(verify && moved) {
                    assert!(
                        hits >= 2 && misses == 1,
                        "edit {code}: {hits} hits, {misses} misses"
                    );
                } else if code == 13 && !verify {
                    // The edited body, the other header and its one caller.
                    assert_eq!(misses, 3, "edit {code}: {hits} hits");
                } else {
                    assert_eq!(hits, 0, "edit {code}");
                }
            }
            if code == 15 {
                // Body replay can remap a declaration even if its tree moved.
                assert!(
                    revision_counts(stages, "typed-body")
                        .iter()
                        .all(|&(hits, _)| hits >= 2)
                );
            }
        }
        drop(request);
        assert_eq!(child.wait().unwrap().code(), Some(1));
    }
}

/// A function that a test build leaves out, so that the library needs a check
/// of its own.
const UNTESTED: &str = "#[cfg(not(test))] fn untested() {}";

fn assert_single_body_per_target(stages: &[Value]) {
    for (name, count) in [
        ("resident-bodies", "visited"),
        ("elaboration-ready", "visited"),
        ("admission-work", "body_jobs"),
    ] {
        let records: Vec<_> = stages.iter().filter(|s| s["stage"] == name).collect();
        assert_eq!(records.len(), 2, "{name}");
        for s in records {
            assert_eq!(s["sparse"], true, "{s}");
            assert_eq!(s[count], 1, "{s}");
        }
    }
}

/// A program whose functions lean on more than each other's signatures: a
/// trait's contract that an implementation restates, lemmas, a text and a
/// static.
const PROVED_PROGRAM: &str = r#"
use std::iter::Iterator;
use std::logical::ModelOf;
static LIMIT: usize = 3;
struct Countdown { n: usize }
impl Iterator for Countdown {
    type Item = usize;
    type Needs = ();
    type NeedsMut = ();
    logic fn step(b: ModelOf<Self>, item: ModelOf<Option<usize>>, a: ModelOf<Self>) -> Prop {
        if decide!(b.n === 0) { item === None && a === b }
        else { item === Some(b.n) && a.n + 1 === b.n }
    }
    logic fn within(o: ModelOf<Self>, n: ModelOf<Self>) -> Prop { n.n <= o.n }
    logic fn within_start(o: ModelOf<Self>) -> @(unfold!(Self::within(o, o))) { _ }
    logic fn within_step(o: ModelOf<Self>, b: ModelOf<Self>, item: ModelOf<Option<usize>>,
        a: ModelOf<Self>, w: @(unfold!(Self::within(o, b))), s: @(unfold!(Self::step(b, item, a))))
        -> @(unfold!(Self::within(o, a))) { if decide!(b.n === 0) { _ } else { _ } }
    fn next(&mut self) -> (item: Option<usize>)
        needs(&(), &mut ())
        gives(@(unfold!(Self::step(self, item, final!(self)))))
    {
        if h: self.n == 0 { None }
        else { let k = self.n; self.n = self.n - 1; Some(k) }
    }
}
fn text() -> usize { "one".len() }
fn at(xs: &[usize; 3], i: usize) -> (e: usize) needs(@(i < 3)) gives(@(e === xs[i])) { xs[i] }
fn total() -> usize {
    let mut c = Countdown { n: LIMIT };
    let x = c.next();
    let first = match x { Some(v) => v, None => 9 };
    let xs = [10usize, 20usize, 30usize];
    first.wrapping_add(text()).wrapping_add(at(&xs, 1))
}
#[test] fn report() -> Result<(), u32> { Err(u32::truncate(total())) }
"#;

/// An edit inside a function redoes that function alone, whatever kinds of
/// declaration its program has.
#[test]
fn chapter13_live_edits_stay_sparse_beside_contracts_texts_and_statics() {
    for verify in [false, true] {
        let w = Workspace::new();
        fs::create_dir(w.0.join("src")).unwrap();
        w.write("Proverb.toml", "[package]\nname = \"proved\"\n");
        let mut args = vec!["test", "--session", "--timings"];
        if verify {
            args.push("--verify-incremental");
        }
        args.push("report");
        let command = w.command(&args);
        let (mut child, mut request) = live_session(command, w.0.join("stderr"));
        let mut source = format!("{PROVED_PROGRAM}{UNTESTED}");
        for (from, to, code, sparse) in [
            ("", "", 26, false),
            // Another length, so the static that holds the text changes type.
            ("\"one\"", "\"four\"", 27, true),
            ("self.n = self.n - 1", "self.n = k - 1", 27, true),
            ("{ xs[i] }", "{ let e = xs[i]; e }", 27, true),
            // A static's value is no body: everything is looked at again.
            ("LIMIT: usize = 3", "LIMIT: usize = 5", 29, false),
            ("\"four\"", "\"five\"", 29, true),
            ("\"five\"", "\"seven\"", 30, true),
            ("{ let e = xs[i]; e }", "{ xs[i] }", 30, true),
        ] {
            if !from.is_empty() {
                assert_eq!(source.matches(from).count(), 1, "{from}");
                source = source.replace(from, to);
            }
            w.write("src/lib.prvb", &source);
            let (events, done) = request();
            let reports: Vec<_> = events.iter().filter(|e| e["event"] == "finished").collect();
            assert_eq!(reports.len(), 1, "{to}: {events:?}");
            assert_eq!(reports[0]["code"], code, "{to}");
            // The check on the side looks at everything by design.
            if sparse && !verify {
                assert_single_body_per_target(done["stages"].as_array().unwrap());
            }
        }
        drop(request);
        assert_eq!(child.wait().unwrap().code(), Some(1));
    }
}

/// A body that names a static is not elaborated again when the static's
/// value is another one, but a proof in it that rests on the value is
/// checked against it.
#[test]
fn chapter13_live_a_proof_follows_the_value_of_a_static() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"valued\"\n");
    let command = w.command(&["test", "--session", "--timings", "report"]);
    let (mut child, mut request) = live_session(command, w.0.join("stderr"));
    for (i, (limit, proved, holds)) in [(3, 3, true), (4, 3, false), (3, 3, true), (4, 4, true)]
        .into_iter()
        .enumerate()
    {
        w.write(
            "src/lib.prvb",
            format!(
                "static LIMIT: u32 = {limit};
                 fn read() -> u32 {{ LIMIT }}
                 fn known() -> (n: u32) gives(@(n === {proved}u32)) {{ LIMIT }}
                 #[test] fn report() -> Result<(), u32> {{ Err(read().wrapping_mul(known())) }}"
            ),
        );
        let (events, done) = request();
        let report = events.iter().find(|e| e["event"] == "finished");
        let code = report.map(|e| e["code"].as_u64().unwrap());
        assert_eq!(
            code,
            holds.then_some(limit * limit),
            "revision {i}: {events:?}"
        );
        if i == 2 {
            let stages = done["stages"].as_array().unwrap();
            let elaborated = stages.iter().filter(|s| s["stage"] == "elaborated-decl");
            let again: Vec<_> = elaborated.map(|s| &s["recomputed"]).collect();
            assert_eq!(again, [1]);
        }
    }
    drop(request);
    assert_eq!(child.wait().unwrap().code(), Some(1));
}

/// An array length that names a constant of an implementation is another one
/// after an edit of that constant, also where only its file was written.
#[test]
fn chapter13_live_a_length_follows_a_constant_of_an_implementation() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"lengths\"\n");
    w.write(
        "src/lib.prvb",
        "mod head;
         use head::Head;
         struct Page { bytes: [u8; Head::SIZE] }
         const ALL: usize = size_of<Page>();
         fn read() -> u32 { if ALL == 4 { 4 } else if ALL == 8 { 8 } else { 1 } }
         #[test] fn report() -> Result<(), u32> { Err(read()) }",
    );
    let command = w.command(&["test", "--session", "--timings", "report"]);
    let (mut child, mut request) = live_session(command, w.0.join("stderr"));
    let edits = [
        ("pub const SIZE: usize = 4;", Some(4)),
        ("pub const SIZE: usize = 8;", Some(8)),
        ("pub const OTHER: usize = 8;", None),
        (
            "pub const OTHER: usize = 4; pub const SIZE: usize = 8;",
            Some(8),
        ),
        (
            "pub const OTHER: usize = 4; pub const SIZE: usize = Self::OTHER;",
            Some(4),
        ),
        (
            "pub const OTHER: usize = 8; pub const SIZE: usize = Self::OTHER;",
            Some(8),
        ),
    ];
    for (i, (constants, size)) in edits.into_iter().enumerate() {
        w.write(
            "src/head.prvb",
            format!("pub struct Head {{}}\nimpl Head {{ {constants} }}"),
        );
        let (events, _) = request();
        let report = events.iter().find(|e| e["event"] == "finished");
        let code = report.map(|e| e["code"].as_u64().unwrap());
        assert_eq!(code, size, "revision {i}: {events:?}");
    }
    drop(request);
    child.wait().unwrap();
}

/// A proof is found again when an edit changes a strategy that it runs, or a
/// definition that the strategy opens. The closures of proofs are no
/// callbacks, so none of these edits expands anything.
#[test]
fn chapter13_live_proofs_follow_the_strategies_that_find_them() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"found\"\n");
    let command = w.command(&["test", "--session", "--timings", "report"]);
    let (mut child, mut request) = live_session(command, w.0.join("stderr"));
    let base = [
        ("RUNS", "g.linear()"),
        ("SMALL", "n < 10"),
        ("OPENS", "g.open(names!(small)).linear()"),
        ("VALUE", "7u32"),
    ];
    let program = |edit: Option<(&str, &str)>| {
        let text = "use std::proof::{Goal, Proof};
            logic fn runs(g: Goal) -> Option<Proof> { RUNS }
            logic fn finds(g: Goal) -> Option<Proof> { runs(g) }
            logic fn small(n: Nat) -> Prop { SMALL }
            logic fn weaker(a: Nat, _h: @(a < 3)) -> @(a <= 3) { prove!(_) by finds }
            fn last() -> u32 {
                let k = 5u32;
                let _h: @(small(k)) = prove!(_) by |g: Goal| OPENS;
                k
            }
            fn other() -> u32 { VALUE }
            #[test] fn report() -> Result<(), u32> { Err(last().wrapping_mul(other())) }"
            .to_owned();
        let pieces = base.iter().map(|&(name, piece)| match edit {
            Some((edited, piece)) if edited == name => (name, piece),
            _ => (name, piece),
        });
        pieces.fold(text, |text, (name, piece)| text.replace(name, piece))
    };
    let none = Some(("RUNS", "Option::None"));
    let tries =
        "match g.linear() { Option::Some(p) => Option::Some(p), Option::None => Option::None }";
    let tries = Some(("RUNS", tries));
    for (i, (edit, says)) in [
        (None, Ok(35)),
        (Some(("VALUE", "8u32")), Ok(40)),
        (none, Err("a <= 3")),
        (None, Ok(35)),
        (Some(("SMALL", "n < 5")), Err("5 < 5")),
        (Some(("SMALL", "n < 6")), Ok(35)),
        (Some(("OPENS", "g.linear()")), Err("small(5)")),
        (None, Ok(35)),
        (tries, Ok(35)),
        (none, Err("a <= 3")),
        (Some(("VALUE", "9u32")), Ok(45)),
    ]
    .into_iter()
    .enumerate()
    {
        w.write("src/lib.prvb", program(edit));
        let (events, done) = request();
        let shown = format!("revision {i}, {edit:?}: {events:?}");
        match says {
            Ok(code) => {
                let report = events.iter().find(|e| e["event"] == "finished");
                let report = report.unwrap_or_else(|| panic!("{shown}"));
                assert_eq!(report["code"], code, "{shown}");
            }
            Err(goal) => assert!(shown.contains(goal) && shown.contains("P0312"), "{shown}"),
        }
        let stages = done["stages"].as_array().unwrap();
        assert_eq!(revision_counts(stages, "callback-expansion"), [], "{shown}");
    }
    drop(request);
    child.wait().unwrap();
}

/// Declarations of each kind that lean on each other's headers.
const DECLARED_PROGRAM: &str = r#"
use std::logical::ModelOf;
struct Point { x: u32 }
enum Shape { Dot, Line(u32) }
type Count = u32;
pub logic fn is_five(n: ModelOf<u32>) -> Prop { n === 5u32 }
logic fn hidden(n: ModelOf<u32>) -> Prop { n === 5u32 }
trait Size {
    fn extent(&self) -> u32;
    fn double(&self) -> u32 { self.extent().wrapping_mul(2) }
}
impl Size for Point { fn extent(&self) -> u32 { self.x } }
impl Size for Shape {
    fn extent(&self) -> u32 { match self { Shape::Dot => 1, Shape::Line(n) => n } }
}
fn five() -> (n: u32) gives(@(n === 5u32)) { 5 }
pub fn from_five() -> (n: u32) gives(@(unfold!(is_five(n)))) { five() }
fn count(n: Count) -> Count { n }
fn total() -> u32 {
    let p = Point { x: 3 };
    let s = Shape::Line(4);
    p.double().wrapping_add(s.extent()).wrapping_add(from_five()).wrapping_add(count(1))
}
fn alone(n: u32) -> u32 { n }
#[test] fn report() -> Result<(), u32> { Err(alone(total())) }
"#;

/// Replacements in a program's text, what its test then reports or the error,
/// and how many declarations each target elaborates again.
type LiveEdit<'a> = (&'a [(&'a str, &'a str)], Result<u32, &'a str>, Option<u32>);

/// Follow the edits in one session, which never starts over.
fn live_edits(program: &str, edits: &[LiveEdit<'_>]) {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"declared\"\n");
    let command = w.command(&["test", "--session", "--timings", "report"]);
    let (mut child, mut request) = live_session(command, w.0.join("stderr"));
    let mut source = program.to_string();
    for &(edits, expected, again) in edits {
        for (from, to) in edits {
            assert_eq!(source.matches(from).count(), 1, "{from}");
            source = source.replace(from, to);
        }
        w.write("src/lib.prvb", &source);
        let (events, done) = request();
        let what = edits.last().map_or("nothing", |(_, to)| to);
        let found = events.iter().find(|e| e["event"] == "finished");
        let error = events.iter().find(|e| e["severity"] == "error");
        match expected {
            Ok(code) => {
                assert!(error.is_none(), "{what}: {error:?}");
                assert_eq!(found.unwrap()["code"], code, "{what}");
            }
            Err(code) => assert_eq!(error.expect(what)["code"], code, "{what}"),
        }
        let stages = done["stages"].as_array().unwrap();
        for s in stages.iter().filter(|_| !edits.is_empty()) {
            if s["stage"] == "resident-bodies" || s["stage"] == "elaboration-ready" {
                assert_eq!(s["sparse"], true, "{what}: {s}");
            }
        }
        let ready = stages.iter().find(|s| s["stage"] == "elaboration-ready");
        if let Some(again) = again {
            assert_eq!(ready.expect(what)["visited"], again, "{what}");
        }
    }
    drop(request);
    assert_eq!(child.wait().unwrap().code(), Some(1));
}

/// An edit of any declaration redoes what it reaches, and nothing else.
#[test]
fn chapter13_live_edits_of_any_declaration_stay_sparse() {
    live_edits(
        DECLARED_PROGRAM,
        &[
            (&[][..], Ok(16), None),
            (
                &[
                    ("Point { x: u32 }", "Point { x: u32, y: bool }"),
                    ("Point { x: 3 }", "Point { x: 4, y: true }"),
                ],
                Ok(18),
                Some(4),
            ),
            (
                &[
                    ("Dot, Line(u32)", "Dot, Line(u32), Wide"),
                    ("Shape::Dot => 1", "Shape::Dot | Shape::Wide => 1"),
                ],
                Ok(18),
                Some(4),
            ),
            (&[("Shape::Line(4)", "Shape::Wide")], Ok(15), Some(1)),
            (
                &[
                    ("type Count = u32", "type Count = u64"),
                    (
                        "wrapping_add(count(1))",
                        "wrapping_add(u32::truncate(count(1)))",
                    ),
                ],
                Ok(15),
                Some(2),
            ),
            (&[("wrapping_mul(2)", "wrapping_mul(3)")], Ok(19), Some(1)),
            // An implementation's own member takes the place of the default.
            (
                &[("{ self.x } }", "{ self.x } fn double(&self) -> u32 { 9 } }")],
                Ok(16),
                Some(4),
            ),
            // Another implementation, then a call that finds it.
            (
                &[(
                    "impl Size for Shape",
                    "impl Size for Count { fn extent(&self) -> u32 { 7 } }\nimpl Size for Shape",
                )],
                Ok(16),
                Some(2),
            ),
            (&[("s.extent()", "count(1).extent()")], Ok(22), Some(1)),
            // A proof that rests on a definition whose user has the same text.
            (
                &[("{ n === 5u32 }\nlogic", "{ 5u32 === n }\nlogic")],
                Ok(22),
                Some(2),
            ),
            (
                &[("{ 5u32 === n }\nlogic", "{ n === 6u32 }\nlogic")],
                Err("P0312"),
                Some(2),
            ),
            (
                &[("{ n === 6u32 }\nlogic", "{ n === 5u32 }\nlogic")],
                Ok(22),
                Some(2),
            ),
            // A signature that shows what its callers cannot name, because of
            // the definition that it opens.
            (
                &[("{ n === 5u32 }\nlogic", "{ hidden(n) }\nlogic")],
                Err("P0250"),
                None,
            ),
            // The edit before had an error, and this one undoes it.
            (
                &[("{ hidden(n) }\nlogic", "{ n === 5u32 }\nlogic")],
                Ok(22),
                Some(0),
            ),
            (&[("alone(n: u32)", "alone(n: bool)")], Err("P0200"), None),
            (&[("{ self.x } fn", "{ self.x + } fn")], Err("P0010"), None),
            (&[("{ self.x + } fn", "{ self.y } fn")], Err("P0200"), None),
            (
                &[
                    ("{ self.y } fn", "{ self.x } fn"),
                    ("alone(n: bool)", "alone(n: u32)"),
                ],
                Ok(22),
                Some(0),
            ),
            // What a function promises, which its caller needs.
            (
                &[(
                    "five() -> (n: u32) gives(@(n === 5u32))",
                    "five() -> (n: u32)",
                )],
                Err("P0312"),
                Some(2),
            ),
            (
                &[(
                    "five() -> (n: u32) {",
                    "five() -> (n: u32) gives(@(n === 5u32)) {",
                )],
                Ok(22),
                Some(2),
            ),
        ],
    );
}

/// Generic code that is compiled once gets the layouts of the enums in its
/// signature from its callers (RFC 0212). An edit of a type reaches each layout
/// that holds it.
#[test]
fn chapter13_live_edits_of_types_reach_the_layouts_passed_to_generic_code() {
    const PROGRAM: &str = r#"
use foundation::mem::size_of;
#[derive(Copy)]
struct Inner { a: u32, b: bool }
#[derive(Copy)]
enum Pick<T> { Full(T), Empty }
#[derive(Copy)]
struct Kept<T> { x: Option<Pick<T>> }
fn size<T: ?Discard + ?Send>() -> u32 { u32::truncate(size_of<T>()) }
fn number<T>(x: &Pick<T>) -> u32 { match &*x { Pick::Full(_) => 1, Pick::Empty => 2 } }
fn wrap<T: Copy>(x: Pick<T>) -> Option<Pick<T>> { Some(x) }
fn keep<T: Copy>(x: Pick<T>) -> Kept<T> { Kept { x: wrap(x) } }
fn of<T: Copy>(x: Kept<T>) -> u32 { match x.x { Some(y) => number(&y), None => 9 } }
fn full() -> Pick<Inner> { Pick::Full(Inner { a: 7, b: true }) }
#[test] fn report() -> Result<(), u32> {
    let Some(x) = keep(full()).x else { return Err(0) };
    let n = of(keep(x)).wrapping_mul(10).wrapping_add(of(keep<Inner>(Pick::Empty)));
    Err(n.wrapping_mul(100).wrapping_add(size<Kept<Inner>>()))
}
"#;
    live_edits(
        PROGRAM,
        &[
            (&[][..], Ok(1208), None),
            // without spare values in the payload
            (
                &[("a: u32, b: bool", "a: u32, b: u32"), ("b: true", "b: 5")],
                Ok(1212),
                None,
            ),
            // more words for each layout of `Pick`
            (
                &[
                    ("Full(T), Empty }", "First(T, u64), Full(T), Empty }"),
                    (
                        "Pick::Empty => 2",
                        "Pick::Empty => 2, Pick::First(_, _) => 3",
                    ),
                ],
                Ok(1224),
                None,
            ),
            // other numbers for the same variants
            (
                &[(
                    "First(T, u64), Full(T), Empty }",
                    "Empty, Full(T), First(T, u64) }",
                )],
                Ok(1224),
                None,
            ),
            (
                &[("b: u32", "b: bool"), ("b: 5", "b: false")],
                Ok(1216),
                None,
            ),
            // a declared tag, so that nobody passes a layout of `Pick`
            (
                &[(
                    "#[derive(Copy)]\nenum Pick",
                    "#[derive(Copy)]\n#[repr(C, u8)]\nenum Pick",
                )],
                Ok(1232),
                None,
            ),
            (&[("#[repr(C, u8)]\n", "")], Ok(1216), None),
            (
                &[
                    ("Empty, Full(T), First(T, u64) }", "Full(T), Empty }"),
                    (", Pick::First(_, _) => 3", ""),
                ],
                Ok(1208),
                None,
            ),
        ],
    );
}

/// Every use of an implementation names it, also one far away through the
/// bounds of others: a function made for a type, a table and a struct that
/// holds a value of it.
#[test]
fn chapter13_live_edits_of_implementations_reach_their_uses() {
    let program = r#"
trait Named { fn id(&self) -> u32; }
trait Marked { fn mark(&self) -> u32; }
trait Weight: Named { fn weight(&self) -> u32 { self.id() } }
trait Holds { type In: Weight; fn inner(&self) -> Self::In; }
struct Small { v: u32 }
struct Boxed<T: Weight> { item: T }
impl Named for Small { fn id(&self) -> u32 { self.v } }
impl Marked for Small { fn mark(&self) -> u32 { 3 } }
impl Weight for Small {}
impl Holds for Small { type In = Small; fn inner(&self) -> Small { Small { v: self.v } } }
impl<T: Weight> Named for Boxed<T> { fn id(&self) -> u32 { self.item.id().wrapping_add(10) } }
impl<T: Weight> Marked for Boxed<T> { fn mark(&self) -> u32 { 2000 } }
impl<T: Weight> Weight for Boxed<T> {
    fn weight(&self) -> u32 { self.item.weight().wrapping_add(100) }
}
fn weigh<T: Weight>(t: &T) -> u32 { t.weight() }
fn deep<T: Holds>(t: &T) -> u32 { t.inner().weight() }
fn total() -> u32 {
    let b = Boxed { item: Small { v: 1 } };
    weigh(&b).wrapping_add(deep(&b.item)).wrapping_add(b.id())
}
#[test] fn report() -> Result<(), u32> { Err(total()) }
"#;
    let own = "impl Weight for Small { fn weight(&self) -> u32 { 5 } }";
    let simple = "impl Holds for Small { type In = Small; fn inner(&self) -> Small { Small { v: self.v } } }";
    let holds = "impl Holds for Small { type In = Boxed<Small>; fn inner(&self) -> Boxed<Small> { Boxed { item: Small { v: self.v } } } }";
    live_edits(
        program,
        &[
            (&[], Ok(113), None),
            // Its own member in place of the default.
            (&[("impl Weight for Small {}", own)], Ok(121), None),
            // Another associated type, whose layout is another one.
            (&[(simple, holds)], Ok(221), None),
            // The bounds lead to `Named` on another way.
            (
                &[("trait Weight: Named", "trait Weight: Marked + Named")],
                Ok(221),
                None,
            ),
            // It goes, and comes back as another one.
            (&[(holds, "// none")], Err("P0225"), None),
            (&[("// none", simple)], Ok(121), None),
            (&[(own, "impl Weight for Small {}")], Ok(113), None),
            // More bounds, so more evidence for the same function.
            (
                &[
                    (
                        "impl<T: Weight> Weight for Boxed<T>",
                        "impl<T: Weight + Marked> Weight for Boxed<T>",
                    ),
                    (
                        "struct Boxed<T: Weight>",
                        "struct Boxed<T: Weight + Marked>",
                    ),
                    ("impl<T: Weight> Named", "impl<T: Weight + Marked> Named"),
                    ("impl<T: Weight> Marked", "impl<T: Weight + Marked> Marked"),
                    (
                        "self.item.weight().wrapping_add(100)",
                        "self.item.weight().wrapping_add(self.item.mark())",
                    ),
                ],
                Ok(16),
                None,
            ),
            (&[("{ 3 }", "{ 4 }")], Ok(17), None),
        ],
    );
}

/// Results come first. Then the library is checked as others use it, and a
/// mistake there fails the command. What both versions have is reported once.
#[test]
fn test_results_come_before_errors_in_the_library_without_tests() {
    let steps = [
        ("7u32", "7u32", ["W0001", "finished"].as_slice()),
        ("7u32", "true", &["W0001", "finished", "P0200"]),
        ("true", "7u32", &["W0001", "P0200"]),
        ("true", "true", &["W0001", "P0200"]),
        ("7u32", "7u32", &["W0001", "finished"]),
    ];
    let exercise = |w: &Workspace, run: &mut dyn FnMut() -> (Vec<Value>, bool)| {
        for (tested, untested, expected) in steps {
            w.write(
                "src/lib.prvb",
                format!(
                    "use std::cmp::Ordering;
                     #[cfg(test)] fn value() -> u32 {{ {tested} }}
                     #[cfg(not(test))] fn value() -> u32 {{ {untested} }}
                     #[test] fn report() {{ let _ = value(); }}"
                ),
            );
            let (rows, success) = run();
            let shown = rows.iter().filter_map(|row| match row["event"].as_str() {
                None => row["code"].as_str(),
                event => event.filter(|e| *e == "finished"),
            });
            assert_eq!(shown.collect::<Vec<_>>(), expected, "{rows:?}");
            assert_eq!(success, !expected.contains(&"P0200"), "{rows:?}");
        }
    };
    let new = || {
        let w = Workspace::new();
        fs::create_dir(w.0.join("src")).unwrap();
        w.write("Proverb.toml", "[package]\nname = \"ordered\"\n");
        w
    };
    let w = new();
    exercise(&w, &mut || {
        let out = w.run(&["test", "--json"]);
        let rows = String::from_utf8(out.stdout).unwrap();
        let rows = rows.lines().map(|row| serde_json::from_str(row).unwrap());
        (rows.collect(), out.status.success())
    });
    let w = new();
    let (mut child, mut request) = live_session(w.command(&["test", "--session"]), w.0.join("log"));
    exercise(&w, &mut || {
        let (events, done) = request();
        (events, done["success"] == true)
    });
    drop(request);
    assert!(child.wait().unwrap().success());
}

/// A session can start from a program with errors. What it finds of the rest
/// is kept until the program is right, whatever is edited before that.
#[test]
fn chapter13_live_errors_keep_what_is_known_of_the_rest() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"wrong\"\n");
    let command = w.command(&["test", "--session", "--timings", "report"]);
    let (mut child, mut request) = live_session(command, w.0.join("stderr"));
    // How many declarations are checked, and the errors or the result.
    for (point, sum, other, visited, expected) in [
        ("x: u32", "p.x + true", "7", 6, Err(1)),
        // The error stays, beside another function's edit.
        ("x: u32", "p.x + true", "8", 2, Err(1)),
        ("x: u32", "p.x + true", "true", 2, Err(2)),
        // An edit of the type, then of what still has an error.
        ("x: u64", "p.x + true", "9", 4, Err(2)),
        ("x: u64", "u32::truncate(p.x)", "9", 4, Ok(12)),
        ("x: u64", "u32::truncate(p.x)", "10", 1, Ok(13)),
    ] {
        let source = format!(
            "struct Point {{ {point} }}
            fn sum(p: Point) -> u32 {{ {sum} }}
            fn other() -> u32 {{ {other} }}
            fn made() -> u32 {{ sum(Point {{ x: 3 }}) }}
            #[test] fn report() -> Result<(), u32> {{ Err(made().wrapping_add(other())) }}"
        );
        w.write("src/lib.prvb", &source);
        let (events, done) = request();
        let errors = events.iter().filter(|e| e["severity"] == "error").count();
        let code = events.iter().find(|e| e["event"] == "finished");
        match expected {
            Ok(code_expected) => assert_eq!(code.unwrap()["code"], code_expected, "{events:?}"),
            Err(count) => assert_eq!(errors, count, "{events:?}"),
        }
        let stages = done["stages"].as_array().unwrap();
        let checked = stages.iter().find(|s| s["stage"] == "resident-bodies");
        assert_eq!(checked.unwrap()["visited"], visited, "{source}");
    }
    drop(request);
    assert_eq!(child.wait().unwrap().code(), Some(1));
}

/// A call through a bound goes straight to the trait's default while no
/// implementation overrides it, and through the receiver's table otherwise.
#[test]
fn chapter13_live_calls_of_defaults_follow_overrides() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"defaults\"\n");
    let command = w.command(&["test", "--session", "--verify-incremental", "report"]);
    let (mut child, mut request) = live_session(command, w.0.join("stderr"));
    let plain = "s.sides().wrapping_mul(2)";
    // A shared body cannot make the table for `Held<S>`, so neither this
    // function nor the default that calls it can be shared.
    let specialized = "s.sides().wrapping_mul(count<Held<S>>())";
    for (measure, one, two, expected) in [
        (plain, "", "", 24),
        (plain, "", "fn twice(&self) -> u32 { 7 }", 27),
        (
            plain,
            "fn twice(&self) -> u32 { 5 }",
            "fn twice(&self) -> u32 { 7 }",
            57,
        ),
        (plain, "fn twice(&self) -> u32 { 5 }", "", 54),
        (specialized, "fn twice(&self) -> u32 { 5 }", "", 58),
        (specialized, "", "", 48),
        (plain, "", "", 24),
        (specialized, "", "", 48),
        (plain, "", "", 24),
        (plain, "fn special(&self) -> u32 { 1 }", "", 25),
        (plain, "", "", 24),
    ] {
        let source = format!(
            "trait Extra {{ fn extra(&self) -> u32; }}
            trait Shape {{
                fn sides(&self) -> u32;
                fn twice(&self) -> u32 {{ measure(&self) }}
                fn special(&self) -> u32 where Self: Extra {{ self.extra() }}
            }}
            trait Count {{ fn count() -> u32; }}
            struct Held<T: ?Discard> {{ shape: T }}
            impl<T: Shape + ?Discard> Count for Held<T> {{ fn count() -> u32 {{ 4 }} }}
            fn count<C: Count + ?Discard>() -> u32 {{ C::count() }}
            fn measure<S: Shape + ?Discard>(s: &S) -> u32 {{ {measure} }}
            struct One {{}}
            struct Two {{}}
            impl Extra for One {{ fn extra(&self) -> u32 {{ 0 }} }}
            impl Shape for One {{ fn sides(&self) -> u32 {{ 1 }} {one} }}
            impl Shape for Two {{ fn sides(&self) -> u32 {{ 2 }} {two} }}
            fn twice<S: Shape>(s: &S) -> u32 {{ s.twice() }}
            fn special<S: Shape>(s: &S) -> u32 where S: Extra {{ s.special() }}
            #[test] fn report() -> Result<(), u32> {{
                let (one, two) = (One {{}}, Two {{}});
                let both = twice(&one).wrapping_mul(10).wrapping_add(twice(&two));
                Err(both.wrapping_add(special(&one)))
            }}"
        );
        w.write("src/lib.prvb", &source);
        let (events, _) = request();
        let ran = events.iter().find(|e| e["event"] == "finished");
        let ran = ran.unwrap_or_else(|| panic!("{events:?}"));
        assert_eq!(ran["code"], expected, "{source}");
    }
    drop(request);
    assert_eq!(child.wait().unwrap().code(), Some(1));
}

/// All types that a generic implementation covers have one entry in their
/// tables for each of its functions that can be shared. An edit of such a
/// function can end that, and so can one of what it calls.
#[test]
fn chapter13_live_tables_follow_what_can_be_shared() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"tables\"\n");
    let command = w.command(&["test", "--session", "--verify-incremental", "report"]);
    let (mut child, mut request) = live_session(command, w.0.join("stderr"));
    let shared = "self.shape.sides().wrapping_add(1)";
    // A shared body cannot make the table for `Held<S>`.
    let specialized = "self.shape.sides().wrapping_add(count<Held<S>>())";
    let through = "self.shape.sides().wrapping_add(more<S>())";
    for (sides, more, head, expected) in [
        (shared, "1", "S: Shape", 67),
        (specialized, "1", "S: Shape", 145),
        (shared, "1", "S: Shape", 67),
        (through, "3", "S: Shape", 119),
        (through, "count<Held<S>>()", "S: Shape", 145),
        (through, "3", "S: Shape", 119),
        (through, "3", "S: Shape + Extra", 119),
        (shared, "3", "S: Extra + Shape", 67),
        (shared, "3", "S: Shape", 67),
    ] {
        let source = format!(
            "trait Extra {{ fn extra(&self) -> u32; }}
            trait Shape {{
                fn sides(&self) -> u32;
                fn twice(&self) -> u32 {{ self.sides().wrapping_mul(2) }}
                fn times<N: Extra>(&self, n: &N) -> u32 {{ self.sides().wrapping_mul(n.extra()) }}
            }}
            trait Count {{ fn count() -> u32; }}
            struct Held<T> {{ shape: T }}
            struct Pair<A, B> {{ a: A, b: B }}
            impl<T> Count for Held<T> {{ fn count() -> u32 {{ 4 }} }}
            fn count<C: Count>() -> u32 {{ C::count() }}
            fn more<S>() -> u32 {{ {more} }}
            struct One {{}}
            impl Extra for One {{ fn extra(&self) -> u32 {{ 3 }} }}
            impl Shape for One {{
                fn sides(&self) -> u32 {{ 1 }}
                fn twice(&self) -> u32 {{ 2 }}
            }}
            impl<{head}> Shape for Held<S> {{ fn sides(&self) -> u32 {{ {sides} }} }}
            impl<S: Extra> Extra for Held<S> {{ fn extra(&self) -> u32 {{ self.shape.extra() }} }}
            impl<A: Shape, B: Shape> Shape for Pair<A, B> {{
                fn sides(&self) -> u32 {{ self.a.sides().wrapping_add(self.b.sides()) }}
                fn times<N: Extra>(&self, n: &N) -> u32 {{
                    self.a.times(&n).wrapping_add(self.b.times(&n))
                }}
            }}
            fn all<S: Shape>(s: &S) -> u32 {{
                let n = One {{}};
                s.twice().wrapping_mul(5).wrapping_add(s.times(&n))
            }}
            #[test] fn report() -> Result<(), u32> {{
                let two = Held {{ shape: Held {{ shape: One {{}} }} }};
                let pair = Pair {{ a: One {{}}, b: Pair {{ a: two, b: One {{}} }} }};
                Err(all(&pair).wrapping_add(2))
            }}"
        );
        w.write("src/lib.prvb", &source);
        let (events, _) = request();
        let ran = events.iter().find(|e| e["event"] == "finished");
        let ran = ran.unwrap_or_else(|| panic!("{events:?}"));
        assert_eq!(ran["code"], expected, "{source}");
    }
    drop(request);
    assert_eq!(child.wait().unwrap().code(), Some(1));
}

#[test]
fn chapter13_live_relative_headers_follow_moved_diagnostics_and_repair() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"relative\"\n");
    let cmd = w.command(&["test", "--session", "--timings", "report"]);
    let (mut child, mut request) = live_session(cmd, w.0.join("stderr"));
    for (body, code) in [
        ("1u32", Some(1)),
        ("let n = 77u32; id(n)", Some(77)),
        ("id(true)", None),
        ("id(6u32)", Some(6)),
        ("let n = true; id(n)", None),
        ("id(66u32)", Some(66)),
        ("..", None),
        ("id(7u32)", Some(7)),
    ] {
        let text = format!(
            "fn leaf() -> u32 {{ {body} }}\nfn id(arg: u32) -> u32 {{ arg }}\n#[test] fn report() -> Result<(),u32> {{ Err(leaf()) }}"
        );
        w.write("src/lib.prvb", &text);
        let (events, _) = request();
        if let Some(code) = code {
            assert!(
                events
                    .iter()
                    .any(|e| e["event"] == "finished" && e["code"] == code),
                "{body} {events:?}"
            );
        } else {
            assert!(events.iter().all(|e| e["event"] != "finished"));
            if body == ".." {
                assert!(events.iter().any(|e| e["code"] == "P0111"), "{events:?}");
            } else {
                let at = text.find("arg: u32").unwrap() + 5;
                assert!(
                    events.iter().any(|e| e["code"] == "P0200"
                        && e["secondary"][0]["start"] == at
                        && e["secondary"][0]["end"] == at + 3),
                    "{body} {events:?}"
                );
            }
        }
    }
    drop(request);
    assert_eq!(child.wait().unwrap().code(), Some(1));
}

#[test]
fn chapter13_live_generic_method_reenters_its_impl_scope() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"generic\"\n");
    let cmd = w.command(&["test", "--session", "--timings", "report"]);
    let (mut child, mut request) = live_session(cmd, w.0.join("stderr"));
    for (i, body) in ["x", "Self::own(x)", "let y: T = x; y", "Self::bad(x)", "x"]
        .into_iter()
        .enumerate()
    {
        w.write(
            "src/lib.prvb",
            format!(
                "struct Wrap<T> {{ value: T }}
             impl<T> Wrap<T> {{
                 fn own(x: T) -> T {{ x }}
                 fn again(x: T) -> T {{ {body} }}
             }}
             #[test] fn report() -> Result<(),u32> {{ Err(Wrap::again(3u32)) }}
             {UNTESTED}"
            ),
        );
        let (events, done) = request();
        if i == 3 {
            assert!(events.iter().any(|e| e["code"] == "P0203"), "{events:?}");
            assert!(events.iter().all(|e| e["event"] != "finished"));
        } else {
            assert!(
                events
                    .iter()
                    .any(|e| e["event"] == "finished" && e["code"] == 3),
                "{events:?}"
            );
        }
        if matches!(i, 1 | 2) {
            let stages = done["stages"].as_array().unwrap();
            assert_eq!(revision_counts(stages, "typed-export"), [(3, 1), (2, 1)]);
            assert_eq!(revision_counts(stages, "checked-body"), [(3, 1), (2, 1)]);
        }
    }
    drop(request);
    assert_eq!(child.wait().unwrap().code(), Some(1));
}

#[test]
fn chapter13_live_methods_and_functions_share_mixed_module_revisions() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"mixed\"\n");
    w.write(
        "src/lib.prvb",
        format!(
            "mod math;\n{UNTESTED}\n#[test] fn report() -> Result<(),u32> {{ Err(self::math::answer()) }}"
        ),
    );
    let cmd = w.command(&["test", "--session", "--timings", "report"]);
    let (mut child, mut request) = live_session(cmd, w.0.join("stderr"));
    let source = |read: &str, other: &str, id: &str| {
        format!(
            "#[derive(Copy)] struct Number {{ value: u32 }}
         impl Number {{
             fn read(&self) -> u32 {{ {read} }}
             fn other(&self) -> u32 {{ {other} }}
         }}
         fn id(x: u32) -> u32 {{ {id} }}
         enum Shade {{ Light, Dark }}
         pub fn answer() -> u32 {{ let n = Number {{ value: 3u32 }}; n.other() }}"
        )
    };
    let branch = "if true { 123u32 } else { x }";
    for (i, (read, other, id, expected)) in [
        ("self.value", "self.read()", "x", 3),
        ("let y = self.value; id(y)", "self.read()", "x", 3),
        ("let y = self.value; id(y)", "self.read()", branch, 123),
        ("let y = self.value; id(y)", "9u32", branch, 9),
        ("let y = self.value; id(y)", "self.read()", branch, 123),
        ("5u32", "self.read()", branch, 5),
        ("55u32", "self.read()", branch, 55),
    ]
    .into_iter()
    .enumerate()
    {
        w.write("src/math.prvb", source(read, other, id));
        let (events, done) = request();
        assert!(
            events
                .iter()
                .any(|e| e["event"] == "finished" && e["code"] == expected),
            "{events:?}"
        );
        if i > 0 {
            let stages = done["stages"].as_array().unwrap();
            assert_eq!(revision_counts(stages, "resolved-environment"), [(1, 0); 2]);
            assert_eq!(revision_counts(stages, "typed-export"), [(5, 1), (4, 1)]);
            assert_eq!(revision_counts(stages, "elaborated-decl"), [(8, 1), (7, 1)]);
            assert_eq!(revision_counts(stages, "checked-body"), [(5, 1), (4, 1)]);
            assert_single_body_per_target(stages);
        }
    }
    let bad = source("55u32", "self.missing", branch);
    w.write("src/math.prvb", &bad);
    let (events, done) = request();
    assert_eq!(done["success"], false);
    assert!(
        events
            .iter()
            .any(|e| e["code"] == "P0203" && e["primary"]["start"] == bad.find("missing").unwrap()),
        "{events:?}"
    );
    w.write(
        "src/math.prvb",
        source("id(self.value)", "self.read()", "x"),
    );
    let (events, _) = request();
    assert!(
        events
            .iter()
            .any(|e| e["event"] == "finished" && e["code"] == 3),
        "{events:?}"
    );
    // A warning in the moved free function must be reported at its new parameter.
    let warning = source("id(self.value)", "self.read()", "7u32");
    w.write("src/math.prvb", &warning);
    let (events, _) = request();
    assert!(
        events
            .iter()
            .any(|e| e["code"] == "W0002"
                && e["primary"]["start"] == warning.find("x: u32").unwrap()),
        "{events:?}"
    );
    assert!(
        events
            .iter()
            .any(|e| e["event"] == "finished" && e["code"] == 7),
        "{events:?}"
    );
    // A field rename keeps the environment, and reaches the uses of the field.
    w.write(
        "src/math.prvb",
        source("self.value", "self.read()", "x").replace("value:", "renamed:"),
    );
    let (events, done) = request();
    assert!(events.iter().any(|e| e["code"] == "P0203"), "{events:?}");
    assert_eq!(
        revision_counts(done["stages"].as_array().unwrap(), "resolved-environment")[0],
        (1, 0)
    );
    drop(request);
    assert_eq!(child.wait().unwrap().code(), Some(1));
}

#[test]
fn chapter13_live_root_edit_preserves_external_modules_and_rechecks_moved_bindings() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"root_edit\"\n");
    let cmd = w.command(&["test", "--session", "--timings", "report"]);
    let (mut child, mut request) = live_session(cmd, w.0.join("stderr"));
    let mut run = |before: bool, arg: &str, helper: &str, code: u64| {
        let item = format!("fn pick() -> u32 {{ self::math::answer({arg}) }}");
        let source = if before {
            format!("mod math;\n{item}")
        } else {
            format!("{item}\nmod math;")
        };
        w.write(
            "src/lib.prvb",
            format!(
                "{source}\n#[test] fn report() -> Result<(),u32> {{ Err(pick()) }}\n{UNTESTED}"
            ),
        );
        w.write(
            "src/math.prvb",
            format!("pub fn answer(x: u32) -> u32 {{ {helper} }}"),
        );
        let (events, done) = request();
        assert!(
            events
                .iter()
                .any(|e| e["event"] == "finished" && e["code"] == code),
            "{events:?}"
        );
        done
    };
    run(true, "1u32", "x", 1);
    let edited = run(true, "if true { 2u32 } else { 0u32 }", "x", 2);
    let stages = edited["stages"].as_array().unwrap();
    assert!(!stages.iter().any(|s| s["stage"] == "checked-components"));
    assert_single_body_per_target(stages);
    let resolved = |done: &serde_json::Value| {
        revision_counts(done["stages"].as_array().unwrap(), "resolved-environment")
    };
    run(true, "3u32", "9u32", 9);
    // The module is declared after the function now, and then moves with it.
    assert_eq!(resolved(&run(false, "4u32", "x", 4)), [(1, 0); 2]);
    assert_eq!(resolved(&run(false, "55u32", "x", 55)), [(1, 0); 2]);
    drop(request);
    assert_eq!(child.wait().unwrap().code(), Some(1));
}

#[test]
fn chapter13_live_body_splices_survive_module_discovery() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"separate\"\n");
    w.write(
        "src/lib.prvb",
        format!(
            "mod math;\n{UNTESTED}\n#[test] fn report() -> Result<(),u32> {{ Err(self::math::answer(3u32)) }}"
        ),
    );
    let cmd = w.command(&["test", "--session", "--timings", "report"]);
    let (mut child, mut request) = live_session(cmd, w.0.join("stderr"));
    for (i, (body, expected)) in [
        ("id(x)", 3),
        ("let y = id(x); if true { 9u32 } else { y }", 9),
        ("id(x)", 3),
    ]
    .into_iter()
    .enumerate()
    {
        w.write(
            "src/math.prvb",
            format!("pub fn answer(x: u32) -> u32 {{ {body} }}\nfn id(y: u32) -> u32 {{ y }}"),
        );
        let (events, done) = request();
        assert!(
            events
                .iter()
                .any(|e| e["event"] == "finished" && e["code"] == expected),
            "{events:?}"
        );
        if i > 0 {
            let stages = done["stages"].as_array().unwrap();
            assert_eq!(revision_counts(stages, "resolved-environment"), [(1, 0); 2]);
            assert_eq!(revision_counts(stages, "typed-export"), [(3, 1), (2, 1)]);
            assert_single_body_per_target(stages);
        }
    }
    drop(request);
    assert_eq!(child.wait().unwrap().code(), Some(1));
}

#[test]
fn chapter13_live_structural_edits_rebind_calls_and_recheck_obligations() {
    for verify in [false, true] {
        let w = Workspace::new();
        fs::create_dir(w.0.join("src")).unwrap();
        w.write("Proverb.toml", "[package]\nname = \"body\"\n");
        let mut args = vec!["test", "--session", "--timings"];
        if verify {
            args.push("--verify-incremental");
        }
        args.push("report");
        let command = w.command(&args);
        let (mut child, mut request) = live_session(command, w.0.join("stderr"));
        for (i, (body, code)) in [
            ("one(1u32)", Some(1)),
            ("let x = 4u32; if true { two(x) } else { 0u32 }", Some(2)),
            ("one(3u32)", Some(3)),
            ("guard(4u32, false)", None),
            ("guard(5u32, true)", Some(5)),
            ("let gone = 6u32; missing(gone)", None),
            ("let x = 7u32; one(x)", Some(7)),
            ("one(false)", None),
            ("two(9u32)", Some(2)),
        ]
        .into_iter()
        .enumerate()
        {
            w.write(
                "src/lib.prvb",
                format!(
                    "fn edit() -> u32 {{ {body} }}
                 fn one(x: u32) -> u32 {{ x }}
                 fn two(_x: u32) -> u32 {{ 2u32 }}
                 fn guard(x: u32, ok: bool) -> u32 needs(@(ok === true)) {{ x }}
                 fn caller() -> u32 {{ edit() }}
                 #[test] fn report() -> Result<(),u32> {{ Err(caller()) }}
                 {UNTESTED}"
                ),
            );
            let (events, done) = request();
            let runs: Vec<_> = events.iter().filter(|e| e["event"] == "finished").collect();
            if let Some(value) = code {
                assert_eq!(runs.len(), 1, "{i} {events:?}");
                assert_eq!(runs[0]["code"], value);
                if !verify && matches!(i, 1 | 2) {
                    let stages = done["stages"].as_array().unwrap();
                    assert_eq!(revision_counts(stages, "resolved-environment"), [(1, 0); 2]);
                    assert_eq!(revision_counts(stages, "typed-export"), [(6, 1), (5, 1)]);
                    assert_eq!(revision_counts(stages, "checked-body"), [(6, 1), (5, 1)]);
                }
            } else {
                assert!(runs.is_empty(), "{events:?}");
                assert!(
                    events
                        .iter()
                        .any(|e| e["code"].as_str().is_some_and(|s| s.starts_with('P'))),
                    "{i} {events:?}"
                );
                if i == 3 {
                    assert!(events.iter().any(|e| e["code"] == "P0312"), "{events:?}");
                }
            }
        }
        drop(request);
        assert_eq!(child.wait().unwrap().code(), Some(1));
    }
}

#[test]
fn chapter13_live_worker_checks_edited_callers_against_current_contracts() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"stream\"\n");
    let command = w.command(&[
        "test",
        "--session",
        "--verify-incremental",
        "--timings",
        "-j",
        "1",
        "report",
    ]);
    let (mut child, mut request) = live_session(command, w.0.join("stderr"));
    for code in 11..=15 {
        let need = code != 13;
        w.write(
            "src/lib.prvb",
            format!(
                "fn edit() -> u32 {{ relay({code}u32, true) }}
             fn relay(n: u32, x: bool) -> u32 needs(@(x === {need})) {{ n }}
             #[test] fn report() -> Result<(),u32> {{ Err(edit()) }}"
            ),
        );
        let (events, done) = request();
        let reports: Vec<_> = events.iter().filter(|e| e["event"] == "finished").collect();
        if need {
            assert_eq!(reports.len(), 1, "{events:?}");
            assert_eq!(reports[0]["code"], code);
        } else {
            assert!(reports.is_empty(), "{events:?}");
            assert!(events.iter().any(|e| e["code"] == "P0312"), "{events:?}");
        }
        let fresh: Vec<_> = done["stages"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|s| s["stage"] == "elaboration-ready")
            .map(|s| s["fresh"].as_u64().unwrap())
            .collect();
        match code {
            11 => assert_eq!(fresh, [0, 0]),
            12 | 15 => assert_eq!(fresh, [1, 1], "edit {code}"),
            13 => assert_eq!(fresh, [0]),
            _ => {}
        }
    }
    drop(request);
    assert_eq!(child.wait().unwrap().code(), Some(1));
}

#[test]
fn chapter13_live_growth_checks_unreachable_generic_body_edits() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"growth\"\n");
    let command = w.command(&[
        "test",
        "--session",
        "--verify-incremental",
        "--timings",
        "report",
    ]);
    let (mut child, mut request) = live_session(command, w.0.join("stderr"));
    // The program without its tests, then with them. Each keeps its own
    // instances, and an error leaves nothing to keep.
    for (arg, code, expected) in [
        ("x", 1, Some([false, false])),
        ("x", 2, Some([true, true])),
        ("Wrap { v: x }", 3, None),
        ("x", 4, Some([false, true])),
    ] {
        w.write(
            "src/lib.prvb",
            format!(
                "struct Wrap<T> {{ v: T }}
             fn deep<T>(again: bool, x: T) -> u32 {{
                 if again {{ deep(again, {arg}) }} else {{ 0 }}
             }}
             #[test] fn report() -> Result<(),u32> {{ Err({code}u32) }}"
            ),
        );
        let (events, done) = request();
        let stages = done["stages"].as_array().unwrap();
        let counts = instances_kept(stages);
        let reports: Vec<_> = events.iter().filter(|e| e["event"] == "finished").collect();
        if let Some(expected) = expected {
            assert_eq!(reports.len(), 1, "{events:?}");
            assert_eq!(reports[0]["code"], code);
            assert_eq!(counts, expected);
            assert_eq!(
                stages
                    .iter()
                    .filter(|s| s["stage"] == "verify-growth")
                    .count(),
                expected.iter().filter(|kept| **kept).count()
            );
        } else {
            assert!(reports.is_empty(), "{events:?}");
            assert!(events.iter().any(|e| e["code"] == "P0237"), "{events:?}");
            assert_eq!(counts, [false]);
        }
    }
    drop(request);
    assert_eq!(child.wait().unwrap().code(), Some(1));
}

#[test]
fn chapter13_live_growth_tracks_the_callback_but_ignores_literal_edits() {
    for jitter in [false, true].into_iter().filter(|j| !j || cfg!(jit)) {
        let w = Workspace::new();
        fs::create_dir(w.0.join("src")).unwrap();
        w.write("Proverb.toml", "[package]\nname = \"callbacks\"\n");
        let mut args = vec!["test", "--session", "--verify-incremental", "--timings"];
        args.push(if jitter { "--jit" } else { "--aot" });
        args.push("report");
        let command = w.command(&args);
        let (mut child, mut request) = live_session(command, w.0.join("stderr"));
        // Keep the accessor and its type arguments fixed across the
        // bad edit. Only the callback introduces the growing cycle.
        for (ty, callback, code, expected) in [
            ("T", "deep", 41, Some([false, false])),
            ("T", "deep", 42, Some([true, true])),
            ("Wrap<T>", "other", 43, Some([false, false])),
            ("Wrap<T>", "deep", 43, None),
            ("Wrap<T>", "other", 44, Some([false, true])),
        ] {
            w.write(
                "src/lib.prvb",
                format!(
                    "struct Wrap<T> {{ v: T }}
                     fn pick<U>(x: &u32, _f: fn(U) -> u32) -> &u32 {{ x }}
                     fn other<T>(_value: T) -> u32 {{ 0u32 }}
                     fn deep<T>(_value: T) -> u32 {{
                         let n = {code}u32;
                         let held = &pick<{ty}>(&n, {callback});
                         held
                     }}
                     #[test] fn report() -> Result<(),u32> {{ Err(deep(true)) }}"
                ),
            );
            let (events, done) = request();
            let stages = done["stages"].as_array().unwrap();
            let counts = instances_kept(stages);
            let reports: Vec<_> = events.iter().filter(|e| e["event"] == "finished").collect();
            if let Some(expected) = expected {
                assert_eq!(reports.len(), 1, "{events:?}");
                assert_eq!(reports[0]["code"], code);
                assert_eq!(counts, expected);
            } else {
                assert!(reports.is_empty(), "{events:?}");
                assert!(events.iter().any(|e| e["code"] == "P0237"), "{events:?}");
                assert_eq!(counts, [false]);
            }
        }
        drop(request);
        assert_eq!(child.wait().unwrap().code(), Some(1));
    }
}

/// Expansion writes new trees for a package with callback literals. Only a
/// target whose own files changed may expand again: the others keep their
/// trees, so resolution recognizes them.
#[test]
fn chapter13_live_callbacks_expand_only_in_edited_targets() {
    let w = Workspace::new();
    for dir in ["src", "tests"] {
        fs::create_dir(w.0.join(dir)).unwrap();
    }
    w.write("Proverb.toml", "[package]\nname = \"callbacks\"\n");
    w.write("src/lib.prvb", "pub fn base() -> u32 { 40u32 }");
    let target = |name: &str, body: &str, result: u32| {
        w.write(
            &format!("tests/{name}.prvb"),
            format!(
                "#[test] fn {name}() -> Result<(), u32> {{
                     let k = callbacks::base();
                     let f = [k] |x| {body};
                     if f(1u32) == {result}u32 {{ Ok(()) }} else {{ Err(f(1u32)) }}
                 }}"
            ),
        );
    };
    let args = ["test", "--session", "--verify-incremental", "--timings"];
    let command = w.command(&args);
    let (mut child, mut request) = live_session(command, w.0.join("stderr"));
    target("first", "x.wrapping_add(k)", 41);
    let (kept, new, edited) = ((1, 0), (0, 1), (1, 1));
    let mut last = "";
    for (body, result, success, expansions) in [
        ("x.wrapping_add(k)", 41, true, [new, new]),
        ("x.wrapping_add(k)", 41, true, [kept, kept]),
        ("x.wrapping_mul(k)", 40, true, [kept, edited]),
        ("x.missing(k)", 40, false, [kept, edited]),
        // back to the last expansion that was complete
        ("x.wrapping_mul(k)", 40, true, [kept, kept]),
        ("x.wrapping_mul(k)", 40, true, [kept, kept]),
        ("x.wrapping_mul(k)", 41, false, [kept, edited]),
    ] {
        target("second", body, result);
        let (events, done) = request();
        let stages = done["stages"].as_array().unwrap();
        assert_eq!(done["success"], success, "{body}: {events:?}");
        assert_eq!(
            revision_counts(stages, "callback-expansion"),
            expansions,
            "{body}"
        );
        // The same source as in the request before.
        if std::mem::replace(&mut last, body) == body {
            let resolved = revision_counts(stages, "resolved-environment");
            assert!(
                resolved.iter().all(|&count| count == kept),
                "{body} {result}: {resolved:?}"
            );
        }
    }
    drop(request);
    child.wait().unwrap();
}

/// An edit in a function that expansion ignores keeps every expansion, in
/// the root and in a module file, before and after the callbacks. An edit
/// that could change one expands again. A debug build repeats each expansion
/// that was kept and compares it; `--verify-incremental` would keep none here,
/// since it reads every file afresh.
#[test]
fn chapter13_live_callbacks_follow_edits_in_other_functions() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"followed\"\n");
    let file = |head: &str, edited: &str| {
        format!(
            "{head}
             fn before(n: u32) -> u32 {{ let f = [n] |x| x.wrapping_add(n); f(1u32) }}
             fn apply(f: |u32| -> u32) -> u32 {{ f(2u32) }}
             pub fn edited(n: u32) -> u32 {{ {edited} }}
             pub fn after(n: u32) -> u32 {{ apply([n] |x| x.wrapping_mul(n)).wrapping_add(before(n)) }}
             #[test] fn holds() -> Result<(), u32> {{
                 let k = after(3u32);
                 let f = [k] |x| x.wrapping_add(k);
                 if f(edited(1u32)) == 17u32 {{ Ok(()) }} else {{ Err(f(edited(1u32))) }}
             }}"
        )
    };
    let args = ["test", "--session", "--timings"];
    let command = w.command(&args);
    let (mut child, mut request) = live_session(command, w.0.join("stderr"));
    let (kept, own) = ((1, 0), (1, 1));
    let same = "n.wrapping_add(6u32)";
    w.write("src/lib.prvb", file("mod inner;", same));
    w.write("src/inner.prvb", file("", same));
    let (events, done) = request();
    assert_eq!(done["success"], true, "{events:?}");
    for name in ["src/lib.prvb", "src/inner.prvb"] {
        let head = if name == "src/lib.prvb" {
            "mod inner;"
        } else {
            ""
        };
        for (body, success, expansions) in [
            // one token, of the same length and of another
            ("n.wrapping_add(5u32)", false, kept),
            ("n.wrapping_add(1006u32)", false, kept),
            ("n.wrapping_add(6u32)", true, kept),
            // a longer body, a shorter one, and one that is not valid
            (
                "let m = n.wrapping_add(4u32); m.wrapping_add(2u32)",
                true,
                kept,
            ),
            ("7u32", true, kept),
            ("n.missing(6u32)", false, kept),
            ("let m = 7u32; m", true, kept),
            // a callback, then a call that takes one, then neither
            ("let g = [n] |x| x.wrapping_add(n); g(6u32)", true, own),
            ("let g = [n] |x| x.wrapping_add(n); g(5u32)", false, own),
            ("n.wrapping_add(6u32)", true, kept),
            (
                "apply([n] |x| x.wrapping_add(n)).wrapping_add(4u32)",
                true,
                own,
            ),
            ("n.wrapping_add(6u32)", true, kept),
            ("n.wrapping_add(5u32)", false, kept),
            ("n.wrapping_add(6u32)", true, kept),
        ] {
            w.write(name, file(head, body));
            let (events, done) = request();
            let stages = done["stages"].as_array().unwrap();
            assert_eq!(done["success"], success, "{name}: {body}: {events:?}");
            let counts = revision_counts(stages, "callback-expansion");
            assert_eq!(counts, [expansions], "{name}: {body}");
        }
    }
    drop(request);
    child.wait().unwrap();
}

/// Declarations come, go and move around functions with callbacks. Only a
/// function that changed is expanded again, and only if it has a callback.
/// A debug build repeats each expansion that was kept and compares it.
#[test]
fn chapter13_live_callbacks_follow_edits_of_declarations() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"declared\"\n");
    // Pieces of one file. An edit replaces some of them for one request.
    let pieces = [
        ("head", ""),
        ("untested", UNTESTED),
        (
            "nested",
            "fn nested(n: u32) -> u32 {
                 let f = [n] |x| { let g = [x] |y| y.wrapping_add(x); g(n).wrapping_add(1u32) };
                 f(1u32)
             }",
        ),
        ("apply", "fn apply(f: |u32| -> u32) -> u32 { f(2u32) }"),
        ("struct", "struct Held { n: u32 }"),
        (
            "inherent",
            "impl Held {
                 fn first(&self) -> u32 { let n = self.n; let f = [n] |x| x.wrapping_mul(n); f(2u32) }
                 fn second(&self) -> u32 { self.n }
             }",
        ),
        ("trait", "trait Shown { fn shown(&self) -> u32; }"),
        (
            "interface",
            "impl Shown for Held {
                 fn shown(&self) -> u32 { let n = self.n; let f = [n] |x| x.wrapping_add(n); f(4u32) }
             }",
        ),
        ("plain", "fn plain(n: u32) -> u32 { n.wrapping_add(1u32) }"),
        ("user", "fn user(n: u32) -> u32 { apply([n] |x| x.wrapping_mul(n)) }"),
        // expanded together with a function of the library
        (
            "lent",
            "fn lent(limit: u32) -> Option<u32> {
                 if (0u32..9u32).any([& limit] |x| x > limit) { Some(limit) } else { None }
             }",
        ),
        (
            "test",
            "#[test] fn total() -> Result<(), u32> {
                 let held = Held { n: 3u32 };
                 let k = nested(1u32).wrapping_add(user(5u32)).wrapping_add(plain(1u32));
                 let f = [k] |x| x.wrapping_add(k);
                 Err(f(held.first().wrapping_add(held.second()).wrapping_add(held.shown())))
             }",
        ),
        ("tail", ""),
    ];
    let file = |edits: &[(&str, &str)]| {
        let mut out = String::new();
        for (name, text) in pieces {
            let edit = edits.iter().find(|(edited, _)| *edited == name);
            out.push_str(edit.map_or(text, |(_, text)| text));
            out.push('\n');
        }
        out
    };
    let base = 3 + 10 + 2 + 6 + 3 + 7;
    let args = ["test", "--session", "--timings", "total"];
    let command = w.command(&args);
    let (mut child, mut request) = live_session(command, w.0.join("stderr"));
    // of the tests, and of the library without them
    let (kept, new, own) = ([(1, 0); 2], [(0, 1); 2], [(1, 1); 2]);
    w.write("src/lib.prvb", file(&[]));
    request();
    let plain_twice = "fn plain(n: u32, m: u32) -> u32 { n.wrapping_add(m) }";
    type Step<'a> = (&'a [(&'a str, &'a str)], u32, [(u64, u64); 2]);
    let steps: &[Step<'_>] = &[
        (&[("tail", "// only a comment")], base, kept),
        (&[("head", "// a comment that moves every line\n\n")], base, kept),
        // functions without a callback, before and after the others
        (&[("head", "fn early() -> u32 { 1u32 }")], base, kept),
        (
            &[
                ("head", "fn early() -> u32 { 1u32 }"),
                ("tail", "fn late() -> u32 { early() }"),
            ],
            base,
            kept,
        ),
        (&[], base, kept),
        // one with a callback comes, changes and goes again
        (
            &[("tail", "fn late(n: u32) -> u32 { let f = [n] |x| x.wrapping_add(n); f(1u32) }")],
            base,
            own,
        ),
        (
            &[("tail", "fn late(n: u32) -> u32 { let f = [n] |x| x.wrapping_mul(n); f(1u32) }")],
            base,
            own,
        ),
        (&[], base, kept),
        // callbacks of a free function and of both kinds of method
        (
            &[("nested", "fn nested(n: u32) -> u32 { let f = [n] |x| x.wrapping_add(n); f(1u32) }")],
            base - 1,
            own,
        ),
        (&[], base, own),
        (
            &[(
                "inherent",
                "impl Held {
                     fn zeroth(&self) -> u32 { 0u32 }
                     fn first(&self) -> u32 { let n = self.n; let f = [n] |x| x.wrapping_mul(n); f(3u32) }
                     fn second(&self) -> u32 { self.n.wrapping_add(self.zeroth()) }
                 }",
            )],
            base + 3,
            own,
        ),
        (&[], base, own),
        (
            &[(
                "interface",
                "impl Shown for Held {
                     fn shown(&self) -> u32 { let n = self.n; let f = [n] |x| x.wrapping_add(n); f(5u32) }
                 }",
            )],
            base + 1,
            own,
        ),
        (&[], base, own),
        // two that call the same function of the library
        (
            &[("tail", "fn late() -> bool { (0u32..9u32).any(|x| x == 4u32) }")],
            base,
            own,
        ),
        (
            &[("tail", "fn late() -> bool { (0u32..9u32).any(|x| x != 4u32) }")],
            base,
            own,
        ),
        (&[], base, kept),
        // a signature, with the caller that has to follow it
        (
            &[
                ("plain", plain_twice),
                (
                    "test",
                    "#[test] fn total() -> Result<(), u32> { Err(plain(1u32, 1u32)) }",
                ),
            ],
            2,
            kept,
        ),
        (&[], base, [(1, 1), (1, 0)]),
        // other declarations that nothing with a callback names
        (
            &[(
                "tail",
                "use std::option::Option as Maybe; struct Late { n: Maybe<u32> } const LATE: u32 = 1u32;",
            )],
            base,
            kept,
        ),
        (&[], base, kept),
        // another name of the function that takes a callback
        (&[("tail", "use self::apply as given;")], base, kept),
        (&[], base, kept),
        // another test, in front of the one that writes a callback
        (&[("head", "#[test] fn totally() {}")], base, kept),
        (&[], base, kept),
        // Functions change places. The one that is in front now is as if
        // written anew: `user`, which writes a callback, then `plain`, which
        // the test calls.
        (
            &[
                ("plain", "fn user(n: u32) -> u32 { apply([n] |x| x.wrapping_mul(n)) }"),
                ("user", "fn plain(n: u32) -> u32 { n.wrapping_add(1u32) }"),
            ],
            base,
            own,
        ),
        (&[], base, [(1, 1), (1, 0)]),
        // the body of what takes a callback, then its signature with the
        // caller, and a type
        (
            &[("apply", "fn apply(f: |u32| -> u32) -> u32 { f(3u32) }")],
            base + 5,
            own,
        ),
        (&[], base, own),
        (
            &[
                ("apply", "fn apply(f: |u32, u32| -> u32) -> u32 { f(2u32, 1u32) }"),
                (
                    "user",
                    "fn user(n: u32) -> u32 { apply([n] |x, y| x.wrapping_mul(n).wrapping_add(y)) }",
                ),
            ],
            base + 1,
            new,
        ),
        (&[], base, new),
        (&[("struct", "#[derive(Copy)] struct Held { n: u32 }")], base, own),
    ];
    for (edits, code, expansions) in steps {
        w.write("src/lib.prvb", file(edits));
        let (events, done) = request();
        let total = |e: &&Value| e["event"] == "finished" && e["code"] == *code;
        assert!(events.iter().any(|e| total(&e)), "{edits:?}: {events:?}");
        let stages = done["stages"].as_array().unwrap();
        let counts = revision_counts(stages, "callback-expansion");
        assert_eq!(counts, *expansions, "{edits:?}");
    }
    drop(request);
    child.wait().unwrap();
}

/// A mistake in a closure is shown where the file has it after every edit,
/// also when the edit keeps the expansion, or changes only white space that
/// the expanded text does not have.
#[test]
fn chapter13_live_callbacks_report_the_places_of_the_edited_file() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"places\"\n");
    let file = |edited: &str, closure: &str| {
        format!(
            "fn edited(n: u32) -> u32 {{ {edited} }}
             fn apply(f: |u32| -> u32) -> u32 {{ f(2u32) }}
             fn wrong(n: u32) -> u32 {{
                 let f = [n] |x: u32| x.wrapping_add(n);
                 {closure}
             }}
             fn last() -> u32 {{ let _n = edited(wrong(1u32)); 'l' }}"
        )
    };
    let args = ["test", "--session", "--timings"];
    let (mut child, mut request) = live_session(w.command(&args), w.0.join("stderr"));
    let (kept, new, own) = ((1, 0), (0, 1), (1, 1));
    let closure = "apply([n, f] |x| { let _x = x; f(n) == 2u32 })";
    let spaced = "apply([n, f] |x| {\n\n let _x = x;   f(n) == 2u32 })";
    for (edited, closure, expansions) in [
        ("n", closure, new),
        ("n.wrapping_add(1u32)", closure, kept),
        ("let m = n;\n\n m", closure, kept),
        ("let m = n;\n\n m", spaced, own),
        ("n", spaced, kept),
        ("n", closure, own),
    ] {
        let text = file(edited, closure);
        w.write("src/lib.prvb", &text);
        let (events, done) = request();
        assert_eq!(done["success"], false);
        let stages = done["stages"].as_array().unwrap();
        let counts = revision_counts(stages, "callback-expansion");
        assert_eq!(counts, [expansions], "{edited}: {closure}");
        let places: Vec<_> = (events.iter())
            .filter_map(|e| e["primary"].as_object())
            .map(|at| {
                let [start, end] = ["start", "end"].map(|k| at[k].as_u64().unwrap() as usize);
                (&text[start..end], start)
            })
            .collect();
        let at = |part| (part, text.find(part).unwrap());
        assert_eq!(places, [at("f(n) == 2u32"), at("'l'")], "{events:?}");
    }
    drop(request);
    child.wait().unwrap();
}

/// A function that is added, removed, renamed or moved leaves the results
/// of every other one, unless it calls one of those.
#[test]
fn chapter13_live_function_lists_keep_other_results() {
    let source = |head: &str, middle: &str, tail: &str| {
        format!(
            "{head}
             fn one(x: u32) -> u32 {{ x }}
             fn caller() -> u32 {{ one(1u32) }}
             {middle}
             fn pair<T: Copy>(x: T) -> T {{ x }}
             fn last() -> u32 {{ pair(caller()).wrapping_add(pair(one(1u32))) }}
             {tail}
             #[test] fn report() -> Result<(), u32> {{ Err(last()) }}
             {UNTESTED}"
        )
    };
    let new = "fn new() -> u32 { one(5u32).wrapping_add(5u32) }";
    let test = "#[test] fn more() -> Result<(), u32> { Err(caller()) }";
    for verify in [false, true] {
        let w = Workspace::new();
        fs::create_dir(w.0.join("src")).unwrap();
        w.write("Proverb.toml", "[package]\nname = \"listed\"\n");
        let mut args = vec!["test", "--session", "--timings"];
        if verify {
            args.push("--verify-incremental");
        }
        let command = w.command(&args);
        let (mut child, mut request) = live_session(command, w.0.join("stderr"));
        let mut failed = false;
        // What is checked again, with the tests and without them: what
        // stands in the edited source, and what calls a moved function.
        for (step, (text, codes, checked)) in [
            (source("", "", ""), Some(vec![2]), None),
            (source(new, "", ""), Some(vec![2]), Some([1, 1])),
            (source("", "", ""), Some(vec![2]), Some([0, 0])),
            (source("", new, ""), Some(vec![2]), Some([1, 1])),
            // moved in the source only
            (source("", "", new), Some(vec![2]), Some([0, 0])),
            (
                source("", "", &new.replace("new", "newer")),
                Some(vec![2]),
                Some([1, 1]),
            ),
            // a test and the function that reports it
            (source("", "", test), Some(vec![1, 2]), Some([2, 0])),
            (source("", "", &new.replace("one", "missing")), None, None),
            (source("", "", new), Some(vec![2]), Some([1, 1])),
            // a generic function, and one that a lookup by name can meet
            (
                source("fn two<T>(_x: T) -> u32 { 2u32 }", "", ""),
                Some(vec![2]),
                Some([1, 1]),
            ),
            (source("", "", ""), Some(vec![2]), Some([0, 0])),
        ]
        .into_iter()
        .enumerate()
        {
            w.write("src/lib.prvb", text);
            let (events, done) = request();
            let mut results: Vec<_> = events
                .iter()
                .filter(|e| e["event"] == "finished")
                .map(|e| e["code"].as_u64().unwrap())
                .collect();
            results.sort();
            assert_eq!(
                results,
                codes.clone().unwrap_or_default(),
                "{step}: {events:?}"
            );
            if let Some(expected) = checked {
                let stages = done["stages"].as_array().unwrap();
                let fresh = |stage| -> Vec<_> {
                    let counts = revision_counts(stages, stage).into_iter();
                    counts.map(|(_, fresh)| fresh).collect()
                };
                assert_eq!(fresh("checked-body"), expected, "{step}, verify {verify}");
                // The stages before it go straight to the same functions,
                // unless they have to look at everything for a comparison
                // or after an error. A function that moved is another tree,
                // and the bound of `pair` is a name of the edited file.
                if !verify && !failed {
                    for stage in ["typed-export", "elaborated-decl"] {
                        let mut fresh = fresh(stage).into_iter().zip(expected);
                        let few = fresh.all(|(n, e)| (e..=e + 2).contains(&n));
                        assert!(few, "{step}: {stages:?}");
                    }
                    let mut ready = stages.iter().filter(|s| s["stage"] == "elaboration-ready");
                    assert!(ready.all(|s| s["sparse"] == true), "{step}: {stages:?}");
                }
            }
            failed = codes.is_none();
        }
        drop(request);
        child.wait().unwrap();
    }
}

/// What a function declares is read by its callers: the proofs that it
/// takes and gives, the places that it lends and the texts that it holds.
/// Debug builds compare each of these programs with one elaborated as a
/// whole. A revision that elaboration refuses leaves the last one in place.
#[test]
fn chapter13_live_headers_reach_their_callers_alone() {
    #[derive(Clone)]
    struct Source {
        low: &'static str,
        first: &'static str,
        find: &'static str,
        tail: &'static str,
    }
    impl Source {
        fn text(&self) -> String {
            let Source {
                low,
                first,
                find,
                tail,
            } = self;
            format!(
                "struct Pair {{ a: u32, b: u32 }}
                 fn same(x: u32) -> (r: u32) gives(@(r === x)) {{ x }}
                 fn low(x: u32, h: @(x < {low})) -> u32 {{ x + 1 by linear }}
                 fn first(p: &Pair) {first}
                 fn find(limit: u32) -> Option<(x: u32, @({find}))> {{
                     if 3u32 < limit {{ Some((3u32, _)) }} else {{ None }}
                 }}
                 fn caller() -> u32 {{
                     let p = Pair {{ a: 5u32, b: 6u32 }};
                     let k: u32 = first(&p);
                     let r = same(4u32);
                     k.wrapping_add(low(r, _))
                 }}
                 fn found() -> u32 {{
                     match find(7u32) {{ Some((x, h)) => low(x, _), None => 0u32 }}
                 }}
                 {tail}
                 #[test] fn report() -> Result<(), u32> {{ Err(caller().wrapping_add(found())) }}"
            )
        }
    }
    let plain = Source {
        low: "10",
        first: "-> &u32 { &p.a }",
        find: "x < limit",
        tail: "",
    };
    let with = |edit: fn(&mut Source)| {
        let mut source = plain.clone();
        edit(&mut source);
        source.text()
    };
    // A generic function whose result holds a proof cannot be called yet.
    const REFUSED: &str = "fn pick<T: Copy>(limit: u32, _t: T) -> Option<(x: u32, @(x < limit))> {
             if 3u32 < limit { Some((3u32, _)) } else { None }
         }
         fn wrong() -> u32 { match pick(7u32, true) { Some((x, h)) => x, None => 0u32 } }";
    let steps = [
        (with(|_| ()), Ok(None)),
        // a value in place of a place that is lent
        (with(|s| s.first = "-> u32 { p.a }"), Ok(Some(2))),
        (with(|_| ()), Ok(Some(2))),
        // the condition that callers prove
        (with(|s| s.low = "12"), Ok(Some(3))),
        (with(|s| s.low = "4"), Err("cannot prove the condition")),
        (with(|_| ()), Ok(Some(3))),
        // the proof in a result
        (with(|s| s.find = "x < limit + 1"), Ok(Some(2))),
        (with(|_| ()), Ok(Some(2))),
        // texts that come, change and go
        (
            with(|s| s.tail = "fn text() -> usize { \"one\".len() }"),
            Ok(Some(1)),
        ),
        (
            with(|s| s.tail = "fn text() -> usize { \"other\".len().wrapping_add(\"two\".len()) }"),
            Ok(Some(1)),
        ),
        (with(|_| ()), Ok(Some(0))),
        (
            with(|s| {
                s.tail = "fn twice(x: u32) -> (r: u32) gives(@(r === x)) { same(same(x)) }";
            }),
            Ok(Some(1)),
        ),
        // refused, with other edits next to it
        (with(|s| s.tail = REFUSED), Err("a dependent result names")),
        (
            with(|s| {
                s.tail = REFUSED;
                s.first = "-> u32 { p.a }";
                s.low = "12";
            }),
            Err("a dependent result names"),
        ),
        (
            with(|s| {
                s.first = "-> u32 { p.a }";
                s.low = "12";
            }),
            Ok(Some(4)),
        ),
        (with(|_| ()), Ok(Some(4))),
    ];
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"headers\"\n");
    let command = w.command(&["test", "--session", "--timings"]);
    let (mut child, mut request) = live_session(command, w.0.join("stderr"));
    for (step, (text, expected)) in steps.into_iter().enumerate() {
        w.write("src/lib.prvb", text);
        let (events, done) = request();
        let results: Vec<_> = events
            .iter()
            .filter(|e| e["event"] == "finished")
            .map(|e| e["code"].as_u64().unwrap())
            .collect();
        match expected {
            Err(message) => {
                let given = |e: &Value| e["message"].as_str().is_some_and(|m| m.contains(message));
                assert!(events.iter().any(given), "{step}: {events:?}");
                assert!(results.is_empty(), "{step}");
            }
            Ok(fresh) => {
                assert_eq!(results, [14], "{step}: {events:?}");
                let Some(fresh) = fresh else { continue };
                let stages = done["stages"].as_array().unwrap();
                let (_, elaborated) = *revision_counts(stages, "elaborated-decl").last().unwrap();
                assert!(elaborated <= fresh, "{step}: {elaborated}");
                let mut ready = stages.iter().filter(|s| s["stage"] == "elaboration-ready");
                assert!(ready.all(|s| s["sparse"] == true), "{step}: {stages:?}");
            }
        }
    }
    drop(request);
    child.wait().unwrap();
}

/// Only the checked body tells whether an entry of `needs` is used, and a
/// revision checks the bodies that changed alone.
#[test]
fn chapter13_live_warns_of_unused_entries_in_functions_left_alone() {
    let source = |lines: &str, one: &str, two: &str| {
        format!(
            "{lines}fn one(x: u32) -> u32 needs(h: @(x < 5u32)) {{ {one} }}
             fn two(x: u32) -> u32 needs(h: @(x < 7u32)) {{ {two} }}
             #[test] fn report() -> Result<(), u32> {{ Err(one(1u32).wrapping_add(two(2u32))) }}"
        )
    };
    let used = "x + 1u32";
    for verify in [false, true] {
        let w = Workspace::new();
        fs::create_dir(w.0.join("src")).unwrap();
        w.write("Proverb.toml", "[package]\nname = \"entries\"\n");
        let mut args = vec!["test", "--session", "--timings"];
        if verify {
            args.push("--verify-incremental");
        }
        let (mut child, mut request) = live_session(w.command(&args), w.0.join("stderr"));
        for (text, unused) in [
            (source("", "x", used), &[1][..]),
            (source("", "x", "x + 2u32"), &[1]),
            (source("", "x", "x"), &[1, 2]),
            (source("\n\n", "x", "x"), &[3, 4]),
            (source("", used, "x"), &[2]),
            (source("fn new() -> u32 { 1u32 }\n", used, "x"), &[3]),
            (source("", used, used), &[]),
        ] {
            w.write("src/lib.prvb", &text);
            let (events, _) = request();
            let warnings = events.iter().filter(|e| e["code"] == "W0004");
            let mut lines: Vec<_> = warnings
                .map(|e| e["primary"]["line"].as_u64().unwrap())
                .collect();
            lines.sort();
            lines.dedup();
            assert_eq!(lines, unused, "{text}: {events:?}");
        }
        drop(request);
        child.wait().unwrap();
    }
}

/// A test that takes roots is run through an entry that no source declares.
/// The entries keep their places like any function.
#[test]
fn chapter13_live_entries_with_roots_keep_other_results() {
    let source = |value: u32, new: &str, needs: &str| {
        format!(
            "use std::perm::Abort;
             fn value() -> u32 {{ {value}u32 }}
             {new}
             #[test] fn first() -> Result<(), u32> needs(Abort) {{ Err(value()) }}
             #[test] fn second() -> Result<(), u32> needs({needs}) {{ assert(true); Err(9u32) }}
             #[test] fn third() -> Result<(), u32> {{ Err(3u32) }}"
        )
    };
    let new = "fn new() -> u32 { 5u32 }";
    for verify in [false, true] {
        let w = Workspace::new();
        fs::create_dir(w.0.join("src")).unwrap();
        w.write("Proverb.toml", "[package]\nname = \"rooted\"\n");
        let mut args = vec!["test", "--session", "--timings"];
        if verify {
            args.push("--verify-incremental");
        }
        let (mut child, mut request) = live_session(w.command(&args), w.0.join("stderr"));
        // The last column is how many bodies the test target checks again.
        for (step, (text, first, checked)) in [
            (source(1, "", "Abort"), Some(1), None),
            (source(2, "", "Abort"), Some(2), Some(1)),
            (source(2, new, "Abort"), Some(2), Some(1)),
            (source(4, new, "Abort"), Some(4), Some(1)),
            (source(4, "", "Abort"), Some(4), Some(0)),
            (source(4, "", "Abort, Abort"), None, None),
            // the same error again, with an edit to another body
            (source(5, "", "Abort, Abort"), None, None),
            (source(6, "", "Abort"), Some(6), None),
            (source(7, "", "Abort"), Some(7), Some(1)),
        ]
        .into_iter()
        .enumerate()
        {
            w.write("src/lib.prvb", text);
            let (events, done) = request();
            let mut results: Vec<_> = events
                .iter()
                .filter(|e| e["event"] == "finished")
                .map(|e| e["code"].as_u64().unwrap())
                .collect();
            results.sort();
            let expected = first.map_or(vec![], |value| {
                let mut expected = vec![3, 9, value];
                expected.sort();
                expected
            });
            assert_eq!(results, expected, "{step}: {events:?}");
            let message = "test `second` may list each root once";
            assert_eq!(
                events.iter().any(|e| e["message"] == message),
                first.is_none(),
                "{step}: {events:?}"
            );
            if let Some(bodies) = checked {
                let stages = done["stages"].as_array().unwrap();
                let (_, last) = *revision_counts(stages, "checked-body").last().unwrap();
                assert_eq!(last, bodies, "{step}, verify {verify}");
            }
        }
        drop(request);
        child.wait().unwrap();
    }
}

#[test]
fn chapter13_batch_growth_checks_test_only_generics_before_filtering() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"growth\"\n");
    for extra in [
        "",
        "#[cfg(test)] fn deep<T>(x: T) -> u32 { 0 }",
        "#[cfg(test)] fn deep<T>(x: T) -> u32 { deep(Wrap { v: x }) }",
    ] {
        w.write(
            "src/lib.prvb",
            format!("struct Wrap<T> {{ v: T }} {extra} #[test] fn report() {{}}"),
        );
        let out = w
            .command(&["test", "--timings", "--verify-incremental", "unselected"])
            .output()
            .unwrap();
        let log = text(&out);
        let counts: Vec<_> = stage_counts(&log, "finite-instantiation").collect();
        // The tests are functions too, and what they need is followed.
        assert!(counts[0].1 > 0, "{log}");
        if extra.contains("Wrap") {
            assert_eq!(counts.len(), 1, "{log}");
            assert!(!out.status.success() && log.contains("P0237"), "{log}");
        } else {
            assert_eq!(counts.len(), 2, "{log}");
            assert!(out.status.success(), "{log}");
        }
    }
}

/// A cached fallback to the model depends on the absence of a method on Meter.
#[test]
fn chapter13_live_logic_method_lookup_rechecks_model_fallback() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"lookup\"\n");
    w.write(
        "src/lib.prvb",
        r#"
        mod values;
        use crate::values::Read as _;
        fn inspect(x: &values::Meter) needs(@(x.read())) {}
        #[test] fn report() {}
    "#,
    );
    let base = r#"
        #[derive(Logical)]
        pub struct View { pub n: Nat }
        pub struct Meter { pub n: u32 }
        impl Model for Meter {
            type M = View;
            logic fn model(s: Snap<Self>) -> View { View { n: 0 } }
        }
        impl View { pub logic fn read(self) -> Prop { true === true } }
        pub trait Read { logic fn read(self: Snap<Self>) -> Nat; }
    "#;
    let direct = "pub logic fn read(self: Snap<Self>) -> Nat { 1 }";
    let via_trait = "impl Read for Meter { logic fn read(self: Snap<Self>) -> Nat { 1 } }";
    let command = w.command(&[
        "test",
        "--session",
        "--verify-incremental",
        "--aot",
        "report",
    ]);
    let (mut child, mut request) = live_session(command, w.0.join("stderr"));
    // Keep the caller untouched. Change a body, add a method to the
    // existing impl, then supply it through a new impl. Recover after each.
    for (value, method, extra, rejects) in [
        (1, "", "", false),
        (2, "", "", false),
        (2, direct, "", true),
        (2, "", "", false),
        (2, "", via_trait, true),
        (2, "", "", false),
    ] {
        w.write(
            "src/values.prvb",
            format!("{base} impl Meter {{ fn other() -> u32 {{ {value} }} {method} }} {extra}"),
        );
        let (events, _) = request();
        assert!(!events.iter().any(|e| e["code"] == "P0906"), "{events:?}");
        assert_eq!(
            events.iter().any(|e| e["code"] == "P0200"),
            rejects,
            "{events:?}"
        );
        assert_eq!(
            events.iter().any(|e| e["event"] == "finished"),
            !rejects,
            "{events:?}"
        );
    }
    drop(request);
    assert!(child.wait().unwrap().success());
}

/// Counterpart to lean/ReplayTests.lean. The caller, imports and original
/// method never change. Only the available implementations do.
#[test]
fn chapter13_live_method_lookup_rechecks_absence_and_candidate_sets() {
    for jitter in [false, true].into_iter().filter(|j| !j || cfg!(jit)) {
        let w = Workspace::new();
        fs::create_dir(w.0.join("src")).unwrap();
        w.write("Proverb.toml", "[package]\nname = \"lookup\"\n");
        w.write(
            "src/lib.prvb",
            r#"
            mod values;
            use crate::values::{A as _, B as _};
            fn read(d: &values::Data) -> u32 { d.n() }
            #[test] fn report() -> Result<(),u32> {
                let d = values::Data {};
                Err(read(&d))
            }
        "#,
        );
        let mut args = vec!["test", "--session", "--verify-incremental", "--timings"];
        args.push(if jitter { "--jit" } else { "--aot" });
        args.push("report");
        let command = w.command(&args);
        let (mut child, mut request) = live_session(command, w.0.join("stderr"));
        let base = "pub struct Data {}
            pub trait A { fn n(&self) -> u32; }
            pub trait B { fn n(&self) -> u32; }
            impl A for Data { fn n(&self) -> u32 { 1u32 } }";
        let second = "impl B for Data { fn n(&self) -> u32 { 2u32 } }";
        let inherent = "impl Data { pub fn n(&self) -> u32 { 3u32 } }";
        for (b, direct, expected) in [
            ("", "", Some(1)),
            ("", inherent, Some(3)),
            (second, inherent, Some(3)),
            (second, "", None),
            ("", "", Some(1)),
        ] {
            w.write("src/values.prvb", format!("{base}\n{b}\n{direct}"));
            let (events, done) = request();
            let reports: Vec<_> = events.iter().filter(|e| e["event"] == "finished").collect();
            assert!(!events.iter().any(|e| e["code"] == "P0906"), "{events:?}");
            if let Some(code) = expected {
                assert_eq!(reports.len(), 1, "{events:?}");
                assert_eq!(reports[0]["code"], code);
                let stages = done["stages"].as_array().unwrap();
                assert_eq!(stages.iter().any(|s| s["stage"] == "jitter-unit"), jitter);
            } else {
                assert!(reports.is_empty(), "{events:?}");
                assert!(events.iter().any(|e| e["code"] == "P0219"), "{events:?}");
            }
        }
        drop(request);
        // The last test deliberately reports Err(1).
        assert_eq!(child.wait().unwrap().code(), Some(1));
    }
}

#[test]
fn chapter13_live_bridge_slots_follow_relocated_tests() {
    for jitter in [false, true].into_iter().filter(|j| !j || cfg!(jit)) {
        let w = Workspace::new();
        fs::create_dir(w.0.join("src")).unwrap();
        w.write("Proverb.toml", "[package]\nname = \"bridges\"\n");
        let mut args = vec!["test", "--session", "--verify-incremental", "--timings"];
        args.push(if jitter { "--jit" } else { "--aot" });
        args.push("report");
        let command = w.command(&args);
        let (mut child, mut request) = live_session(command, w.0.join("stderr"));
        let extra = "#[test] fn other() -> Result<(),u32> { Err(99u32) }";
        for (prefix, code) in [("", 11), ("", 12), (extra, 13), (extra, 14), ("", 15)] {
            w.write(
                "src/lib.prvb",
                format!("{prefix}\n#[test] fn report() -> Result<(),u32> {{ Err({code}u32) }}"),
            );
            let (events, _) = request();
            let reports: Vec<_> = events.iter().filter(|e| e["event"] == "finished").collect();
            assert_eq!(reports.len(), 1, "{events:?}");
            assert_eq!(reports[0]["name"], "report");
            assert_eq!(reports[0]["code"], code);
        }
        drop(request);
        assert_eq!(child.wait().unwrap().code(), Some(1));
    }
}

#[test]
fn chapter13_live_source_ranges_are_revision_bound_and_do_not_modify_disk() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"ranges\"\n");
    let source =
        "// β\nfn leaf() -> u32 { 7u32 } #[test] fn report() -> Result<(),u32> { Err(leaf()) }";
    w.write("src/lib.prvb", source);
    let command = w.command(&["test", "--session", "--timings", "report"]);
    let (mut child, mut request) = live_requests(command, w.0.join("stderr"));
    let start = source.find("7u32").unwrap();
    let edit = |base: usize, width: usize, text: &str| {
        format!(
            "run {}",
            serde_json::json!({
                "base":base,"path":"src/lib.prvb","start":start,"end":start+width,"text":text
            })
        )
    };
    for (line, code) in [
        ("run".to_string(), 7),
        (edit(1, 1, "123"), 123),
        (edit(2, 3, "86"), 86),
        ("run".to_string(), 7),
    ] {
        let (events, _) = request(&line);
        let report = events.iter().find(|e| e["event"] == "finished").unwrap();
        assert_eq!(report["code"], code);
        assert_eq!(
            fs::read_to_string(w.0.join("src/lib.prvb")).unwrap(),
            source
        );
    }
    drop(request);
    assert_eq!(child.wait().unwrap().code(), Some(1));
}

#[cfg(jit)]
#[test]
fn chapter13_live_blank_worker_waits_for_acceptance_and_survives_rejection() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"blank\"\n");
    let mut command = w.command(&["test", "--session", "--timings", "--jit", "report"]);
    command.env("PROVERB_JITTER_TIMINGS", "1");
    let (mut child, mut request) = live_session(command, w.0.join("stderr"));
    w.write(
        "src/lib.prvb",
        "fn broken() -> u32 { false } #[test] fn report() {}",
    );
    let (events, done) = request();
    assert!(!events.iter().any(|e| e["event"] == "finished"));
    assert_eq!(done["success"], false);
    let stages = done["stages"].as_array().unwrap();
    assert!(stages.iter().any(|s| s["stage"] == "jitter-prestart"));
    assert!(
        !stages
            .iter()
            .any(|s| matches!(s["stage"].as_str(), Some("jitter-worker" | "jitter-unit")))
    );
    w.write(
        "src/lib.prvb",
        "#[test] fn report() -> Result<(),u32> { Err(17u32) }",
    );
    let (events, done) = request();
    assert!(
        events
            .iter()
            .any(|e| e["event"] == "finished" && e["code"] == 17)
    );
    let stages = done["stages"].as_array().unwrap();
    assert!(!stages.iter().any(|s| s["stage"] == "jitter-prestart"));
    assert!(
        stages
            .iter()
            .any(|s| s["stage"] == "jitter-worker" && s["prestarted"] == true)
    );
    let worker = stages
        .iter()
        .find(|s| s["stage"] == "jitter-worker")
        .unwrap();
    assert!(worker["start_ns"].is_u64() && worker["acquire_ns"].is_u64());
    let trace = stages
        .iter()
        .find(|s| s["stage"] == "jitter-materializations")
        .unwrap();
    let loads: Vec<_> = trace["events"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|e| e["origin"] == "lazy")
        .collect();
    assert!(!loads.is_empty());
    for load in loads {
        assert_eq!(
            load["object_ns"].as_u64().unwrap() + load["link_ns"].as_u64().unwrap(),
            load["total_ns"].as_u64().unwrap()
        );
    }
    drop(request);
    assert_eq!(child.wait().unwrap().code(), Some(1));
}

#[test]
fn chapter13_live_rejects_stale_and_invalid_source_ranges_before_execution() {
    use std::io::Write;
    use std::process::Stdio;
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"ranges\"\n");
    w.write("src/lib.prvb", "// β\n#[test] fn report() {}");
    for (base, start, end) in [(0, 3, 5), (1, 4, 5), (1, 6, 5), (1, 0, 999)] {
        let mut child = w
            .command(&["test", "--session", "report"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let edit = json!({"base":base,"path":"src/lib.prvb","start":start,"end":end,"text":"x"});
        writeln!(child.stdin.take().unwrap(), "run\nrun {edit}").unwrap();
        let out = child.wait_with_output().unwrap();
        assert_eq!(out.status.code(), Some(2));
        let events = String::from_utf8(out.stdout).unwrap();
        assert_eq!(events.matches("revision-complete").count(), 1, "{events}");
        assert!(events.contains("finished"), "{events}");
    }
}

fn live_session(
    command: Command,
    log: PathBuf,
) -> (std::process::Child, impl FnMut() -> (Vec<Value>, Value)) {
    let (child, mut request) = live_requests(command, log);
    (child, move || request("run"))
}

fn live_requests(
    mut command: Command,
    log: PathBuf,
) -> (std::process::Child, impl FnMut(&str) -> (Vec<Value>, Value)) {
    use std::io::{BufRead, BufReader, Write};
    use std::process::Stdio;
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(fs::File::create(&log).unwrap())
        .spawn()
        .unwrap();
    let mut input = child.stdin.take().unwrap();
    let mut lines = BufReader::new(child.stdout.take().unwrap()).lines();
    let request = move |line: &str| {
        writeln!(input, "{line}").unwrap();
        let mut events = Vec::new();
        let done = loop {
            let line = lines
                .next()
                .unwrap_or_else(|| panic!("{}", fs::read_to_string(&log).unwrap()))
                .unwrap();
            let row: Value = serde_json::from_str(&line).unwrap_or_else(|_| panic!("{line}"));
            if row["event"] == "revision-complete" {
                break row;
            }
            events.push(row);
        };
        (events, done)
    };
    (child, request)
}

/// For each target, whether no generic function had to be followed again.
fn instances_kept(stages: &[Value]) -> Vec<bool> {
    let counts = revision_counts(stages, "finite-instantiation");
    counts.iter().map(|&(_, followed)| followed == 0).collect()
}

fn revision_counts(stages: &[Value], name: &str) -> Vec<(u64, u64)> {
    stages
        .iter()
        .filter(|s| s["stage"] == name)
        .map(|s| {
            (
                s["reused"].as_u64().unwrap(),
                s["recomputed"].as_u64().unwrap(),
            )
        })
        .collect::<Vec<_>>()
}

fn exercise_live_requests(jitter: bool, verify: bool) {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"suite\"\n");
    let mut args = vec!["test", "--session", "--release", "--timings", "-j", "2"];
    if jitter {
        args.push("--jit");
    }
    // Check both targets against the serial implementation.
    if verify {
        args.extend(["report", "--verify-incremental"]);
    }
    let comparisons = |stages: &[Value], elaborated: usize, admitted: usize, erased: usize| {
        for (name, count) in [
            ("verify-elaboration", elaborated),
            ("verify-admission", admitted),
            ("verify-erasure", erased),
            ("verify-publication", erased),
            ("verify-rest", erased),
        ] {
            assert_eq!(
                stages.iter().filter(|e| e["stage"] == name).count(),
                if verify { count } else { 0 },
                "{name}: {stages:?}"
            );
        }
    };
    let log = w.0.join("stderr");
    let command = w.command(&args);
    let (mut child, mut request) = live_session(command, log);
    let counts = revision_counts;
    let mut objects = 0;
    // A changed signature invalidates the proof in an uncalled function.
    // A repair by revert should see the last good judgments, even though
    // the previous request could not run. The final two requests pass.
    // The last changes just the contract and its uncalled reader.
    for (i, (value, needs, arg)) in [
        (37, true, true),
        (37, true, true),
        (42, true, true),
        (42, false, true),
        (42, true, true),
        (37, true, true),
        (37, false, false),
        (37, true, true),
    ]
    .into_iter()
    .enumerate()
    {
        let result = if i >= 6 { "Ok(())" } else { "Err(caller())" };
        w.write(
            "src/lib.prvb",
            format!(
                "fn leaf() -> u32 {{ {value}u32 }}
            fn require(x: bool) needs(@(x === {needs})) {{}}
            fn unused() {{ require({arg}); }}
            fn caller() -> u32 {{ leaf() }}
            #[test] fn report() -> Result<(),u32> {{ {result} }}
            {UNTESTED}"
            ),
        );
        let (events, done) = request();
        assert_eq!(done["revision"], i + 1);
        assert_eq!(done["success"], i >= 6, "{events:?}");
        let stages = done["stages"].as_array().unwrap();
        if i == 3 {
            comparisons(stages, 1, 1, 0);
        } else {
            comparisons(stages, 2, 2, 2);
        }
        let counts = |name| counts(stages, name);
        let memory: Vec<_> = stages
            .iter()
            .filter(|s| s["stage"] == "resident-bodies")
            .collect();
        assert_eq!(memory.len(), if i == 3 { 1 } else { 2 });
        for (index, (entry, (hits, misses))) in memory.iter().zip(counts("typed-body")).enumerate()
        {
            assert!(entry["retained_bytes"].as_u64().unwrap() > 0);
            if i == 0 {
                if index == 0 {
                    assert_eq!(entry["hits"], 0);
                } else {
                    assert!(hits > 0);
                    assert_eq!(entry["hits"], hits);
                }
            } else if i == 1 {
                assert!(hits > 0);
                assert_eq!(entry["hits"], hits);
            } else if i == 2 {
                // Both targets lose the edited leaf in memory. Production
                // can still find the new result with the test target's.
                assert_eq!(hits + misses, [6, 5][index]);
                assert_eq!(misses, 1 - index as u64);
                if verify {
                    assert_eq!(entry["hits"], hits + misses - 1);
                }
            }
        }
        // Raw elaboration is reusable independently of proof admission.
        // Only the test target reached elaboration for the rejected edit, so
        // reverting it rebuilds one raw declaration there and none without
        // tests.
        let raw = counts("elaborated-decl");
        // Both targets stream declarations independent of scheduling.
        // What the test target rejects is not checked without tests.
        let environments: Vec<_> = stages
            .iter()
            .filter(|e| e["stage"] == "elaboration-ready")
            .map(|e| e["environment_reused"].as_bool().unwrap())
            .collect();
        // On revert the headers of production still match. The test target
        // last elaborated the rejected contract and must rebuild its view.
        let mut expected = vec![matches!(i, 1 | 2 | 5)];
        if i != 3 {
            expected.push(i != 0 && i < 6);
        }
        assert_eq!(environments, expected, "request {i}");
        // The leaf has no other paths. Both live targets can elaborate it
        // on the typing worker on edit and revert, before global admission.
        // Only a run that compares the kept results has work for workers.
        for stage in stages.iter().filter(|e| e["stage"] == "elaboration-ready") {
            assert_eq!(
                stage["fresh"],
                usize::from(verify && matches!(i, 2 | 5)),
                "request {i}"
            );
        }
        let prepared = stages
            .iter()
            .filter(|e| e["stage"] == "elaboration-ready")
            .map(|e| e["jobs"].as_u64().unwrap())
            .collect::<Vec<_>>();
        let hits = raw.iter().map(|&(hits, _)| hits);
        let visited = hits.map(|hits| if verify { hits } else { 0 });
        assert_eq!(prepared, visited.collect::<Vec<_>>(), "request {i}");
        match i {
            0 => assert_eq!(raw, [(0, 6), (0, 5)]),
            1 => assert_eq!(raw, [(6, 0), (5, 0)]),
            2 | 5 => assert_eq!(raw, [(5, 1), (4, 1)]),
            3 => assert_eq!(raw, [(5, 1)]),
            4 => assert_eq!(raw, [(5, 1), (5, 0)]),
            7 => assert_eq!(raw, [(4, 2), (3, 2)]),
            6 => assert_eq!(raw, [(3, 3), (3, 2)]),
            _ => unreachable!(),
        }
        if i == 3 {
            assert!(events.iter().any(|e| e["code"] == "P0312"), "{events:?}");
            assert!(!events.iter().any(|e| e.get("event").is_some()));
            assert!(
                !stages
                    .iter()
                    .any(|s| s["stage"] == "jitter-prepare" || s["stage"] == "erase")
            );
            continue;
        }
        if i < 6 {
            assert!(events.iter().any(|e| e["code"] == value), "{events:?}");
        }
        // Even the last edit only changes runtime signatures and bodies.
        // Both independent sessions keep their admitted logic across it.
        let admission = if i == 0 { (0, 1) } else { (1, 0) };
        assert_eq!(counts("admitted-logic"), [admission; 2], "revision {i}");
        // Test publication exports a bridge but can recycle the previous
        // unpinned image. Production publishes the linked IR directly.
        let copies = counts("published-function");
        assert_eq!(copies.len(), 2);
        assert_eq!(copies[1].1, 0);
        match i {
            0 => assert_eq!(copies[0].0, 0),
            6 => assert!(copies[0].0 > 0 && copies[0].1 == 1, "{copies:?}"),
            1 | 4 | 7 => assert_eq!(copies[0].1, 0),
            2 | 5 => assert_eq!(copies[0].1, 1, "revision {i}"),
            _ => unreachable!(),
        }
        // Even header edits in this sequence relocate into the existing
        // type namespace. Verification must still visit the changed bodies.
        let table = if i == 0 { (0, 1) } else { (1, 0) };
        assert_eq!(counts("verified-type-table"), [table; 2], "revision {i}");
        assert_eq!(counts("verified-foreign"), [table; 2], "revision {i}");
        let [(hits, work), library] = counts("verified-ir-body")[..] else {
            panic!("two targets")
        };
        assert_eq!(library, (0, 0));
        match i {
            0 => assert!(hits == 0 && work > 0),
            1 | 4 | 7 => assert!(hits > 0 && work == 0),
            2 | 5 => assert!(hits > 0 && work == 1),
            _ => {}
        }
        for name in [
            "checked-body",
            "erased-instance",
            "linked-instance",
            "verified-interface",
        ] {
            let both = counts(name);
            assert_eq!(both.len(), 2, "{name} {both:?}");
            for (expected, (hits, work)) in [2, 1].into_iter().zip(both.clone()) {
                let linked = matches!(name, "erased-instance" | "linked-instance");
                // No test reaches anything in the library as others use it.
                if expected == 1 && name != "checked-body" {
                    let work = u64::from(!linked && i == 0);
                    let hit = u64::from(!linked && i != 0);
                    assert_eq!(both[1], (hit, work), "{i} {name}");
                    continue;
                }
                match i {
                    6 if linked => {
                        // Only the test's report function changed code.
                        // Nothing runs what has the edited contract.
                        assert!(hits > 0 && work == 1, "{i} {name} {hits} {work}");
                    }
                    6 | 7 if name == "checked-body" => {
                        // The edited requirement invalidates its own body
                        // and its caller. The independent leaf still hits.
                        assert!(hits > 0 && work >= 2, "{i} {name} {hits} {work}");
                    }
                    // The caller of the edited contract runs in no test.
                    7 => assert!(hits > 0 && work == 0, "{i} {name} {hits} {work}"),
                    0 | 6 => assert!(hits == 0 && work > 0, "{i} {name} {hits} {work}"),
                    1 | 4 => assert!(hits > 0 && work == 0, "{i} {name} {hits} {work}"),
                    _ => assert_eq!(work, 1, "{i} {name}"),
                }
            }
        }
        // AOT can skip preparation entirely on an executable cache hit.
        let closure = counts("runtime-closure");
        if jitter || !closure.is_empty() {
            assert_eq!(
                closure,
                [if matches!(i, 0 | 6) { (0, 1) } else { (1, 0) }],
                "request {i}"
            );
        }
        if jitter {
            let native = counts("jitter-object");
            let image_hit = matches!(i, 1 | 4 | 7);
            assert_eq!(
                counts("jitter-runner"),
                [(u64::from(image_hit), u64::from(!image_hit))],
                "revision {i}"
            );
            assert_eq!(
                counts("jitter-directory"),
                closure,
                "directory at revision {i}"
            );
            let qualification = counts("jitter-qualification");
            assert_eq!(qualification.len(), 1);
            let (saved, scanned) = qualification[0];
            match i {
                0 => assert!(saved == 0 && scanned > 0),
                1 | 4 | 7 => assert!(saved > 0 && scanned == 0, "{i} {qualification:?}"),
                2 | 5 => assert!(saved > 0 && scanned == 1, "{i} {qualification:?}"),
                6 => assert!(scanned > 0),
                _ => unreachable!(),
            }
            let plans = counts("jitter-plan");
            assert_eq!(plans.len(), 1);
            let units = stages.iter().find(|s| s["stage"] == "jitter-unit").unwrap();
            assert_eq!(units["resolved"], plans[0].0 + plans[0].1);
            // An unchanged native hit needs only the old fingerprint.
            // An edited function may hit a historical object after fresh
            // localization, so compare against plan reuse, not object hits.
            assert_eq!(units["digest_only"], plans[0].0, "revision {i}");
            match i {
                0 => assert!(plans[0].0 == 0 && plans[0].1 > 0, "{i} {plans:?}"),
                1 | 4 | 7 => assert_eq!(
                    plans,
                    [(0, 0)],
                    "a retained image must avoid unit resolution"
                ),
                // Only the entry and the changed leaf are resolved. The other
                // functions stand where the image before had them.
                2 | 5 => assert_eq!(plans, [(1, 1)], "{i}"),
                // The new report also reaches the success path for the
                // first time. Only its two new plans require native objects.
                6 => {
                    assert!(plans[0].0 > 0 && plans[0].1 == 2, "{i} {plans:?}");
                    assert_eq!(native, [(0, 2)]);
                }
                _ => unreachable!(),
            }
            match i {
                0 => {
                    assert_eq!(native.len(), 1);
                    objects = native[0].1;
                    assert!(objects >= 3);
                }
                1 | 4 | 7 => {
                    assert_eq!(native, [(0, 0)], "a retained image must avoid object reads");
                }
                2 => assert_eq!(native, [(0, 1)]),
                // The return to an earlier leaf needs no object at all.
                5 => assert_eq!(native, [(0, 0)]),
                _ => {}
            }
            let links = counts("jitter-link");
            match i {
                0 => assert_eq!(links, [(0, objects)]),
                1 | 4 | 7 => assert_eq!(links, [(0, 0)]),
                2 => assert_eq!(links, [(objects - 1, 1)]),
                5 => assert_eq!(links, [(objects, 0)]),
                _ => {}
            }
        }
    }

    // A failed computation stops where proofs are filled, as any strategy
    // does. An edit that only moves the proof must still report the
    // current source position.
    for line in [1, 3] {
        w.write(
            "src/lib.prvb",
            format!(
                "{}fn check() {{ prove!(false) by compute; }}\n#[test] fn report() {{}}",
                "\n".repeat(line - 1)
            ),
        );
        let (events, done) = request();
        assert_eq!(done["success"], false);
        comparisons(done["stages"].as_array().unwrap(), 1, 1, 0);
        assert_eq!(events.len(), 1, "{events:?}");
        assert_eq!(events[0]["code"], "P0312");
        assert_eq!(events[0]["primary"]["line"], line);
    }

    // Opening a predicate reads its equation. Mentioning the same name
    // does not. Core still checks all clients and erasure gets the actual
    // filled-body delta. A concurrent data edit must reach the new image.
    for (i, (bound, data)) in [(10, 73), (11, 73), (10, 74), (10, 74)]
        .into_iter()
        .enumerate()
    {
        w.write(
            "src/lib.prvb",
            format!(
                "logic fn fixed(n: Nat) -> Prop {{ n < 99 }}
                 logic fn p(n: Nat) -> Prop {{ n < {bound} }}
                 fn open_p(n: u32) -> u32 needs(h: @(p(n))) {{
                     let _k: @(unfold!(p(n))) = h;
                     n
                 }}
                 fn name_only(n: u32) -> u32 needs(@(p(n))) {{ n }}
                 static VALUE: u32 = {data}u32;
                 fn read() -> u32 {{ VALUE }}
                 #[test] fn report() -> Result<(), u32> {{ Err(read()) }}
                 {UNTESTED}"
            ),
        );
        let (events, done) = request();
        let stages = done["stages"].as_array().unwrap();
        comparisons(stages, 2, 2, 2);
        assert_eq!(done["success"], false, "{events:?}");
        assert!(events.iter().any(|e| e["code"] == data), "{events:?}");
        // Reverting the equation also requires fresh admission. Only
        // the final request has the same definitions as its predecessor.
        let admission = if i == 3 { (1, 0) } else { (0, 1) };
        assert_eq!(counts(stages, "admitted-logic"), [admission; 2]);
        let definitions = counts(stages, "admitted-definition");
        assert_eq!(definitions.len(), 2);
        for (retained, checked) in definitions {
            assert!(
                retained > 0 || i == 0,
                "revision {i} lost the fixed predicate"
            );
            assert_eq!(checked == 0, i == 3, "revision {i}");
        }
        if i == 0 {
            continue;
        }
        // A session that follows an edit elaborates what names the predicate
        // in its header too, and finds that it is as before.
        let recomputed = match i {
            1 => 2,
            2 => 3,
            _ => 0,
        };
        let named = u64::from(!verify && i != 3);
        for (stage, work) in [
            ("elaborated-decl", recomputed + named),
            ("linked-instance", 0),
            ("verified-interface", u64::from(i == 2)),
        ] {
            let both = counts(stages, stage);
            assert_eq!(both.len(), 2);
            let library = if stage == "elaborated-decl" { work } else { 0 };
            assert_eq!((both[0].1, both[1].1), (work, library), "{i} {stage}");
        }
        let checked = counts(stages, "checked-body");
        // The library has four bodies, and its tests add two but leave out one.
        let expected = [5, 4].map(|bodies| (bodies - recomputed, recomputed));
        assert_eq!(checked, expected, "revision {i}");
        if jitter {
            let recipes = counts(stages, "jitter-data");
            let changed = u64::from(i == 2);
            assert_eq!(counts(stages, "jitter-runner"), [(1 - changed, changed)]);
            assert_eq!(recipes.len(), 1);
            let (hits, checked) = recipes[0];
            if i == 2 {
                assert!(hits == 0 && checked > 0, "new initializer {recipes:?}");
            } else {
                assert!(hits > 0 && checked == 0, "unchanged data {recipes:?}");
            }
            let native = counts(stages, "jitter-object");
            assert_eq!(native.len(), 1);
            // The image owns VALUE. Its reader imports the same symbol
            // and layout even when the initializer and predicate change.
            assert_eq!(native[0].0 > 0, i == 2, "{i} {native:?}");
            assert_eq!(native[0].1, 0, "{i} {native:?}");
        }
    }

    // A separate data-only sequence. Changing a scalar may reuse every
    // lowered function, but it must invalidate the published interface.
    for (i, value) in ["37u32", "38u32", "true", "37u32", "42u32"]
        .into_iter()
        .enumerate()
    {
        w.write(
            "src/lib.prvb",
            format!(
                "static DATA: u32 = {value};
             fn read() -> u32 {{ DATA }}
             fn caller() -> u32 {{ read() }}
             #[test] fn report() -> Result<(), u32> {{
                 if caller() == 42u32 {{ Ok(()) }} else {{ Err(caller()) }}
             }}
             {UNTESTED}"
            ),
        );
        let (events, done) = request();
        let stages = done["stages"].as_array().unwrap();
        assert_eq!(done["success"], value == "42u32", "{events:?}");
        let checked_targets = if value == "true" { 0 } else { 2 };
        comparisons(stages, checked_targets, checked_targets, checked_targets);
        if value == "true" {
            assert!(events.iter().any(|e| e["code"] == "P0200"), "{events:?}");
            assert!(events.iter().all(|e| e.get("event").is_none()));
            assert!(counts(stages, "erased-instance").is_empty());
            continue;
        }
        if value != "42u32" {
            let expected = if value == "38u32" { 38 } else { 37 };
            assert!(events.iter().any(|e| e["code"] == expected), "{events:?}");
        }
        if i == 0 {
            // Only what the test reaches is lowered.
            let both = counts(stages, "erased-instance");
            assert_eq!((both.len(), both[1]), (2, (0, 0)));
            assert!(both[0].1 > 0, "{both:?}");
            continue;
        }
        assert_eq!(counts(stages, "checked-body"), [(3, 1), (2, 1)]);
        let erased = counts(stages, "erased-instance");
        assert_eq!((erased.len(), erased[1]), (2, (0, 0)));
        assert!(erased[0].0 > 0 && erased[0].1 == 0, "{erased:?}");
        assert_eq!(counts(stages, "linked-instance"), erased);
        assert_eq!(counts(stages, "verified-interface"), [(0, 1), (1, 0)]);
        if jitter {
            let native = counts(stages, "jitter-object");
            assert_eq!(native.len(), 1, "{stages:?}");
            // New data has another address, which is linked into the stored
            // object of its reader. The third value is where the first was.
            assert_eq!(native[0].0, u64::from(i != 3), "{i} {native:?}");
            if i != 4 {
                assert_eq!(native[0].1, 0, "{native:?}");
            }
        }
    }

    // Same postcondition count, different strength. Reusing the raw
    // caller must never authorize its old proof against the weaker leaf.
    for (i, rhs) in ["n", "r", "n"].into_iter().enumerate() {
        w.write(
            "src/lib.prvb",
            format!(
                "fn caller(n: u32) -> (r: u32) gives(@(r === n)) {{ leaf(n) }}
                 fn leaf(n: u32) -> (r: u32) gives(@(r === {rhs})) {{ n }}
                 #[test] fn report() -> Result<(), u32> {{
                     let value = caller(63u32);
                     if value == 63u32 {{ Ok(()) }} else {{ Err(value) }}
                 }}
                 {UNTESTED}"
            ),
        );
        let (events, done) = request();
        let stages = done["stages"].as_array().unwrap();
        let raw = counts(stages, "elaborated-decl");
        if i == 1 {
            assert_eq!(done["success"], false);
            assert_eq!(raw, [(3, 1)]);
            assert!(events.iter().any(|e| e["code"] == "P0312"), "{events:?}");
            assert!(events.iter().all(|e| e.get("event").is_none()));
            assert!(counts(stages, "erased-instance").is_empty());
        } else {
            comparisons(stages, 2, 2, 2);
            assert_eq!(done["success"], true, "{events:?}");
            if i == 2 {
                assert_eq!(raw, [(3, 1), (3, 0)]);
            }
        }
    }
    drop(request);
    assert!(child.wait().unwrap().success());
}

#[test]
fn contract_result_determines_the_needed_lifetime() {
    let w = Workspace::new();
    w.write(
        "example.prvb",
        include_str!("../../../../litmus/fn-contract/result-index-from-context.accept.prvb"),
    );
    let output = w.run(&["check", "--json", "example.prvb"]);
    assert!(output.status.success(), "{}", text(&output));
}

/// Keep the manifest, root module, and executable selection intact. A
/// library check does not ask the launcher to grant any permissions.
#[test]
fn chapter13_manifest_contracts_report_the_decided_source_and_reason() {
    for (name, executable, code) in [
        (
            "impl-termination/derive-field-without.reject",
            false,
            Some("P0300"),
        ),
        ("trust-roots/import-lists-abort.accept", false, None),
        (
            "trust-roots/call-without-abort.reject",
            false,
            Some("P0224"),
        ),
        ("trust-roots/import-mints-root.reject", false, Some("P0115")),
        (
            "trust-roots/import-mints-root-in-field.reject",
            false,
            Some("P0115"),
        ),
        ("surface-grammar/early-return-fact.accept", false, None),
        // owner decision 9: borrowed bindings use place syntax (M1-131)
        ("logical-matches/runtime-bool.accept", false, None),
        ("match-forms/linear-borrowed.accept", false, None),
        ("code-organization/logical-prove.accept", false, None),
        (
            "code-organization/logical-prove.reject",
            false,
            Some("P0312"),
        ),
        ("fn-entry/main-lists-roots.accept", true, None),
        ("fn-entry/main-borrows-a-root.reject", true, Some("P0902")),
        (
            "fn-entry/main-lists-a-root-twice.reject",
            true,
            Some("P0902"),
        ),
        ("fn-entry/main-lists-a-proof.reject", true, Some("P0902")),
        (
            "unfold-term/signature-private-field.reject",
            false,
            Some("P0250"),
        ),
    ] {
        check_package_case(name, executable, code);
    }
}

/// Keep the proposed accept and reject cases executable at the source
/// boundary. A missing method must never count as an escape or conflict.
#[test]
fn receiver_lending_litmus() {
    for (case, code) in [
        ("implicit-shared.reject", Some("P0203")),
        ("implicit-exclusive.reject", Some("P0203")),
        ("borrowed-head.reject", Some("P0225")),
        ("mutable-head.reject", Some("P0225")),
        ("implicit-conversion.reject", Some("P0225")),
        ("shared.accept", None),
        ("exclusive.accept", None),
        ("chain.accept", None),
        ("immutable.reject", Some("P0210")),
        ("escape.reject", Some("P0234")),
        ("later-conflict.reject", Some("P0307")),
        ("capture-free.accept", None),
        ("direct-wins.accept", None),
        ("earlier.accept", None),
        ("siblings.accept", None),
        ("no-retry.reject", Some("P0201")),
        ("argument.reject", Some("P0200")),
    ] {
        check_package_case(&format!("receiver-lending/{case}"), false, code);
    }
}

#[test]
fn exclusive_lending_restores_the_place_across_backends() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"loan\"\n");
    w.write(
        "src/main.prvb",
        r#"
use std::lifetime::{Lend, LendMut};
fn read<T: Lend + Copy>(x: T) -> T { using x.lend() as r { r.get() } }
fn set<T: LendMut + Copy>(x: &mut T, v: T) {
    using x.lend_mut() as mut r { r.deref_mut() = v; }
}
fn main() -> u32 {
    let mut x = 0u32;
    set(&mut x, 21u32);
    let n = using x.lend_mut() as r { r.freeze().get() };
    n.wrapping_add(read(x))
}
"#,
    );
    for backend in backends() {
        for profile in ["dev", "release"] {
            let out = w.run(&["run", "--backend", backend, "--profile", profile]);
            assert_eq!(
                out.status.code(),
                Some(42),
                "{backend} {profile}: {}",
                text(&out)
            );
        }
    }
}

#[test]
fn exclusive_lending_invalidates_facts_about_the_owner() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"stale\"\n");
    w.write(
        "src/lib.prvb",
        "fn stale() { let mut x = 1u32; using x.lend_mut() as mut r { r.deref_mut() = 42u32; } prove(x === 1u32); }",
    );
    let out = w.run(&["check"]);
    let log = text(&out);
    assert_eq!(out.status.code(), Some(1), "{log}");
    assert!(
        log.contains("P0312") && log.contains("cannot prove"),
        "{log}"
    );
}

/// One exclusive loan is entered at most once at a time, whether it is
/// stored or written twice in one head, and a head may mix exclusive and
/// shared loans.
#[test]
fn an_exclusive_scope_is_entered_once_at_a_time() {
    let cases = [
        (
            "let v = &mut x.lend_mut(); \
             using v as mut a { using v as mut b { a.deref_mut() = 1u32; b.deref_mut() = 2u32; } }",
            Some("P0307"),
        ),
        (
            "using (x.lend_mut(), x.lend_mut()) as (mut a, mut b) \
             { a.deref_mut() = 1u32; b.deref_mut() = 2u32; }",
            Some("P0307"),
        ),
        (
            "using (x.lend_mut(), y.lend()) as (mut a, b) { a.deref_mut() = b.get(); }",
            None,
        ),
        // `&mut p` names the place `p`; `&p` never enters it exclusively
        (
            "let v = &mut x.lend_mut(); using &mut v as mut a { a.deref_mut() = 1u32; }",
            None,
        ),
        (
            "let v = &mut x.lend_mut(); using &v as _a { }",
            Some("P0210"),
        ),
    ];
    for (body, code) in cases {
        let w = Workspace::new();
        fs::create_dir(w.0.join("src")).unwrap();
        w.write("Proverb.toml", "[package]\nname = \"once\"\n");
        w.write(
            "src/lib.prvb",
            format!("pub fn f(x: &mut u32, y: &u32) {{ {body} }}\n"),
        );
        let out = w.run(&["check"]);
        let log = text(&out);
        assert_eq!(out.status.success(), code.is_none(), "{body}: {log}");
        assert!(code.is_none_or(|code| log.contains(code)), "{body}: {log}");
    }
}

/// A generic function enters any scope, in a body shared between types (dev)
/// and in a specialized one (release).
#[test]
fn a_generic_function_enters_any_scope_across_backends() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"scopes\"\n");
    w.write(
        "src/main.prvb",
        r#"
use std::lifetime::{Scope, ScopeMut};
use std::logical::ModelOf;
struct Small { v: u32 }
struct Wide { v: u64 }
struct Count { now: u32 }
impl Scope for Small {
    type Key = Nat;
    type Inside<k: Nat> = u32;
    type Held<k: Nat> = ();
    logic fn entered<k: Nat>(s: ModelOf<Self>, x: ModelOf<u32>) -> Prop { x === s.v }
    fn enter(&self) -> (k: Nat, x: u32) gives((), @(x === self.v)) { (0, self.v) }
    fn exit<k: Nat>(&self) needs(_h: ()) {}
}
impl Scope for Wide {
    type Key = ();
    type Inside<k: ()> = u64;
    type Held<k: ()> = ();
    logic fn entered<k: ()>(s: ModelOf<Self>, x: ModelOf<u64>) -> Prop { x === s.v }
    fn enter(&self) -> (k: (), x: u64) gives((), @(x === self.v)) { ((), self.v) }
    fn exit<k: ()>(&self) needs(_h: ()) {}
}
impl ScopeMut for Count {
    type Key = ();
    type Inside<k: ()> = u32;
    type Held<k: ()> = ();
    logic fn entered<k: ()>(s: ModelOf<Self>, x: ModelOf<u32>) -> Prop { x === s.now }
    fn enter(&mut self) -> (k: (), x: u32) gives((), @(x === self.now)) { ((), self.now) }
    fn exit<k: ()>(&mut self) needs(_h: ()) { self.now = self.now.wrapping_add(1u32); }
}
fn within<S: Scope>(s: &S, n: u32) -> u32 { using s as _x { n } }
fn within_mut<S: ScopeMut>(s: &mut S, n: u32) -> u32 { using s as _x { n } }
fn twice<S: Scope>(s: &S) -> u32 {
    using s as _x { using s as _y { within(&s, 2u32) } }
}
fn pair<A: Scope, B: Scope>(p: &(A, B)) -> u32 { within(&p, 1u32) }
fn nested<A: Scope>(p: &(A, (A, A))) -> u32 { within(&p, 1u32) }
fn main() -> u32 {
    let x = Small { v: 5u32 };
    let y = Wide { v: 7u64 };
    let mut n = Count { now: 4u32 };
    let a = within(&x, 10u32);
    let b = twice(&y);
    let c = within_mut(&mut n, 25u32);
    a.wrapping_add(b).wrapping_add(c).wrapping_add(n.now)
}
"#,
    );
    for backend in backends() {
        for profile in ["dev", "release"] {
            let out = w.run(&["run", "--backend", backend, "--profile", profile]);
            assert_eq!(
                out.status.code(),
                Some(42),
                "{backend} {profile}: {}",
                text(&out)
            );
        }
    }
}

/// A package declares its own scopes, with its own key and permission, and
/// another package enters them: directly, in a tuple, in generic functions,
/// and in a block left early.
#[test]
fn a_package_enters_scopes_another_declares_across_backends() {
    let w = Workspace::new();
    fs::create_dir_all(w.0.join("src")).unwrap();
    fs::create_dir_all(w.0.join("gate/src")).unwrap();
    w.write(
        "Proverb.toml",
        "[package]\nname = \"app\"\n\n[dependencies]\ngate = { path = \"gate\" }\n",
    );
    w.write("gate/Proverb.toml", "[package]\nname = \"gate\"\n");
    w.write(
        "gate/src/lib.prvb",
        r#"
use std::lifetime::{Scope, ScopeMut};
use std::logical::ModelOf;
use std::marker::{Copy, Logical, Phantom};
use std::perm::Fungible;

/// Names one visit of a gate.
#[derive(Logical, Copy)]
pub struct Visit { pub n: Nat }

/// Held while a gate is open.
#[derive(Phantom, !Discard)]
pub struct Pass<v: Visit> { _s: () }
impl<v: Visit> Fungible for Pass<v> {
    fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ }
}

/// Counts its visitors.
pub struct Gate { pub inside: u32, pub visits: u32 }
impl ScopeMut for Gate {
    type Key = Visit;
    type Inside<v: Visit> = u32;
    type Held<v: Visit> = Pass<v>;
    logic fn entered<v: Visit>(s: ModelOf<Self>, x: ModelOf<u32>) -> Prop { x === s.visits }
    fn enter(&mut self) -> (v: Visit, x: u32) gives(Pass<v>, @(x === self.visits)) {
        let was = self.visits;
        self.inside = self.inside.wrapping_add(1u32);
        self.visits = was.wrapping_add(1u32);
        let v = Visit { n: 3 };
        let pass: Pass<v> = Pass { _s: () };
        (v, was) # (pass, _)
    }
    fn exit<v: Visit>(&mut self) needs(pass: Pass<v>) {
        let Pass { _s } = pass;
        self.inside = self.inside.wrapping_sub(1u32);
    }
}
/// Can be called only while a gate is open.
pub fn admit<v: Visit>(n: u32) -> u32 needs(_pass: &Pass<v>) { n.wrapping_mul(10u32) }

/// A value read inside a scope.
pub struct Cell { pub v: u32 }
impl Scope for Cell {
    type Key = Nat;
    type Inside<k: Nat> = u32;
    type Held<k: Nat> = ();
    logic fn entered<k: Nat>(s: ModelOf<Self>, x: ModelOf<u32>) -> Prop { x === s.v }
    fn enter(&self) -> (k: Nat, x: u32) gives((), @(x === self.v)) { (0, self.v) }
    fn exit<k: Nat>(&self) needs(h: ()) { }
}
"#,
    );
    w.write(
        "src/main.prvb",
        r#"
use gate::{admit, Cell, Gate};
use std::lifetime::{Scope, ScopeMut};
fn within<S: Scope>(s: &S, n: u32) -> u32 { using s as _x { n } }
fn within_mut<S: ScopeMut>(s: &mut S, n: u32) -> u32 { using s as _x { n } }
fn both(t: &(Cell, Cell)) -> (r: u32) gives(@(r === t.1.v)) { using t as (_a, b) { b } }
fn early(g: &mut Gate, stop: bool) -> u32 {
    using g as x { if stop { return x; } }
    100u32
}
fn main() -> u32 {
    let mut g = Gate { inside: 0u32, visits: 0u32 };
    let a = using<v> &mut g as x { admit<v>(x.wrapping_add(1u32)) };   // 10
    let b = within_mut(&mut g, 5u32);                                  // 5
    let c = early(&mut g, true);                                       // 2
    let t = (Cell { v: 1u32 }, Cell { v: 7u32 });
    let d = both(&t).wrapping_add(within(&t, 4u32));                   // 11
    let e = using (&mut g, t.0) as (x, y) { x.wrapping_add(y) };       // 3 + 1
    // every visit left again, and there were four
    a.wrapping_add(b).wrapping_add(c).wrapping_add(d).wrapping_add(e)
        .wrapping_add(g.inside.wrapping_mul(50u32)).wrapping_add(g.visits)
        .wrapping_add(6u32)
}
"#,
    );
    for backend in backends() {
        for profile in ["dev", "release"] {
            let out = w.run(&["run", "--backend", backend, "--profile", profile]);
            assert_eq!(
                out.status.code(),
                Some(42),
                "{backend} {profile}: {}",
                text(&out)
            );
        }
    }
}

/// Explicit entry still checks the handle method’s Copy bound.
#[test]
fn explicit_lending_requires_copy_for_get() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"shared_get\"\n");
    let source = r#"
struct Item { n: u32 }
fn read(item: Item) -> Item { using item.lend() as r { r.get() } }
"#;
    w.write("src/lib.prvb", format!("#[derive(Copy)]{source}"));
    success(w.run(&["check"]));

    w.write("src/lib.prvb", source);
    let out = w.run(&["check"]);
    let log = text(&out);
    assert_eq!(out.status.code(), Some(1), "{log}");
    assert!(
        log.contains("P0225") && log.contains("Copy") && log.contains("get"),
        "{log}"
    );
    assert_eq!(log.matches("error[").count(), 1, "{log}");
}

#[test]
fn exclusive_lending_blocks_conflicting_access_even_without_a_binding() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"conflicts\"\n");
    for body in [
        "using x.lend_mut() { x = 2u32; }",
        "using x.lend_mut() as _ { x = 2u32; }",
        "using x.lend_mut() as mut r { let a = &mut r.deref_mut(); let b = &mut r.deref_mut(); a = 2u32; b = 3u32; }",
        "using x.lend_mut() as mut r { let a = &mut r.deref_mut(); let b = r.freeze(); a = 2u32; let _n = b.get(); }",
    ] {
        w.write(
            "src/lib.prvb",
            format!("fn bad() -> u32 {{ let mut x = 1u32; {body} x }}"),
        );
        let out = w.run(&["check"]);
        let log = text(&out);
        assert_eq!(out.status.code(), Some(1), "{body}: {log}");
        assert!(log.contains("P0307"), "{body}: {log}");
    }
}

#[test]
fn in_place_cursor_cannot_be_replaced_while_stepping_the_field() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"cursor\"\n");
    w.write(
        "src/lib.prvb",
        r#"fn conflict() {
            let mut pair = (40u32..43u32, 1u32);
            for n in &mut pair.0 {
                pair.0 = n..43u32;
                break;
            }
        }"#,
    );
    let out = w.run(&["check"]);
    let log = text(&out);
    assert_eq!(out.status.code(), Some(1), "{log}");
    assert!(log.contains("P0307") && log.contains("pair.0 ="), "{log}");
}

// Check the contract independently of Iterator's step and within laws.
// The callee sees an abstract parameter, the caller a concrete own model.
#[test]
fn nested_item_model_survives_a_generic_postcondition() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"model_relay\"\n");
    let source = r#"
use std::logical::{Model, Snap};
struct Flag { value: bool, ignored: bool }
impl Model for Flag {
    type M = bool;
    logic fn model(s: Snap<Self>) -> bool { s.value }
}
fn relay<T>(x: Option<T>) -> (y: Option<T>)
    gives(@(model!(x) === model!(y))) { x }
fn check(x: Option<Flag>) -> (y: Option<Flag>)
    gives(@(model!(x) === model!(y))) { relay(x) }
"#;
    w.write("src/lib.prvb", source);
    success(w.run(&["check"]));
    w.write("src/lib.prvb", source.replace("relay(x)", "relay(None)"));
    let out = w.run(&["check"]);
    let log = text(&out);
    assert_eq!(out.status.code(), Some(1), "{log}");
    assert!(
        log.contains("P0312") && log.contains("relay(None)"),
        "{log}"
    );
}

#[test]
fn direct_scope_calls_are_reserved_for_using() {
    check_package_case("ops-using/enter-called.reject", false, Some("P0229"));
}

/// The entries of a closure's `needs` go where the one that calls it can
/// supply them (`fn.closure.needs.type`, `fn.closure.needs.lent`).
#[test]
fn entries_that_no_call_supplies_are_refused() {
    let call = "fn call(f: |u32| -> u32) -> u32 { f(7) }\n";
    let pointer = "fn call(f: fn(u32) -> u32) -> u32 { f(7) }\n";
    let task = "use std::perm::Fungible;
trait Task {
    type N: ?Discard + Fungible;
    type M: ?Discard + Fungible;
    fn run(&self, x: u32) -> u32 needs(&Self::N, &Self::M);
}
fn call<F: Task + Discard>(f: F) -> u32 needs(&F::N, &F::M) { f.run(1) }
";
    let cases = [
        (
            call,
            "Abort",
            "P0202",
            "`call` can call this closure many times",
        ),
        (pointer, "&Abort", "P0226", "a function pointer cannot say"),
        (
            task,
            "&Abort",
            "P0202",
            "`Task::run` takes more than one type by `&`",
        ),
        (
            task,
            "&mut Abort",
            "P0202",
            "`Task::run` takes nothing by `&mut`",
        ),
    ];
    for (declared, entry, code, message) in cases {
        let w = Workspace::new();
        let main =
            format!("fn main() needs(Abort) {{ let _n = call(|x| needs({entry}) {{ x }}); }}");
        w.write("main.prvb", format!("{declared}{main}"));
        let out = w.run(&["check", "main.prvb", "--json"]);
        assert_eq!(out.status.code(), Some(1), "{}", text(&out));
        let d: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(d["code"], code, "{d}");
        assert!(d["message"].as_str().unwrap().contains(message), "{d}");
        // a pointer supplies no entry at all
        let at = if code == "P0226" { "needs(" } else { entry };
        assert_eq!(
            d["primary"]["start"],
            declared.len() + main.rfind(at).unwrap()
        );
    }
}

fn check_package_case(name: &str, executable: bool, code: Option<&str>) {
    let fixtures =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../litmus-packages");
    let w = Workspace::new();
    let fixture: Value =
        serde_json::from_slice(&fs::read(fixtures.join(format!("{name}.json"))).unwrap()).unwrap();
    let entry = proverb_testkit::package_fixture::materialize(
        &w.0.join("case"),
        fixture["entry"].as_str().unwrap(),
        &serde_json::from_value(fixture["files"].clone()).unwrap(),
    )
    .unwrap();
    let mut command = w.command(&["check", "--threads", "1", "--json"]);
    command.current_dir(entry);
    if executable {
        command.arg("--executable");
    }
    let out = command.output().unwrap();
    let Some(code) = code else {
        assert!(out.status.success(), "{name}: {}", text(&out));
        return;
    };
    assert_eq!(out.status.code(), Some(1), "{name}: {}", text(&out));
    // A fixture may also warn about an unused argument.
    let errors: Vec<_> = serde_json::Deserializer::from_slice(&out.stdout)
        .into_iter::<Value>()
        .map(Result::unwrap)
        .filter(|d| d["severity"] == "error")
        .collect();
    let [diagnostic] = errors.as_slice() else {
        panic!("{name}: expected exactly one error, got {errors:?}");
    };
    let expected = &fixture["error"];
    assert_eq!(diagnostic["code"], code, "{name}: {diagnostic}");
    assert!(
        std::path::Path::new(diagnostic["file"].as_str().unwrap())
            .ends_with(expected["path"].as_str().unwrap()),
        "{name}: {diagnostic}"
    );
    assert!(
        diagnostic["message"]
            .as_str()
            .unwrap()
            .contains(expected["contains"].as_str().unwrap()),
        "{name}: {diagnostic}"
    );
}

#[test]
fn chapter13_abort_borrows_the_root_only_for_the_bang_form() {
    let w = Workspace::new();
    let check = |source: &str| {
        w.write("main.prvb", source);
        w.run(&["check", "main.prvb", "--json"])
    };
    success(check(
        "fn abort() -> u32 { 7 } fn ordinary() -> u32 { abort() }",
    ));
    success(check("fn stop() needs(&Abort) { abort!() }"));
    success(check("fn stop() -> u32 needs(Abort) { abort!(); }"));
    for needs in ["", " needs(&Heap)"] {
        let source = format!("fn bad(){needs} {{ abort!() }}");
        let out = check(&source);
        assert_eq!(out.status.code(), Some(1), "{source}: {}", text(&out));
        let d: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(d["code"], "P0224", "{source}: {d}");
        assert_eq!(d["primary"]["start"], source.find("abort!").unwrap());
        assert!(
            d["message"]
                .as_str()
                .unwrap()
                .contains("no local of type `Abort`")
        );
        assert!(
            d["help"][0]["text"]
                .as_str()
                .unwrap()
                .contains("this function's `needs`")
        );
    }
}

#[test]
fn chapter13_locates_false_computations_in_logical_definitions() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        "logic fn wrong() -> @(2 === 3) {
    prove!(2 === 3) by compute
}
fn main() {}",
    );
    let out = w.run(&["check", "main.prvb", "--json"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    let d: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(d["code"], "P0312", "{d}");
    assert_eq!(d["primary"]["line"], 2, "{d}");
    assert_eq!(d["message"], "cannot prove 2 === 3 by compute");
}

/// The chain takes 57 of the 64 facts `linear` reads. What the snapshots say
/// of the models would be eight more, so `linear` first runs without them.
#[test]
fn equations_of_snapshots_do_not_crowd_out_what_linear_reads() {
    let list =
        |n: usize, item: &dyn Fn(usize) -> String| (0..n).map(item).collect::<Vec<_>>().join(", ");
    let w = Workspace::new();
    w.write(
        "example.prvb",
        format!(
            "fn f({}, {})\n    needs({}, {})\n{{\n    prove!(x0 < x57);\n}}\n",
            list(58, &|i| format!("x{i}: u32")),
            list(8, &|i| format!("y{i}: u32")),
            list(57, &|i| format!("@(x{i} < x{})", i + 1)),
            list(8, &|i| format!("@(snap!(y{i}) === snap!(x{i}))")),
        ),
    );
    success(w.run(&["check", "example.prvb"]));
}

/// The arm's own equation `snap!(r) === Ok(i)` is one of snapshots. When each
/// subgoal read it again, the work doubled at every level below the hole, and
/// rejecting this false claim took ten times as long.
#[test]
fn equations_of_snapshots_are_read_once_in_a_search() {
    let w = Workspace::new();
    w.write(
        "example.prvb",
        "use std::logical::{Model, ModelOf};
use std::result::Result;

trait Order: Model {
    logic fn le(a: ModelOf<Self>, b: ModelOf<Self>) -> Prop;
}

fn after<T: ?Discard + Order>(s: &[T], x: &T, r: Result<usize, usize>)
    needs(
        @(match r {
            Ok(i) => i < s.len()
                && (forall |k: Nat| i < k ==> k < s.len() ==> !T::le(s[k], x)),
            Err(i) => i <= s.len()
                && (forall |k: Nat| k < i ==> k < s.len() ==> !T::le(x, s[k]))
                && (forall |k: Nat| i <= k ==> k < s.len() ==> !T::le(s[k], x)),
        }),
    )
{
    match r {
        Ok(i) => {
            prove!(forall |k: Nat| i < k ==> k < s.len() ==> T::le(x, s[k]));
        },
        Err(_) => {},
    }
}
",
    );
    let out = w.run(&["check", "example.prvb"]);
    assert!(!out.status.success());
    assert!(text(&out).contains("P0312"), "{}", text(&out));
}

#[test]
fn chapter13_decided_examples_with_current_model_and_move_rules() {
    let w = Workspace::new();
    let check = |src: &str| {
        w.write("example.prvb", src);
        w.run(&["check", "--json", "example.prvb"])
    };
    let opt = include_str!("../../../../litmus/logic-hole/constructor-facts.accept.prvb");
    // Owner decision 8 (M1-134): the example states its model relation and
    // its implementation admits only what the declaration does. Undoing
    // either migration brings back its obligation, reported alone.
    let check_requirements = |src: &str, expected: &[&str]| {
        let out = check(src);
        assert_eq!(out.status.code(), Some(1), "{}", text(&out));
        let diagnostics = serde_json::Deserializer::from_slice(&out.stdout)
            .into_iter::<Value>()
            .collect::<Result<Vec<_>, _>>()
            .unwrap();
        assert_eq!(diagnostics.len(), expected.len(), "{diagnostics:?}");
        for requirement in expected {
            assert!(
                diagnostics.iter().any(|d| d["code"] == "P0225"
                    && d["message"]
                        .as_str()
                        .is_some_and(|m| m.contains(requirement))),
                "missing {requirement} in {diagnostics:?}"
            );
        }
    };
    let migrated = opt.replace(
        "#[model(derive(PartialEquiv))]",
        "#[derive(Model(derive(PartialEquiv)))]",
    );
    let migrated = format!("use std::logical::PartialEquiv;\n{migrated}");
    let opt = migrated.as_str();
    let underived = opt
        .trim_start_matches("use std::logical::PartialEquiv;\n")
        .replace("#[derive(Model(derive(PartialEquiv)))]\n", "");
    let unbounded = opt.replace("impl<T: PartialEq>", "impl<T: ?Discard + PartialEq>");
    assert_ne!(underived, opt);
    assert_ne!(unbounded, opt);
    success(check(opt));
    check_requirements(&underived, &["PartialEquiv"]);
    check_requirements(&unbounded, &["Discard"]);
    check_requirements(
        &underived.replace("impl<T: PartialEq>", "impl<T: ?Discard + PartialEq>"),
        &["PartialEquiv", "Discard"],
    );

    let matched =
        include_str!("../../../../litmus/core-case-consume/generic-enum-matched.reject.prvb");
    success(check(matched));
    let moved = check(&matched.replace("    }\n}", "    }\n    let again = m;\n}"));
    assert_eq!(moved.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&moved.stdout).lines().any(|line| {
        let d: Value = serde_json::from_str(line).unwrap();
        d["code"] == "P0310" && d["primary"]["line"] == 12
    }));
}

#[test]
fn chapter13_anonymous_call_facts_end_at_the_block() {
    let w = Workspace::new();
    let check = |body: &str| {
        w.write(
            "main.prvb",
            format!("fn keep(n:u32)->(r:u32) gives(@(r === n)) {{ n }}\nfn main() {{\n{body}\n}}"),
        );
        w.run(&["check", "--json", "main.prvb"])
    };
    success(check(
        "let x = keep(7); { prove!(x === 7); }; prove!(x === 7);",
    ));
    success(check("let mut x = 7; { x = keep(8); prove!(x === 8); };"));
    for n in [7, 8] {
        let out = check(&format!(
            "let mut x = 7; {{ x = keep(8); }};\nprove!(x === {n});"
        ));
        assert_eq!(out.status.code(), Some(1), "{}", text(&out));
        let diag: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(diag["code"], "P0312");
        assert_eq!(diag["primary"]["line"], 4);
    }
}

#[test]
fn chapter13_publishes_c_functions_layouts_and_aliases() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        r#"
#[derive(Copy)] pub extern struct Word { pub value: u32 }
#[derive(Copy)] pub extern struct Spare { pub flag: bool }
pub extern type Count = u32;
pub extern type RawWord = Word;
extern fn internal(n:u32)->u32 { n }
pub extern fn echo(w:Word)->Word { w }
pub extern fn answer()->Count { internal(42) }
fn main() -> u32 { answer() }
"#,
    );
    success(w.run(&["build", "--emit", "header", "main.prvb", "-o", "api.h"]));
    let header = fs::read_to_string(w.0.join("api.h")).unwrap();
    for published in ["Word", "Spare", "Count", "RawWord", "answer(", "echo("] {
        assert!(header.contains(published), "{header}");
    }
    assert!(!header.contains("internal("), "{header}");
    for backend in backends() {
        let out = w.run(&["run", "--backend", backend, "main.prvb"]);
        assert_eq!(out.status.code(), Some(42), "{}", text(&out));
    }
}

#[test]
fn chapter13_entry_may_discard_only_checked_logical_guarantees() {
    let w = Workspace::new();
    let check = |prop: &str| {
        w.write(
            "main.prvb",
            format!("fn main() -> (r:u32) gives(@(r === {prop})) {{ 42 }}"),
        );
        w.run(&["check", "--executable", "main.prvb"])
    };
    success(check("42"));
    let wrong = check("41");
    assert!(
        !wrong.status.success() && text(&wrong).contains("P0312"),
        "{}",
        text(&wrong)
    );
}

#[test]
fn logical_reads_observe_exclusive_reborrows() {
    let w = Workspace::new();
    let check = |body: &str| {
        w.write("main.prvb",format!("fn change(mut n: u32) {{ let old = snap!(n); let outer = &mut n; let inner = &mut outer; inner = 42u32; {body} }}"));
        w.run(&["check", "main.prvb"])
    };
    success(check("prove!(old === old); prove!(inner === 42);"));
    for held in ["outer", "n"] {
        let out = check(&format!("prove!({held} === {held});"));
        assert_eq!(out.status.code(), Some(1), "{}", text(&out));
        assert!(text(&out).contains("P0307"), "{}", text(&out));
    }
}

#[test]
fn byte_string_escapes_are_checked_and_storage_is_immutable() {
    let w = Workspace::new();
    for (source, code, snippet) in [
        (
            r#"fn count(b: &[u8]) -> usize { b.len() }
fn bad() -> usize { count(b"abc\xZ2") }
"#,
            "P0003",
            r"\xZ2",
        ),
        (
            r#"fn touch(b: &mut [u8]) {
    if b.len() > 0 {
        b[0] = 4;
    }
}
fn bad() { touch(&mut b"abc"); }
"#,
            "P0220",
            r#"b"abc""#,
        ),
    ] {
        w.write("main.prvb", source);
        let out = w.run(&["check", "main.prvb", "--json"]);
        let errors = String::from_utf8_lossy(&out.stdout);
        assert!(!out.status.success(), "{errors}");
        let diagnostic: Value = serde_json::from_str(errors.lines().next().unwrap()).unwrap();
        assert_eq!(diagnostic["code"], code, "{errors}");
        let span = &diagnostic["primary"];
        let at = source.find(snippet).unwrap();
        assert_eq!(span["start"], at);
        assert_eq!(span["end"], at + snippet.len());
    }
}

#[test]
fn infer_logic_arguments_from_both_fields_of_a_stated_equality() {
    let w = Workspace::new();
    let args = ["check", "main.prvb"];
    let source = r#"use std::logical::{Equiv, ExactEquiv, exact};
struct Pair<T: Copy> { x: T, y: T }
logic fn from_fields(p: Pair<Nat>, h: @(p.x == p.y)) -> @(p.x === p.y) {
    exact(h)
}
logic fn generic<T: Copy + ExactEquiv>(p: Pair<T>, h: @(p.x == p.y)) -> @(p.x === p.y) {
    exact(h)
}
"#;
    w.write("main.prvb", source);
    success(w.run(&args));

    // The selected type comes from the fields. It does not let the
    // requested result choose a different order or a different receiver.
    for wrong in [
        source.replacen("p.x === p.y", "p.y === p.x", 1),
        source
            .replace("p: Pair<Nat>,", "p: Pair<Nat>, q: Pair<Nat>,")
            .replacen("p.x === p.y", "q.x === q.y", 1),
    ] {
        w.write("main.prvb", wrong);
        let out = w.run(&args);
        let errors = text(&out);
        assert!(
            !out.status.success() && errors.contains("P0312"),
            "{errors}"
        );
    }
    w.write(
        "main.prvb",
        source.replace("Copy + ExactEquiv", "Copy + Equiv"),
    );
    let out = w.run(&args);
    let errors = text(&out);
    assert!(
        !out.status.success() && errors.contains("P0225") && errors.contains("ExactEquiv"),
        "{errors}"
    );
}

#[test]
fn infer_logic_arguments_from_bare_and_parenthesized_local_propositions() {
    let w = Workspace::new();
    let args = ["check", "main.prvb"];
    let declarations = r#"logic fn bare<p: Prop>(h: @p) -> @p { h }
logic fn grouped<p: Prop>(h: @(p)) -> @(p) { h }
"#;
    let clients = r#"logic fn aa(v: Prop, h: @v) -> @v { bare(h) }
logic fn ab(v: Prop, h: @v) -> @v { grouped(h) }
logic fn ba(v: Prop, h: @(v)) -> @v { bare(h) }
logic fn bb(v: Prop, h: @(v)) -> @v { grouped(h) }
logic fn shadow(v: Prop, h: @v) -> @v {
    let v: Prop = false;
    let _use = v;
    bare(h)
}
"#;
    w.write("main.prvb", format!("{declarations}{clients}"));
    success(w.run(&args));
    w.write(
        "main.prvb",
        format!("{declarations}logic fn missing(v: Prop) -> @v {{ bare(_) }}"),
    );
    let out = w.run(&args);
    let errors = text(&out);
    assert!(
        !out.status.success() && errors.contains("P0281"),
        "{errors}"
    );
}

#[test]
fn infer_logic_arguments_from_either_spelling_of_a_declared_proposition() {
    let w = Workspace::new();
    let source = r#"prop Run(a: Nat, b: Nat) {
    Same => { a === b }
}
logic fn evidence<p: Prop>(h: @(p)) -> @(p) { h }
logic fn whole(x: Nat, y: Nat, h: @Run(x, y)) -> @(Run(x, y)) { evidence(h) }
logic fn join<a: Nat, b: Nat, c: Nat>(
    ab: @Run(a, b), bc: @(Run(b, c)),
) -> @Run(a, c) {
    let Run::Same @ left = ab;
    let Run::Same @ right = bc;
    Run::Same @ (std::logical::trans(left, right))
}
logic fn same(x: Nat, y: Nat, z: Nat, p: @Run(x, y), q: @(Run(y, z))) -> @Run(x, z) {
    join(p, q)
}
logic fn mixed(x: Nat, y: Nat, t: Nat, z: Nat,
               p: @(Run(x, y)), q: @Run(t, z), h: @(t === y)) -> @Run(x, z) {
    join(p, q)
}
"#;
    let args = ["check", "main.prvb"];
    w.write("main.prvb", source);
    success(w.run(&args));

    // Arguments under a different proposition cannot determine a.
    let other = source.replace("p: @Run(x, y)", "p: @Other(x, y)");
    let other = format!("prop Other(a: Nat, b: Nat) {{ Same => {{ a === b }} }}\n{other}");
    for different in [
        other.clone(),
        other
            .replace("@Run(a, b)", "@(Run(a, b))")
            .replace("@Other(x, y)", "@(Other(x, y))"),
    ] {
        w.write("main.prvb", different);
        let out = w.run(&args);
        let errors = text(&out);
        assert!(
            !out.status.success() && errors.contains("P0281"),
            "{errors}"
        );
    }

    // The two occurrences of b still require evidence that t equals y.
    w.write("main.prvb", source.replace(", h: @(t === y)", ""));
    let out = w.run(&args);
    let errors = text(&out);
    assert!(!out.status.success(), "{errors}");
    assert!(
        errors.contains("P0312") && !errors.contains("P0281"),
        "{errors}"
    );
}

#[test]
fn nested_explicit_proofs_must_establish_the_outer_proposition() {
    let w = Workspace::new();
    let check = |proof: &str| {
        w.write(
            "main.prvb",
            format!("fn f(n: u32) {{ prove!(n === n) by {proof}; }}"),
        );
        w.run(&["check", "main.prvb"])
    };
    success(check("prove!(n === n)"));
    let wrong = check("prove!(0 === 0)");
    assert_eq!(wrong.status.code(), Some(1), "{}", text(&wrong));
    assert!(text(&wrong).contains("P0200"), "{}", text(&wrong));
}

#[test]
fn partial_move_diagnostics_identify_the_failed_obligation() {
    let w = Workspace::new();
    for (page, code, message) in [
        (
            include_str!("../../../../diagnostics/P0304.md"),
            "P0304",
            "this value is missing a field that was moved out",
        ),
        (
            include_str!("../../../../diagnostics/P0305.md"),
            "P0305",
            "the paths reaching this point disagree about which values have been moved",
        ),
        (
            include_str!("../../../../diagnostics/P0306.md"),
            "P0306",
            "a mutable argument is missing a value when this function returns",
        ),
    ] {
        for (kind, reject) in [(format!("reject {code}"), true), ("check".into(), false)] {
            let (_, block) = page.split_once(&format!("```proverb {kind}\n")).unwrap();
            w.write("case.prvb", block.split_once("```").unwrap().0);
            let out = w.run(&["check", "case.prvb"]);
            if reject {
                assert_eq!(out.status.code(), Some(1), "{code}: {}", text(&out));
                assert!(
                    text(&out).contains(&format!("error[{code}]: {message}\n")),
                    "{}",
                    text(&out)
                );
            } else {
                success(out);
            }
        }
    }
}

#[test]
fn accessor_fact_timing_is_a_caller_dependency() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"suite\"\n");
    let command = w.command(&[
        "test",
        "--session",
        "--release",
        "--timings",
        "--verify-incremental",
    ]);
    let (mut child, mut request) = live_session(command, w.0.join("stderr"));
    for fact in ["out === p", "final!(out) === final!(p)", "out === p"] {
        w.write(
            "src/lib.prvb",
            format!(
                r#"
            fn view(p: &mut u32) -> (out: &mut u32) gives(@({fact})) {{ p }}
            fn caller() -> u32 {{
                let mut n = 7u32;
                {{ let value = &mut view(&mut n); value = 42u32; }}
                n
            }}
            #[test] fn report() -> Result<(), u32> {{
                if caller() == 42u32 {{ Ok(()) }} else {{ Err(0u32) }}
            }}
        "#
            ),
        );
        let (events, done) = request();
        assert_eq!(done["success"], true, "{events:?}");
        let stages = done["stages"].as_array().unwrap();
        assert!(
            stages.iter().any(|s| s["stage"] == "verify-elaboration"),
            "{stages:?}"
        );
        assert_eq!(
            revision_counts(stages, "elaborated-decl")[1],
            (0, 2),
            "{fact}"
        );
    }
    drop(request);
    assert!(child.wait().unwrap().success());
}

/// Checks each example of `litmus-packages/<topic>` as a package, or those
/// of a folder whose names begin as `<folder>/<name>` says, but not those
/// the parser does not read and those `pending`: an accepted one checks,
/// and a rejected one stops with its expected text in the first error.
/// Returns how many were checked.
fn packages_reach_their_verdicts(topic: &str, pending: &[&str]) -> usize {
    let (topic, start) = topic.split_once('/').unwrap_or((topic, ""));
    let fixtures = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../litmus-packages")
        .join(topic);
    let mut paths: Vec<_> = fs::read_dir(&fixtures)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "json"))
        .filter(|p| {
            p.file_name()
                .is_some_and(|n| n.to_string_lossy().starts_with(start))
        })
        .collect();
    paths.sort();
    let check = |path: &std::path::Path| -> Option<Result<(), String>> {
        let name = path.file_name().unwrap().to_string_lossy().to_string();
        let fixture: Value = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
        if fixture.get("unparsed").is_some() || pending.contains(&name.as_str()) {
            return None;
        }
        let w = Workspace::new();
        let entry = proverb_testkit::package_fixture::materialize(
            &w.0.join("case"),
            fixture["entry"].as_str().unwrap(),
            &serde_json::from_value(fixture["files"].clone()).unwrap(),
        )
        .unwrap();
        let mut command = w.command(&["check", "--threads", "1", "--json"]);
        command.current_dir(entry);
        let out = command.output().unwrap();
        if name.ends_with(".accept.json") {
            return Some(if out.status.success() {
                Ok(())
            } else {
                Err(format!(
                    "{name}: {}{}",
                    String::from_utf8_lossy(&out.stdout),
                    text(&out)
                ))
            });
        }
        if out.status.code() != Some(1) {
            return Some(Err(format!("{name}: {}", text(&out))));
        }
        let stdout = String::from_utf8_lossy(&out.stdout);
        let first = stdout
            .lines()
            .filter_map(|l| serde_json::from_str::<Value>(l).ok())
            .find(|d| d["severity"] != "warning");
        let expected = fixture["error"]["contains"].as_str().unwrap();
        Some(match first {
            Some(d) if d.to_string().contains(expected) => Ok(()),
            other => Err(format!("{name}: expected `{expected}` in {other:?}")),
        })
    };
    let results: Vec<_> = std::thread::scope(|scope| {
        paths
            .chunks(paths.len().div_ceil(8))
            .map(|chunk| {
                scope.spawn(move || chunk.iter().filter_map(|p| check(p)).collect::<Vec<_>>())
            })
            .collect::<Vec<_>>()
            .into_iter()
            .flat_map(|h| h.join().unwrap())
            .collect()
    });
    let failures: Vec<_> = results.iter().filter_map(|r| r.as_ref().err()).collect();
    assert!(failures.is_empty(), "{failures:#?}");
    results.len()
}

/// RFC 0159 permits the two cases with a member's own logical
/// parameter to remain pending while they stop at P0300.
#[test]
fn type_level_packages_reach_their_verdicts() {
    let pending = [
        "member-parameter.accept.json",
        "member-parameter-at-record.reject.json",
    ];
    assert_eq!(packages_reach_their_verdicts("type-levels", &pending), 18);
}

/// Owner decision 10: the source prelude stays fixed, so the proof-slot
/// examples import `pow2`, and each names its library root. Every
/// example the parser reads is checked as a package: an accepted one
/// checks, and a rejected one stops at its intended obligation, the
/// text it expects in the first error's message or help (M1-130).
#[test]
fn proof_slot_packages_reach_their_decided_verdicts() {
    assert_eq!(packages_reach_their_verdicts("proof-slots", &[]), 42);
}

/// The examples of proof strategies (RFC 0101), each checked the same way.
#[test]
fn proof_strategy_packages_reach_their_verdicts() {
    assert_eq!(packages_reach_their_verdicts("proof-strategies", &[]), 70);
}

/// The examples of `x.*` (RFC 0148), each checked the same way. An unsized
/// type argument is not refused yet anywhere (`gen.unsized`).
#[test]
fn deref_packages_reach_their_verdicts() {
    let pending = [
        // an element of a constant, read in place (RFC 0138, step 3)
        "constant.accept.json",
        // which type parameters stand for an unsized type (P0263)
        "target-size.reject.json",
    ];
    assert_eq!(packages_reach_their_verdicts("deref", &pending), 38);
}

/// The examples of RFC 0229. Those pending need the part of it that is not
/// built, or a reference as a type (RFC 0227).
#[test]
fn packages_that_follow_as_rust_does_reach_their_verdicts() {
    let pending = [
        // `ops.deref.coerce`
        "argument-follows.accept.json",
        "assignment-follows.accept.json",
        "by-value.reject.json",
        "computed-in-a-let.accept.json",
        "exclusive-as-shared-follows.accept.json",
        "exclusive-follows.accept.json",
        "expected-result-decides.accept.json",
        "leads-to-itself-at-an-argument.reject.json",
        "let-follows.accept.json",
        // `ops.deref.operand`
        "arithmetic-through-two.reject.json",
        "operand.reject.json",
        // `ops.deref.trait.shows`
        "default-not-opened-generically.reject.json",
        "ever-larger-types.reject.json",
        "fact-through-a-dot.accept.json",
        "implemented-as-in-rust.accept.json",
        "leads-to-itself.reject.json",
        "nearest-member-first.accept.json",
        "nothing-known-without-shows.reject.json",
        // `.*` is still read
        "postfix.reject.json",
        // `&'a T` as a type
        "reference-implements-too.accept.json",
    ];
    assert_eq!(
        packages_reach_their_verdicts("deref-as-in-rust", &pending),
        9
    );
}

/// The examples of what a loop forgets (RFC 0132), each checked the same
/// way. Those in `loop-labels` that it does not decide are of RFC 0097, which
/// is not built.
#[test]
fn loop_write_packages_reach_their_verdicts() {
    assert_eq!(packages_reach_their_verdicts("loop-writes", &[]), 12);
    let labels = [
        "character-value.accept.json",
        "lifetime.reject.json",
        "while-else-never-ends.reject.json",
    ];
    assert_eq!(packages_reach_their_verdicts("loop-labels", &labels), 5);
}

/// A write on a path that leaves counts neither at the top of a loop nor at
/// the end of an `if`, for one field of a struct as for a local, and also
/// where the place was written before (`elab.loop.writes`, `elab.join`).
#[test]
fn a_write_on_a_path_that_leaves_forgets_no_other_field_or_earlier_write() {
    let source = "\
struct Two { a: u32, b: u32 }

fn small(m: u32) needs(@(m < 2)) { let _m = m; }

pub fn field(c: bool) {
    let mut t = Two { a: 0, b: 0 };
    let mut i = 0u32;
    while i < 3 {
        small(t.a);
        if c { t.a = 9; let _x = t.a; return; }
        t.b = 9;
        i = i + 1;
    }
    small(t.a);
}

pub fn earlier(c: bool, d: bool) {
    let mut m = 9u32;
    m = m - 8;
    if c {
        if d { m = 7; let _x = m; return; }
    }
    small(m);
}
";
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"leaves\"\n");
    w.write("src/lib.prvb", source);
    let out = w.run(&["check"]);
    assert!(out.status.success(), "{}", text(&out));

    // the pass that comes back writes the field, the one that leaves another
    let repeats = source.replace("t.b = 9;", "t.a = 9;").replace(
        "if c { t.a = 9; let _x = t.a; return; }",
        "if c { t.b = 9; let _x = t.b; return; }",
    );
    w.write("src/lib.prvb", &repeats);
    let out = w.run(&["check"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(text(&out).contains("lib.prvb:9:9"), "{}", text(&out));
}

/// The laws that a derive writes prove themselves on types of each shape,
/// and with a field whose relation is weaker, the error is at the derive.
#[test]
fn derived_laws_are_proved_for_each_shape() {
    let source = include_str!("../../elab/tests/derived-relations.prvb");
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"shapes\"\n");
    w.write("src/lib.prvb", source);
    let out = w.run(&["check"]);
    assert!(out.status.success(), "{}", text(&out));

    let weaker = source.replace(
        "#[derive(Logical, Copy, PartialEquiv, Equiv, ExactEquiv)]\nstruct Pair",
        "#[derive(Logical, Copy, PartialEquiv, Equiv)]\nstruct Pair",
    );
    assert_ne!(weaker, source);
    w.write("src/lib.prvb", weaker);
    let out = w.run(&["check"]);
    let errors = text(&out);
    assert!(!out.status.success(), "{errors}");
    for part in [
        "`Pair` does not implement `ExactEquiv`",
        "this is in the `ExactEquiv` implementation derived for `Mixed`",
    ] {
        assert!(errors.contains(part), "{part}: {errors}");
    }
}

/// RFC 0136.
#[test]
fn place_tuple_packages_reach_their_verdicts() {
    assert_eq!(packages_reach_their_verdicts("place-tuples", &[]), 9);
}

/// RFC 0123. Closures that keep what they borrow are not built.
#[test]
fn closure_list_packages_reach_their_verdicts() {
    // refused, with the older wording of today's rule for stored closures
    let pending = ["stored-exclusive.reject.json"];
    assert_eq!(packages_reach_their_verdicts("closure-lists", &pending), 25);
}

/// RFC 0133.
#[test]
fn closure_needs_packages_reach_their_verdicts() {
    let pending = [
        // refused, with messages that don't name the condition or the type
        "fact-not-of-the-method.reject.json",
        "lent-while-used.reject.json",
        // a closure as the subject of a `match`, or in an `Option`
        "match-on-a-closure.accept.json",
        "key-leaves.reject.json",
        // one local closure as a closure type and as a trait's implementation
        "one-closure-two-ways.accept.json",
    ];
    assert_eq!(packages_reach_their_verdicts("closure-needs", &pending), 19);
}

/// RFC 0145.
#[test]
fn using_period_packages_reach_their_verdicts() {
    let pending = [
        // refused: an implementation writes out only its own trait's logic
        // functions, not those of its key (`gen.trait.contract.restate`)
        "a-period-of-its-own.accept.json",
    ];
    assert_eq!(packages_reach_their_verdicts("using-period", &pending), 13);
}

/// The examples of arrays lent whole (RFC 0106), each checked the same way.
#[test]
fn whole_view_packages_reach_their_verdicts() {
    assert_eq!(packages_reach_their_verdicts("whole-view", &[]), 23);
}

/// Strategies over the members of traits and of types. With one arm of
/// `join` wrong, what follows from it is no longer found, and the error
/// says what was tried and what was known.
#[test]
fn strategies_prove_what_a_types_members_say() {
    let source = include_str!("../../elab/tests/proof-strategies.prvb");
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"states\"\n");
    w.write("src/main.prvb", source);
    let out = w.run(&["check"]);
    assert!(out.status.success(), "{}", text(&out));

    let wrong = source.replace(
        "State::Empty => State::Ended,",
        "State::Empty => State::Conflict,",
    );
    assert_ne!(wrong, source);
    w.write("src/main.prvb", wrong);
    let out = w.run(&["check"]);
    let errors = text(&out);
    assert!(!out.status.success(), "{errors}");
    for part in [
        "P0312",
        "`search` could not prove `valid(join(State::Ended, f))`",
        "`f === State::Empty || f === State::Live || f === State::Ended || f === State::Conflict`",
        "`valid(join(State::Live, f))`",
    ] {
        assert!(errors.contains(part), "{part}: {errors}");
    }

    // in the condition of a declared proposition
    let wrong = source.replace("_h: @(n < n + 1)", "_h: @(n < n)");
    assert_ne!(wrong, source);
    w.write("src/main.prvb", wrong);
    let out = w.run(&["check"]);
    let errors = text(&out);
    assert!(!out.status.success(), "{errors}");
    let line = "below(n, prove!(_) by";
    for part in ["P0312", "`search` could not prove `n < n`", line] {
        assert!(errors.contains(part), "{part}: {errors}");
    }
}

/// A strategy reads the fields of run-time structs and of tuples, also of
/// what a call gives, and its errors write them as the program does.
#[test]
fn strategies_read_the_fields_of_values() {
    let source = include_str!("../../elab/tests/strategy-fields.prvb");
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"fields\"\n");
    w.write("src/main.prvb", source);
    let out = w.run(&["check"]);
    assert!(out.status.success(), "{}", text(&out));

    let cases: [((&str, &str), &[&str]); 10] = [
        (
            ("    s.at.line === 4\n", "    s.at.line === 5\n"),
            &[
                "`check` could not prove `s.at.line === 5`",
                "`s.from === 3 && s.at.line === 4`",
            ],
        ),
        (
            (
                "g.open(names!(line_of)).substitute().check()",
                "g.open(names!(line_of)).check()",
            ),
            &["`check` could not prove `same(s).at.line === n`"],
        ),
        (
            ("pair(a, b).1 === b)", "pair(a, b).1 === a)"),
            &["`check` could not prove `a === a && b === a`"],
        ),
        (
            ("swapped(p) === (p.1, p.0)", "swapped(p) === (3, p.0)"),
            &["`check` could not prove `(p.1, p.0) === (3, p.0)`"],
        ),
        (
            ("(p.0)(4) === p.1\n", "(p.0)(4) === 1\n"),
            &["`search` could not prove `(p.0)(4) === 1`"],
        ),
        (
            ("held<T>(h).count === h.count\n", "held<T>(h).count === 1\n"),
            &["`check` could not prove `h.value === h.value && h.count === 1`"],
        ),
        (
            (
                "even(e).at.line === n\n) {\n    prove!(_) by |g: Goal| g.open",
                "even(e).a === n\n) {\n    prove!(_) by |g: Goal| g.open",
            ),
            &["`check` could not prove `e.a === n`", "`e.at.line === n`"],
        ),
        (
            (
                "g.open(names!(line, deep)).check()",
                "g.open(names!(line)).check()",
            ),
            &["`check` could not prove `deep(s) === s.at.line`"],
        ),
        (
            (
                "g.search(names!(pen_grey, grey))",
                "g.open(names!(pen_grey)).check()",
            ),
            &["`check` could not prove `grey(p.shade) === 0`"],
        ),
        (
            (
                "_from: @(same(snap!(s)).from ===",
                "_from: @(same(snap!(s)).at.line ===",
            ),
            &[
                "`check` could not prove `s.at.line === s.from`",
                "`same(s).at.line === s.at.line`",
            ],
        ),
    ];
    for ((right, wrong), says) in cases {
        let wrong = source.replace(right, wrong);
        assert_ne!(wrong, source);
        w.write("src/main.prvb", wrong);
        let out = w.run(&["check"]);
        let errors = text(&out);
        assert!(!out.status.success(), "{errors}");
        for part in says.iter().chain(&["P0312"]) {
            assert!(errors.contains(part), "{part}: {errors}");
        }
    }
}

/// The steps of a strategy write out the model of a run-time value, for an
/// enum by a test of each variant. The proof that they find names it again:
/// written out in every place, it made Core several times larger.
#[test]
fn a_strategys_proof_names_the_models_of_values() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        r#"use std::logical::ModelOf;
use std::proof::Goal;

#[derive(Copy)]
struct Span { from: u32, to: u32 }

#[derive(Copy)]
enum Item { Gap, At(u32) }

logic fn start(s: ModelOf<Span>) -> Nat {
    s.from
}

logic fn place(i: ModelOf<Item>) -> Nat {
    match i { Item::Gap => 0, Item::At(n) => n }
}

fn read(s: Span, i: Item) -> ()
gives(@(start(s) === s.from), @(place(i) === unfold!(place(i))))
{
    let _a: @(start(s) === s.from) = prove!(_) by |g: Goal| g.open(names!(start)).check();
    let _b: @(place(i) === unfold!(place(i))) =
        prove!(_) by |g: Goal| g.open(names!(place)).check();
}

fn main() {}
"#,
    );
    let out = success(w.run(&["elab", "--core", "main.prvb"]));
    let core: Value = serde_json::from_slice(&out.stdout).unwrap();
    let bodies = core["program"]["bodies"].to_string();
    // what the steps opened, and the values it is about
    for name in [
        "$unfold equation main::place",
        "Item.model.rec",
        "\"model\"",
    ] {
        assert!(bodies.contains(name), "{name}: {bodies}");
    }
    // a model of a struct and of an enum, written out
    for name in ["Span.model.mk", "Bool.rec"] {
        assert!(!bodies.contains(name), "{name}: {bodies}");
    }
}

#[test]
fn strategy_errors_name_current_values_read_in_the_goal() {
    let w = Workspace::new();
    for (source, want) in [
        (
            r#"fn get(n: usize) -> Option<usize> { Some(n) }
fn f(x: usize, y: usize) {
    if let Some(a) = get(x) {
        if let Some(b) = get(y) {
            prove!(a + x <= b || b + y <= a) by search;
        }
    }
}"#,
            "a + x <= b || b + y <= a",
        ),
        (
            r#"fn write(_out: &mut [u8]) {}
fn f(out: &mut [u8]) {
    write(&mut out);
    prove!(forall |i: Nat| i < out.len() ==> out[i] === 0) by search;
}"#,
            "could not prove `forall |i: Nat| i < List::length(out) ==> out[i] === 0`",
        ),
        (
            r#"fn get(n: usize) -> Option<usize> { Some(n) }
fn other(x: usize, y: usize) {
    if let Some(a) = get(x) {
        if let Some(b) = get(y) {
            if a < b {
                prove!(a === 7) by search;
            }
        }
    }
}"#,
            "known here: `a < b`",
        ),
        (
            r#"fn step(a: &mut usize) gives(@(final!(a) < 15)) { a = 10; }
fn f(mut n: usize) needs(@(n < 5)) {
    step(&mut n);
    prove!(n < 5) by search;
}"#,
            "known here: `n < 15`, `n (earlier) < 5`",
        ),
        (
            r#"fn previous(mut count: usize) {
    if count < 10 {
        count = 17;
        prove!(count === 0) by search;
    }
}"#,
            "known here: `count (earlier) < 10`",
        ),
        (
            r#"fn two(out: &[u8]) {
    prove!(forall |left: Nat, right: Nat| left < out.len() ==> right < out.len() ==> out[left] === out[right]) by search;
}"#,
            "forall |left: Nat| forall |right: Nat| left < List::length(out) ==> right < List::length(out) ==> out[left] === out[right]",
        ),
        (
            r#"logic fn foo(x: Nat) -> @(forall |index: Nat| index < x) {
    prove!(forall |index: Nat| index < x) by search
}"#,
            "could not prove `forall |index: Nat| index < x`",
        ),
        (
            r#"fn get(n: usize) -> Option<usize> { Some(n) }
fn f(x: usize) {
    if let Some(item) = get(x) {
        if item < x { prove!(x === 7) by search; }
    }
}"#,
            "known here: `item < x`",
        ),
        (
            r#"use std::proof::Goal;
logic fn lemma(x: Nat) -> @(forall |offset: Nat| offset < x) {
    prove!(forall |offset: Nat| offset < x) by |g: Goal| g.intro(|h: Goal| h.check())
}"#,
            "could not prove `offset < x`",
        ),
    ] {
        w.write("main.prvb", source);
        for json in [false, true] {
            let mut args = vec!["check", "main.prvb", "--verify-incremental"];
            if json {
                args.push("--json");
            }
            let out = w.run(&args);
            let errors = if json {
                String::from_utf8(out.stdout).unwrap()
            } else {
                text(&out)
            };
            assert_eq!(out.status.code(), Some(1), "{errors}");
            assert!(
                errors.contains("P0312") && errors.contains(want),
                "{errors}"
            );
            assert!(!errors.contains(['$', '%']), "{errors}");
        }
    }
    w.write(
        "main.prvb",
        r#"fn step(a: &mut usize) gives(@(final!(a) < 15)) { a = 10; }
fn f(mut n: usize) needs(@(n < 5)) {
    step(&mut n);
    prove!(n < 15) by search;
}"#,
    );
    success(w.run(&["check", "main.prvb", "--verify-incremental"]));
}

/// In run-time code, what a strategy was left with is said in the words of
/// the program: the compiler's own names of values are not shown.
#[test]
fn a_strategys_error_keeps_the_compilers_names_out() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"steps\"\n");
    let source = r#"use std::proof::Goal;

logic fn small(n: Nat) -> Prop {
    n < 10
}

pub fn last(xs: [u32; 4]) -> u32 {
    let mut n = 0u32;
    let mut h: @(small(n)) = prove!(_) by |g: Goal| g.open(names!(small)).check();
    for i in 0..4usize {
        if xs[i] < 10 {
            n = xs[i];
            h = prove!(_) by |g: Goal| g.open(names!(small)).check();
        }
    }
    n
}
"#;
    w.write("src/lib.prvb", source);
    let out = w.run(&["check"]);
    assert!(out.status.success(), "{}", text(&out));

    let limit = ("if xs[i] < 10", "if xs[i] < 11");
    let on_value = (
        "|g: Goal| g.open(names!(small)).check();\n        }",
        "|g: Goal| if decide!(n < 3) { g.check() } else { g.search(names!(small)) };\n        }",
    );
    let cases = [
        (limit, "`check` could not prove `xs[i] < 10`"),
        (limit, "known here: `xs[i] < 11`, `small(0)`"),
        (on_value, "the value of `xs` is not known here"),
    ];
    for ((right, wrong), says) in cases {
        let wrong = source.replace(right, wrong);
        assert_ne!(wrong, source);
        w.write("src/lib.prvb", wrong);
        let out = w.run(&["check"]);
        let errors = text(&out);
        assert!(!out.status.success(), "{errors}");
        assert!(errors.contains(says), "{says}: {errors}");
        assert!(
            !errors.contains("it.start") && !errors.contains("item ==="),
            "{errors}"
        );
        assert!(!errors.contains(['$', '%']), "{errors}");
    }
}

/// Arithmetic is shown with the operators that the program writes, and with
/// the parentheses it needs.
#[test]
fn a_strategys_error_writes_arithmetic_as_the_program_does() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"sums\"\n");
    let cases = [
        ("a: Nat, h: @(2 <= a)", "odd(a - 2)"),
        ("a: Nat, h: @(2 <= a)", "odd(3 * (a - 2))"),
        ("a: Nat, b: Nat, h: @(b <= a)", "(a - b) * 2 === b % 3 / 2"),
        ("a: Nat, b: Nat, h: @(b + 1 <= a)", "a - (b + 1) === b"),
        ("a: Int, b: Int", "-(a + b) === a / b - a % b"),
        ("a: Int, b: Int", "!a & (b | -3) === a ^ b"),
        ("a: Int, n: Nat", "(a >> n) + 1 === a"),
        ("a: Int, n: Nat", "a + 1 >> n === a"),
    ];
    for (params, goal) in cases {
        let source = format!(
            "use std::proof::Goal;\nlogic fn odd(n: Nat) -> Prop {{ n % 2 === 1 }}\n\
             logic fn wrong({params}) -> @({goal}) {{ prove!(_) by |g: Goal| g.check() }}\n"
        );
        w.write("src/lib.prvb", source);
        let errors = text(&w.run(&["check"]));
        let says = format!("`check` could not prove `{goal}`");
        assert!(errors.contains(&says), "{says}: {errors}");
    }
}

/// What `search` finds, one way of reasoning to a lemma. Where two calls may
/// be equal, it does not find that they differ, nor that two are the same
/// where they may differ.
#[test]
fn search_reasons_about_values_and_functions() {
    let source = include_str!("../../elab/tests/proof-search.prvb");
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"search\"\n");
    w.write("src/main.prvb", source);
    let out = w.run(&["check"]);
    assert!(out.status.success(), "{}", text(&out));

    let cases = [
        (
            "none: @(f(a) === Option::None)",
            "none: @(f(a) === Option::Some(n))",
            "!(a === b)",
        ),
        // one past the last element that is known
        ("here: @(j < i + 1)", "here: @(j < i + 2)", "!(a[j] === 0)"),
        ("low: @(j <= i)", "low: @(j <= i + 1)", "=== 0)"),
    ];
    for (from, to, goal) in cases {
        let wrong = source.replace(from, to);
        assert_ne!(wrong, source);
        w.write("src/main.prvb", wrong);
        let out = w.run(&["check"]);
        let errors = text(&out);
        assert!(!out.status.success(), "{errors}");
        let says = "`search` could not prove `!(";
        assert!(errors.contains(says) && errors.contains(goal), "{errors}");
    }
}

/// An equation between two claims is in a higher universe than one between
/// a program's data. `_` and each step of a strategy use it the same way.
#[test]
fn proofs_use_equations_between_claims() {
    let source = include_str!("../../elab/tests/proof-of-claims.prvb");
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"claims\"\n");
    w.write("src/lib.prvb", source);
    let out = w.run(&["check"]);
    assert!(out.status.success(), "{}", text(&out));

    let wrong = source.replace("second: @(z === y)", "second: @(z === z)");
    assert_ne!(wrong, source);
    w.write("src/lib.prvb", wrong);
    let out = w.run(&["check"]);
    let errors = text(&out);
    assert!(!out.status.success(), "{errors}");
    assert!(errors.contains("P0312"), "{errors}");
}

/// Facts that go on giving equations to use in the goal end the search.
#[test]
fn search_ends_where_equations_go_on() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"search\"\n");
    w.write(
        "src/lib.prvb",
        r#"use std::proof::Goal;

enum Part {
    Nothing,
    Whole(Nat),
}

struct Sides {
    left: Part,
    right: Part,
}

logic fn join(a: Part, b: Part) -> Part {
    match a {
        Part::Nothing => b,
        Part::Whole(_n) => a,
    }
}

logic fn pair(a: Sides, b: Sides) -> Sides {
    Sides { left: join(a.left, b.left), right: join(a.right, b.right) }
}

logic fn empty() -> Sides {
    Sides { left: Part::Nothing, right: Part::Nothing }
}

logic fn pair_empty(
    a: Sides,
    same: @(forall |x: Sides, y: Sides| x.left === y.left ==> x.right === y.right ==> x === y),
) -> @(pair(a, empty()) === a) {
    prove!(_) by |g: Goal| g.search(names!(pair, empty))
}
"#,
    );
    let out = w.run(&["check"]);
    let errors = text(&out);
    assert!(!out.status.success(), "{errors}");
    assert!(
        errors.contains("`search` could not prove `pair(a, empty) === a`"),
        "{errors}"
    );
}

/// RFC 0104's examples: what a hole proves by itself, and what it leaves to
/// an `if`, a `match` or a strategy.
#[test]
fn proof_hole_packages_reach_their_decided_verdicts() {
    assert_eq!(packages_reach_their_verdicts("proof-holes", &[]), 33);
}

#[test]
fn try_keeps_the_index_bound_under_an_unrelated_eq_requirement() {
    let w = Workspace::new();
    let source = r#"pub struct Bag<K: Copy, V: Copy, const N: usize> { xs: [(K, V); N] }

impl<K: Copy + Eq, V: Copy, const N: usize> Bag<K, V, N> {
    fn index(&self, i: usize) -> (r: Option<usize>)
        gives(@(match r { Some(j) => j < N, None => true }))
    {
        if i < N { Some(i) } else { None }
    }

    pub fn get(&self, pos: usize) -> Option<V> {
        let i = self.index(pos)?;
        let (_, v) = self.xs[i];
        Some(v)
    }
}
"#;
    w.write("main.prvb", source);
    let out = w.run(&["check", "main.prvb"]);
    assert!(out.status.success(), "{}", text(&out));

    // Branching on Some exposes a guarantee. It cannot create one.
    let missing = source.replace("gives(@(match r { Some(j) => j < N, None => true }))", "");
    w.write("main.prvb", &missing);
    let out = w.run(&["check", "main.prvb"]);
    let errors = text(&out);
    assert!(!out.status.success(), "{errors}");
    assert!(
        errors.contains("P0312") && errors.contains("self.xs[i]"),
        "{errors}"
    );
}

#[test]
fn inconsistent_facts_prove_only_false() {
    assert_eq!(packages_reach_their_verdicts("inconsistent-facts", &[]), 11);
    let w = Workspace::new();
    w.write(
        "main.prvb",
        "logic fn unrelated(p: Prop, q: Prop, yes: @(p), no: @(!p)) -> @(q) { _ }",
    );
    let out = w.run(&["check", "main.prvb"]);
    let msg = text(&out);
    assert!(
        !out.status.success()
            && msg.contains("P0312")
            && msg.contains("yes: @(")
            && msg.contains("no: @(")
            && msg.contains("unreachable(_)"),
        "{msg}"
    );
}

/// RFC 0202 applies to an implied separation condition just as it does
/// to a source hole, even when the goal itself introduces a premise.
#[test]
fn contradictions_at_a_hole_do_not_discharge_unrelated_goals() {
    let w = Workspace::new();
    let mut failures = Vec::new();
    let mut check = |source: String, expected: Option<&str>| {
        w.write("main.prvb", &source);
        let out = w.run(&["check", "main.prvb"]);
        let msg = text(&out);
        let ok = match expected {
            Some(reason) => !out.status.success() && msg.contains("P0312") && msg.contains(reason),
            None => out.status.success(),
        };
        if !ok {
            failures.push(format!("{source}\n{msg}"));
        }
    };
    for facts in [
        "p: Prop, h: @(p), n: @(!p)",
        "d: bool, h: @(d === true), n: @(d === false)",
        "k: Nat, e: @(Option::Some(k) === Option::None)",
        "h: @(False)",
        "p: Prop, s: Prop, i0: @(p ==> s), h: @(p), n: @(!s)",
    ] {
        for goal in [
            "q",
            "!q",
            "a !== b",
            "!!q",
            "!(q && r)",
            "q && r",
            "q || r",
            "q ==> r",
            "forall |x: Nat| x !== 0",
        ] {
            check(
                format!(
                    "use std::logical::{{False}};\nlogic fn f(q: Prop, r: Prop, a: Nat, b: Nat, {facts}) -> @({goal}) {{ _ }}"
                ),
                Some("no fact in scope proves"),
            );
        }
        check(
            format!(
                "use std::logical::{{False}};\nuse std::mem::swap;\nfn f(xs: &mut [u32; 4], i: usize, j: usize, {facts}) {{ if i < 4 && j < 4 {{ swap(&mut xs[i], &mut xs[j]); }} }}"
            ),
            Some("cannot prove the condition required by this call"),
        );
    }
    for source in [
        "logic fn f(p: Prop, q: Prop, h: @(p && !p)) -> @(!q) { _ }",
        "logic fn f(a: Nat, b: Nat, c: Nat, d: Nat, h: @(a === b), n: @(a !== b)) -> @(c !== d) { _ }",
    ] {
        check(source.into(), Some("no fact in scope proves"));
    }
    check("use std::mem::swap;\nfn f(xs: &mut [u32; 4], i: usize, j: usize, k: usize, h: @(k === i), n: @(k !== i)) { if i < 4 && j < 4 { swap(&mut xs[i], &mut xs[j]); } }".into(),
        Some("cannot prove the condition required by this call"));
    for source in [
        "logic fn f(p: Prop, h: @(p), n: @(!p)) -> @(false) { _ }",
        "logic fn f(k: Nat, e: @(Option::Some(k) === Option::None)) -> @(false) { _ }",
    ] {
        check(source.into(), None);
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// RFC 0120's examples: what replaces the statement `rewrite`, and what is
/// said where one is still written.
#[test]
fn packages_without_rewrite_reach_their_decided_verdicts() {
    assert_eq!(packages_reach_their_verdicts("without-rewrite", &[]), 17);
}

/// RFC 0201's examples: terms that the facts make equal are the same to a
/// hole, and where that stops.
#[test]
fn equal_term_packages_reach_their_decided_verdicts() {
    assert_eq!(packages_reach_their_verdicts("equal-terms", &[]), 15);
}

/// RFC 0002's examples. The two over a `using` block wait for scopes of
/// any type, which only the built-in lending has today.
#[test]
fn try_block_packages_reach_their_decided_verdicts() {
    // these read a `RefMut` as `*r`, which has no rule yet; the run
    // `try-with-scopes` has the same scopes with `r.deref_mut()`
    let pending = [
        "inner-using-cleanup.accept.json",
        "outer-using-remains.reject.json",
    ];
    assert_eq!(packages_reach_their_verdicts("try-blocks", &pending), 55);
}

#[cfg(jit)]
#[test]
fn chapter13_jitter_verification_exercises_demand_with_a_cached_aot_suite() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"warm\"\n");
    w.write(
        "src/lib.prvb",
        "#[test] fn report() -> Result<(), u32> { Err(42u32) }",
    );
    let (_, expected) = failing_reports(&w, &["--aot"]);
    let (lazy, actual) = failing_reports(&w, &["--jit", "--verify-incremental"]);
    assert_eq!(actual, expected);
    assert!(text(&lazy).contains("jitter-object"), "{}", text(&lazy));
    let (again, _) = failing_reports(&w, &["--aot"]);
    assert_reuse(&again, "test-executable", 1, 0);
}

#[cfg(jit)]
#[test]
fn chapter13_live_projection_checks_shared_selected_roots_and_rejects_bad_unselected_code() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"projection\"\n");
    let source = |other: &str| {
        format!(
            r#"
        fn shared<T>(x: T) -> T {{ x }}
        #[test] fn pick_a() -> Result<(), u32> {{ Err(shared(42u32)) }}
        #[test] fn pick_b() -> Result<(), u32> {{ Err(shared(43u32)) }}
        #[test(ignore)] fn pick_ignored() {{}}
        #[test] fn unrelated() {{ {other} }}
    "#
        )
    };
    w.write("src/lib.prvb", source(""));
    let (mut child, mut request) = live_session(
        w.command(&[
            "test",
            "--session",
            "--jit",
            "--verify-incremental",
            "--timings",
            "pick",
        ]),
        w.0.join("stderr"),
    );
    let (events, done) = request();
    let stages = done["stages"].as_array().unwrap();
    let sizes: Vec<_> = stages
        .iter()
        .filter(|s| s["stage"] == "projection-size")
        .collect();
    assert_eq!(sizes.len(), 1, "{done} {events:?}");
    let size = sizes[0];
    assert_eq!(size["roots"], 2);
    assert_eq!(size["native"], true);
    assert!(size["projected"].as_u64().unwrap() < size["batch"].as_u64().unwrap());
    assert!(stages.iter().any(|s| s["stage"] == "jitter-object"));
    let mut codes: Vec<_> = events
        .iter()
        .filter(|e| e["event"] == "finished")
        .filter_map(|e| e["code"].as_u64())
        .collect();
    codes.sort_unstable();
    assert_eq!(codes, [42, 43]);
    w.write("src/lib.prvb", source("let a = [1u32]; let n = a[5usize];"));
    let (events, done) = request();
    assert_eq!(done["success"], false);
    assert!(!events.iter().any(|e| e["event"] == "finished"));
    assert!(
        !done["stages"]
            .as_array()
            .unwrap()
            .iter()
            .any(|s| s["stage"] == "verify-projection")
    );
    assert!(events.iter().any(|e| e["code"] == "P0312"), "{events:?}");
    drop(request);
    assert_eq!(child.wait().unwrap().code(), Some(1));
}

#[test]
fn core_rechecks_the_dictionary_used_by_a_generic_guarantee() {
    let ws = Workspace::new();
    ws.write(
        "sample.prvb",
        include_str!("../../testkit/tests/source-runs/repeated-trait-proof.prvb"),
    );
    let accepted = success(ws.run(&["elab", "--core", "sample.prvb"]));
    ws.write("checked.json", &accepted.stdout);
    success(ws.run(&["check", "--core", "checked.json"]));

    // Reorder just the formal bounds. The stored guarantee now names
    // Read<u32>, while the body still forwards Read<u64>. Both model as Nat.
    // The evidence each call carries names its bound by position, so Core
    // finds the swap where it checks that evidence (RFC 0089).
    let mut program: Value = serde_json::from_slice(&accepted.stdout).unwrap();
    let both = program["program"]["fns"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|f| {
            f[0].as_str()
                .is_some_and(|s| s.ends_with("::both") || s == "both")
        })
        .unwrap();
    let bounds = both[1]["typeParams"][0]["bounds"].as_array_mut().unwrap();
    assert_eq!(bounds.len(), 2);
    bounds.reverse();
    ws.write("changed.json", serde_json::to_vec(&program).unwrap());
    let rejected = ws.run(&["check", "--core", "changed.json"]);
    assert_eq!(rejected.status.code(), Some(1));
    assert!(
        text(&rejected).contains("core.check.evidence"),
        "{}",
        text(&rejected)
    );
}

#[test]
fn dependent_components_inside_option_patterns() {
    for example in [
        include_str!("dependent-tuples/match-component-pattern.accept.json"),
        include_str!("dependent-tuples/match-tuple-in-gives.accept.json"),
        include_str!("dependent-tuples/variant-component-mismatch.reject.json"),
    ] {
        let case: Value = serde_json::from_str(example).unwrap();
        let w = Workspace::new();
        w.write(
            "main.prvb",
            case["files"]["app/main.prvb"].as_str().unwrap(),
        );
        let result = w.run(&["typecheck", "main.prvb"]);
        if let Some(expected) = case["error"]["contains"].as_str() {
            assert!(
                !result.status.success() && text(&result).contains(expected),
                "{}",
                text(&result)
            );
        } else {
            success(result);
        }
    }
}

#[test]
fn std_callback_chains_recheck_types_permissions_and_free_variables() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"callback_test\"\n");
    w.write(
        "src/main.prvb",
        "fn main() -> u32 needs(Abort) { let r = 1u32..7u32; r.iter().map(|x| x.wrapping_add(x)).sum() }",
    );
    let result = w.run(&["run", "--backend", "c"]);
    assert_eq!(result.status.code(), Some(42), "{}", text(&result));
    for (permission, body, diagnostic) in [
        // Discard this adapter to isolate the capture failure from the
        // unknown associated output a subsequent reduction would see.
        (
            "needs(Abort)",
            "let _ = r.iter().map(|x| x.wrapping_add(offset)); 0u32",
            "error[P0209]",
        ),
        (
            "needs(Abort)",
            "r.iter().map(|x| true).sum()",
            "error[P0225]",
        ),
        (
            "needs(Abort)",
            "r.iter().map(|x| -> u32 true).sum()",
            "error[P0200]",
        ),
        ("", "r.iter().map(|x| x).sum()", "error[P0224]"),
    ] {
        w.write(
            "src/main.prvb",
            format!(
                "fn main() -> u32 {permission} {{ let offset = 1u32; let r = 1u32..7u32; {body} }}"
            ),
        );
        let out = w.run(&["check"]);
        assert!(
            !out.status.success() && text(&out).contains(diagnostic),
            "{}",
            text(&out)
        );
    }
}

/// The function that a borrowed capture is passed to gets a copy with a place
/// for the loan, so its closure parameters have other bounds there. The other
/// closure parameters must not depend on those.
#[test]
fn closures_with_loans_meet_every_other_closure_parameter() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write(
        "Proverb.toml",
        "[package]\nname = \"closures_with_loans\"\n",
    );
    w.write(
        "src/main.prvb",
        r#"
pub trait Key {}
impl Key for u32 {}
pub trait Map<K: Key> { fn at(&self, key: K) -> u32; }
pub struct Plus { n: u32 }
impl Map<u32> for Plus {
    fn at(&self, key: u32) -> u32 { key.wrapping_add(self.n) }
}

// `f` kept in a variable makes the type of `f` a parameter of `then`.
fn then(f: |u32| -> u32, g: |u32| -> u32) -> u32 { let h = f; g(h(1u32)) }

fn last(f: |u32| -> u32, g: |u32| -> u32, i: |u32| -> u32) -> u32 {
    let h = f;
    let j = g;
    i(j(h(1u32)))
}

// The type of `g` mentions `M`, whose bound mentions `K`.
fn mapped<K: Key, M: Map<K>>(f: |u32| -> u32, g: |&M, K| -> u32, map: &M, key: K) -> u32 {
    let h = f;
    h(g(&map, key))
}

fn main() -> u32 {
    let k = 2u32;
    let mut m = 3u32;
    // 1 + 2, then 3 * 2
    let a = then([&k] |x| x.wrapping_add(k), [k] |y| y.wrapping_mul(k));
    // `m` is 1, then 1 + 2
    let b = then([&mut m] |x| { m = x; x }, [&k] |y| y.wrapping_add(k));
    let c = then([] |x| x, [&mut m] |y| { m = m.wrapping_add(y); m });
    // 1 + 2, 3 * 2, 6 + 2
    let d = last(
        [&k] |x| x.wrapping_add(k),
        [&k] |y| y.wrapping_mul(k),
        [&m] |z| z.wrapping_add(m),
    );
    let plus = Plus { n: 10u32 };
    // (3 + 10) * 2, then 26 + 2
    let e = mapped([&k] |x| x.wrapping_add(k), [&k] |p, x| p.at(x).wrapping_mul(k), &plus, 3u32);
    if a == 6u32 && b == 3u32 && c == 2u32 && d == 8u32 && e == 28u32 { 42u32 } else { 0u32 }
}
"#,
    );
    let result = w.run(&["run", "--backend", "c"]);
    assert_eq!(result.status.code(), Some(42), "{}", text(&result));
}

/// The number that `fold` starts from is a part of the closure's interface,
/// and only the closure's body says which type it has.
#[test]
fn a_closure_can_fix_the_type_of_a_number() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"numbers\"\n");
    w.write(
        "src/main.prvb",
        r#"
fn main() -> u32 {
    let mut n = 0u32;
    let a = (0u32..4u32).fold(0, |a, b| a.wrapping_add(b));
    let b = (0u32..4u32).fold(0, [&mut n] |a, b| { n = b; b.wrapping_add(a) });
    let c = (0u32..4u32).fold(0, |a, b| 1);
    if a == 6 && b == 6 && c == 1 && n == 3u32 { 42u32 } else { 0u32 }
}
"#,
    );
    let result = w.run(&["run", "--backend", "c"]);
    assert_eq!(result.status.code(), Some(42), "{}", text(&result));
}

/// The two checks run side by side, and what is reported must not depend on
/// which of them ends first.
#[test]
fn a_growing_call_is_reported_before_a_failing_proof() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"growing\"\n");
    let growing = r#"
struct Wrap<T> { value: T }

fn recurse<T>(again: bool, x: T) -> u32 {
    let result = if again { recurse(again, Wrap { value: x }) } else { 0 };
    result
}
"#;
    let failing = r#"
fn low(x: u32) -> (r: u32) gives(@(r < 5u32)) {
    x # (_)
}
"#;
    let check = |source: String| {
        w.write("src/main.prvb", format!("{source}\nfn main() {{}}\n"));
        let result = w.run(&["check", "--threads", "4"]);
        assert!(!result.status.success(), "{}", text(&result));
        let report = text(&result);
        let growing = report.contains("error[P0237]");
        (growing, report.matches("error[").count())
    };
    assert_eq!(check(failing.into()), (false, 1));
    assert_eq!(check(format!("{growing}{failing}")), (true, 1));
    assert_eq!(check(growing.into()), (true, 1));
}

#[test]
fn spec_compares_associated_bindings_by_type() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"bindings\"\n");
    for item in ["u32", "u8"] {
        w.write(
            "src/main.prvb",
            format!(
                r#"
spec mod api {{
    pub trait Slot {{ type Item; }}
    pub fn accept<T: Slot<Item = u32>>(_t: T);
}}
impl mod api {{
    fn accept<T: Slot<Item = {item}>>(_t: T) {{}}
}}
fn main() {{}}
"#
            ),
        );
        let result = w.run(&["check"]);
        if item == "u32" {
            success(result);
        } else {
            assert!(
                !result.status.success() && text(&result).contains("error[P0251]"),
                "{}",
                text(&result)
            );
        }
    }
}

/// The array's length is declared again by the implementation, at another
/// place than in the spec.
#[test]
fn an_implementation_restates_a_logic_member_of_an_array_impl() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"array_member\"\n");
    let source = r#"
spec mod sized {
    use std::logical::{length, ModelOf};
    pub trait Size {
        logic fn size(v: ModelOf<Self>) -> Nat;
    }
    impl<T, const N: usize> Size for [T; N] {
        logic fn size(v: ModelOf<Self>) -> Nat;
    }
}
impl mod sized {
    fn helper() -> u32 { 42 }
    impl<T, const N: usize> Size for [T; N] {
        logic fn size(v: ModelOf<Self>) -> Nat { length(v) }
    }
}
fn main() -> u32 { 42 }
"#;
    w.write("src/main.prvb", source);
    let out = w.run(&["run"]);
    assert_eq!(out.status.code(), Some(42), "{}", text(&out));
    w.write(
        "src/main.prvb",
        source.replace("-> Nat { length(v) }", "-> bool { true }"),
    );
    let out = w.run(&["check"]);
    assert!(
        !out.status.success() && text(&out).contains("error[P0251]"),
        "{}",
        text(&out)
    );
}

// `const.use`: logical code reads a run-time constant as its value.
#[test]
fn contracts_name_run_time_constants() {
    let accepted = "\
const LIMIT: u32 = 100;
const SAME: u32 = LIMIT;
const LOW: i32 = -5;
const ON: bool = true;
const SEP: char = ',';

logic fn room(x: u32) -> Nat { LIMIT + x }

fn below(x: u32) -> (r: u32) needs(@(x < LIMIT)) gives(@(r <= LIMIT && r < SAME)) { x }
fn above(x: i32) needs(@(x > LOW)) {}
fn limit() -> (r: u32) gives(@(r === LIMIT && snap!(r) === snap!(SAME))) { LIMIT }
fn on() -> (r: bool) gives(@(r === ON)) { ON }
fn sep() -> (r: char) gives(@(r === SEP)) { SEP }

fn main() -> u32 {
    let a = below(99);
    let less: @(a < 100) = _;
    let known: @(LIMIT === 100) = _;
    let e = prove!(room(1) === unfold!(room(1)));
    let of: @(room(1) === 101) = _;
    above(-4);
    if on() && sep() == ',' { limit() - 100 } else { 1 }
}
";
    let w = Workspace::new();
    w.write("main.prvb", accepted);
    success(w.run(&["run", "main.prvb"]));

    for (from, to) in [
        ("below(99)", "below(100)"),
        ("above(-4)", "above(-5)"),
        ("{ LIMIT }", "{ 99 }"),
        ("{ ON }", "{ false }"),
        ("{ SEP }", "{ ';' }"),
        ("LIMIT === 100", "LIMIT === 101"),
        ("room(1) === 101", "room(1) === 100"),
    ] {
        assert_eq!(accepted.matches(from).count(), 1, "{from}");
        w.write("main.prvb", accepted.replace(from, to));
        let result = w.run(&["check", "main.prvb"]);
        assert!(
            !result.status.success() && text(&result).contains("P0312"),
            "{to}\n{}",
            text(&result)
        );
    }
}

#[test]
fn heap_operations_consume_and_return_the_grant() {
    let w = Workspace::new();
    let source = r#"use foundation::mem::{Loc, FULL};
use std::heap::{Grant, Slot, init, take};

fn roundtrip<T: ?Discard, a: Loc>(p: Ptr<T>, g: Grant<T, a, FULL>, x: T)
    -> (out: T, empty: Grant<T, a, FULL>)
    needs(@(p.loc() === a), @(snap!(g).slot() === Slot::Uninit))
    gives(@(snap!(out) === snap!(x)), @(snap!(empty).slot() === Slot::Uninit))
{
    let g = init(p, g, x);
    take(p, g)
}

fn main() {}
"#;
    w.write("main.prvb", source);
    success(w.run(&["typecheck", "main.prvb"]));
    for op in ["init", "take"] {
        w.write(
            "main.prvb",
            source.replace(&format!("{op}(p, g"), &format!("{op}(p, &mut g")),
        );
        let bad = w.run(&["typecheck", "main.prvb"]);
        assert!(!bad.status.success());
        assert!(text(&bad).contains("P0202"), "{}", text(&bad));
    }
}

#[test]
fn range_exchange_keeps_the_block_and_cell_count() {
    let w = Workspace::new();
    let source = r#"use foundation::logical::{Nat, every_is};
use foundation::mem::{Loc, FULL, layout_align, layout_size};
use std::heap::{Bytes, Grants, Spent, Slot};

fn carve<T: ?Discard, a: Loc, n: Nat, count: Nat>(b: Bytes<a, n>)
    -> (g: Grants<T, a, count, FULL>, s: Spent<a, n>)
    needs(@(count * layout_size<T>() === n && layout_align<T>() <= snap!(b).align()))
{
    b.into_grants<T>(count)
}

fn restore<T: ?Discard, a: Loc, other: Loc, n: Nat, count: Nat>(
    g: Grants<T, a, count, FULL>, s: Spent<a, n>,
) -> Bytes<a, n>
    needs(@(snap!(s).size() === layout_size<T>() && snap!(s).count() === count),
        @(every_is(snap!(g).slots(), snap!(Slot::Uninit))))
{
    Bytes::from_grants(g, s)
}

fn main() {}
"#;
    w.write("main.prvb", source);
    success(w.run(&["typecheck", "main.prvb"]));
    for bad_source in [
        source.replace("s: Spent<a, n>,", "s: Spent<other, n>,"),
        source.replace("b.into_grants<T>(count)", "b.into_grants<T>(n)"),
    ] {
        w.write("main.prvb", bad_source);
        let bad = w.run(&["typecheck", "main.prvb"]);
        assert!(!bad.status.success());
        assert!(text(&bad).contains("P0200"), "{}", text(&bad));
    }
}

#[test]
fn ambient_entries_are_checked_empty_constructors() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("empty")).unwrap();
    w.write("empty/lib.prvb", "");
    let std = w.0.join("empty");
    let std = std.to_str().unwrap();
    for invalid in [
        "#[derive(Ambient)] struct Key {}",
        "#[derive(Ambient)] pub struct Key { value: u32 }",
        "#[derive(Ambient)] pub struct Key { witness: @(false) }",
        "#[derive(Ambient)] pub enum Key { K }",
        "fn bad<T: Ambient>(_x: T) {}",
        "#[derive(Ambient, !Discard)] pub struct Key {}",
        "#[derive(Ambient)] pub struct Key {} impl Drop for Key { type Needs = (); type NeedsMut = (); type Gives = (); fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {} }",
    ] {
        w.write(
            "main.prvb",
            format!("use foundation::marker::Ambient;\n{invalid}\nfn main() {{}}"),
        );
        let bad = w.run(&["typecheck", "--std", std, "main.prvb"]);
        assert!(!bad.status.success());
        assert!(text(&bad).contains("P0282"), "{}", text(&bad));
    }
    let source = r#"
use foundation::marker::Ambient;
use foundation::perm::Fungible;

#[derive(Ambient)]
pub struct Context {}

impl Fungible for Context {
    fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ }
}

fn shared() needs(&Context) {}
fn exclusive() needs(&mut Context) {}
fn owned() needs(Context) {}

fn main() {
    shared();
    exclusive();
    owned();
}
"#;
    // A singleton and a Fungible proof alone do not authorize synthesis.
    // Nor can fallback silently replace an invalid explicit loan.
    for (invalid, code) in [
        (source.replace("#[derive(Ambient)]", ""), "P0224"),
        (
            source.replace(
                "    shared();",
                "    let ctx = Context {}; exclusive() # (&mut ctx);",
            ),
            "P0210",
        ),
    ] {
        w.write("main.prvb", invalid);
        let bad = w.run(&["check", "--std", std, "main.prvb"]);
        assert!(!bad.status.success());
        assert!(text(&bad).contains(code), "{}", text(&bad));
    }
    w.write("main.prvb", source);
    success(w.run(&["check", "--std", std, "main.prvb"]));
}

#[test]
fn recarving_requires_exclusive_storage_from_the_same_block() {
    let w = Workspace::new();
    let source = r#"use foundation::mem::{Loc, FULL, layout_size, layout_align};
use std::heap::{Grant, Spent, Slot, recarve};
use std::boxed::Box;
use std::vec::Vec;

fn same_storage<T: ?Discard, U: ?Discard, a: Loc, n: Nat>(
    empty: Grant<Box<Vec<T, Malloc>, Malloc>, a, FULL>, block: Spent<a, n>,
) -> (out: Grant<Box<Vec<U, Malloc>, Malloc>, a, FULL>, next: Spent<a, n>)
    needs(
        @(snap!(empty).slot() === Slot::Uninit),
        @(snap!(block).size() === layout_size<Box<Vec<T, Malloc>, Malloc>>() && snap!(block).count() === 1),
        @(layout_size<Box<Vec<T, Malloc>, Malloc>>() === n && layout_size<Box<Vec<U, Malloc>, Malloc>>() === n),
        @(layout_align<Box<Vec<U, Malloc>, Malloc>>() <= snap!(block).align()),
    )
{
    recarve<Box<Vec<T, Malloc>, Malloc>, Box<Vec<U, Malloc>, Malloc>, a, n>(empty, block)
}

fn main() {}
"#;
    w.write("main.prvb", source);
    success(w.run(&["typecheck", "main.prvb"]));
    let wrong_block = source
        .replace("n: Nat>", "n: Nat, b: Loc>")
        .replace("block: Spent<a, n>", "block: Spent<b, n>");
    for wrong in [
        source
            .replace("Loc, FULL", "Loc, Frac, FULL")
            .replace("n: Nat>", "n: Nat, f: Frac>")
            .replace(
                "empty: Grant<Box<Vec<T, Malloc>, Malloc>, a, FULL>",
                "empty: Grant<Box<Vec<T, Malloc>, Malloc>, a, f>",
            ),
        wrong_block.replace(", a, n>(empty", ", {a}, {n}>(empty"),
        wrong_block,
    ] {
        w.write("main.prvb", wrong);
        let bad = w.run(&["typecheck", "main.prvb"]);
        assert!(!bad.status.success());
        assert!(text(&bad).contains("P0200"), "{}", text(&bad));
    }
}

#[test]
fn moving_linear_containers_preserves_both_range_indices() {
    let w = Workspace::new();
    let source = r#"use foundation::logical::{Nat, every_is, take, skip};
use foundation::mem::{Loc, FULL};
use std::heap::{Grants, Slot, all_init, move_cells, relocate};
use std::boxed::Box;
use std::vec::Vec;

fn move_all<T: ?Discard, a: Loc, b: Loc, n: Nat>(
    p: Ptr<Box<Vec<T, Malloc>, Malloc>>, q: Ptr<Box<Vec<T, Malloc>, Malloc>>, len: usize,
    src: Grants<Box<Vec<T, Malloc>, Malloc>, a, n, FULL>, dst: Grants<Box<Vec<T, Malloc>, Malloc>, b, n, FULL>,
) -> (empty: Grants<Box<Vec<T, Malloc>, Malloc>, a, n, FULL>, live: Grants<Box<Vec<T, Malloc>, Malloc>, b, n, FULL>)
    needs(@(p.loc() === a && q.loc() === b && len === n),
        @(all_init(snap!(src).slots())), @(every_is(snap!(dst).slots(), snap!(Slot::Uninit))))
    gives(@(every_is(snap!(empty).slots(), snap!(Slot::Uninit)) && snap!(live).slots() === snap!(src).slots()))
{
    move_cells(p, q, len, src, dst)
}

fn resize<T: ?Discard, a: Loc, b: Loc, n: Nat, m: Nat>(
    p: Ptr<Box<Vec<T, Malloc>, Malloc>>, q: Ptr<Box<Vec<T, Malloc>, Malloc>>, len: usize, k: Nat,
    src: Grants<Box<Vec<T, Malloc>, Malloc>, a, n, FULL>, dst: Grants<Box<Vec<T, Malloc>, Malloc>, b, m, FULL>,
) -> (empty: Grants<Box<Vec<T, Malloc>, Malloc>, a, n, FULL>, live: Grants<Box<Vec<T, Malloc>, Malloc>, b, m, FULL>)
    needs(@(p.loc() === a && q.loc() === b && len === k), @(k <= n && k <= m),
        @(all_init(take(snap!(src).slots(), k))), @(every_is(skip(snap!(src).slots(), k), snap!(Slot::Uninit))),
        @(every_is(snap!(dst).slots(), snap!(Slot::Uninit))))
    gives(@(every_is(snap!(empty).slots(), snap!(Slot::Uninit))),
        @(take(snap!(live).slots(), k) === take(snap!(src).slots(), k)),
        @(every_is(skip(snap!(live).slots(), k), snap!(Slot::Uninit))))
{
    relocate(p, q, len, k, src, dst)
}

fn main() {}
"#;
    w.write("main.prvb", source);
    success(w.run(&["typecheck", "main.prvb"]));
    for bad in [
        source.replace(", src, dst)", ", dst, src)"),
        source.replace(
            "live: Grants<Box<Vec<T, Malloc>, Malloc>, b, m,",
            "live: Grants<Box<Vec<T, Malloc>, Malloc>, b, n,",
        ),
    ] {
        w.write("main.prvb", bad);
        let rejected = w.run(&["typecheck", "main.prvb"]);
        assert!(!rejected.status.success());
        assert!(text(&rejected).contains("P0200"), "{}", text(&rejected));
    }
}

#[test]
fn typed_record_footprints_cover_both_overlap_directions_and_zero_sized_cells() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("empty")).unwrap();
    w.write("empty/lib.prvb", "");
    let std = w.0.join("empty");
    let std = std.to_str().unwrap();
    let source = r#"use foundation::typed::{Mem, Loc, load, load_fits, take, take_fits, store, store_fits, store_clearable, clearable, clearable_record, Rec, fits, multiple, offset_multiple, block_aligned, block_alignment, block_factor, store_hits, distinct_cells, cell_at, record_width, rec_of};
use foundation::option::Option;
use foundation::mem::layout_size;

logic fn size<T: ?Discard>(v: Snap<T>, cp: bool)
    -> @(rec_of(v, cp).width === layout_size<T>())
{
    record_width(v, cp)
}

logic fn checked_layout<T: ?Discard>(m: Mem, a: Loc, v: Snap<T>, h: @(load(m, a, v)))
    -> @(fits<T>(m, a))
{
    load_fits(m, a, v, h)
}

logic fn checked_take<T: ?Discard>(m: Mem, a: Loc, v: Snap<T>, cp: bool, out: Mem,
    h: @(take(m, a, v, cp, out))) -> @(fits<T>(m, a))
{
    take_fits(m, a, v, cp, out, h)
}

logic fn checked_store<T: ?Discard>(m: Mem, a: Loc, v: Snap<T>, cp: bool, out: Mem,
    h: @(store(m, a, v, cp, out))) -> @(fits<T>(m, a))
{
    store_fits(m, a, v, cp, out, h)
}

logic fn cannot_erase_linear<T: ?Discard>(m: Mem, a: Loc, b: Loc, v: Snap<T>, cp: bool, out: Mem, old: Rec,
    write: @(store(m, a, v, cp, out)), prior: @((m.recs)(b) === Option::Some(old)),
    hit: @(store_hits(a, layout_size<T>(), b, old.width) === true))
    -> @(old.copyable === true)
{
    let safe: @(clearable(m, a, layout_size<T>())) = store_clearable(m, a, v, cp, out, write);
    clearable_record(m, a, layout_size<T>(), b, old, safe, prior, hit)
}

logic fn stride<T: ?Discard>(i: Nat)
    -> @(multiple(i * layout_size<T>(), foundation::mem::layout_align<T>()))
{
    offset_multiple<T>(i)
}

logic fn heap_alignment<T: ?Discard>(n: Nat, power: @(foundation::mem::is_pow2(n)),
    enough: @(foundation::mem::layout_align<T>() <= n))
    -> @(block_aligned(n, foundation::mem::layout_align<T>()))
{
    block_alignment<T>(n, power, enough)
}

logic fn other_alignment() -> @(block_aligned(12, 4)) {
    block_factor(12, 4, 3, _)
}

logic fn separate(i: Nat, size: Nat, j: Nat, k: Nat, d: @(j !== k))
    -> @(store_hits(cell_at(i, size, j), size, cell_at(i, size, k), size) === false)
{
    distinct_cells(i, size, j, k, d)
}

logic fn overlaps() -> @(store_hits(cell_at(1, 4, 0), 4, cell_at(1, 1, 1), 1) === true) { _ }
logic fn extends_into() -> @(store_hits(cell_at(1, 1, 1), 1, cell_at(1, 4, 0), 4) === true) { _ }
logic fn adjacent() -> @(store_hits(cell_at(1, 4, 0), 4, cell_at(1, 4, 1), 4) === false) { _ }
logic fn sibling() -> @(store_hits(cell_at(1, 0, 0), 0, cell_at(1, 0, 1), 0) === false) { _ }
logic fn same_cell() -> @(store_hits(cell_at(1, 0, 0), 0, cell_at(1, 0, 0), 0) === true) { _ }
logic fn over_zero() -> @(store_hits(cell_at(1, 4, 0), 4, cell_at(1, 1, 1), 0) === true) { _ }
logic fn foreign() -> @(store_hits(cell_at(1, 4, 0), 4, cell_at(2, 4, 0), 4) === false) { _ }
fn main() {}
"#;
    w.write("main.prvb", source);
    success(w.run(&["check", "--std", std, "main.prvb"]));
    // A write at offset one must see the record that starts at zero.
    let bad = source.replace(
        "cell_at(1, 1, 1), 1, cell_at(1, 4, 0), 4) === true",
        "cell_at(1, 1, 1), 1, cell_at(1, 4, 0), 4) === false",
    );
    w.write("main.prvb", bad);
    let rejected = w.run(&["check", "--std", std, "main.prvb"]);
    assert!(!rejected.status.success());
    assert!(text(&rejected).contains("P0312"), "{}", text(&rejected));
}

// A match on a snapshot field supplies an equation about that field.
// Only the matching readiness predicate can refute the empty arm.
#[test]
fn slot_selection_requires_the_initialized_tag_on_the_snapshot_field() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("empty")).unwrap();
    w.write("empty/lib.prvb", "");
    let std = w.0.join("empty");
    let std = std.to_str().unwrap();
    let source = r#"union Slot<T: ?Discard> { Uninit, Init(T) }
struct Cell<T: ?Discard> { slot: Snap<Slot<T>> }

logic fn value<T: ?Discard>(c: Snap<Cell<T>>, h: @(matches!(c.slot, Slot::Init(_)))) -> Snap<T> {
    match c.slot {
        Slot::Init(v) => v,
        Slot::Uninit => unreachable(_),
    }
}

fn main() {}
"#;
    w.write("main.prvb", source);
    success(w.run(&["check", "--std", std, "main.prvb"]));
    w.write(
        "main.prvb",
        source.replace(
            "matches!(c.slot, Slot::Init(_))",
            "matches!(c.slot, Slot::Uninit)",
        ),
    );
    let bad = w.run(&["check", "--std", std, "main.prvb"]);
    assert!(!bad.status.success());
    assert!(text(&bad).contains("P0312"), "{}", text(&bad));
}

#[test]
fn restore_a_refinement_while_moving_two_foreign_holdings() {
    let w = Workspace::new();
    // Use only foundation. The check must reach linearity and proof replay.
    fs::create_dir(w.0.join("empty")).unwrap();
    w.write("empty/lib.prvb", "");
    let std = w.0.join("empty");
    let source = concat!(
        include_str!("../../testkit/tests/two-holdings.prvb"),
        "\nfn main() {}\n"
    );
    w.write("main.prvb", source);
    success(w.run(&["check", "--std", std.to_str().unwrap(), "main.prvb"]));
}

#[test]
fn reinterpreting_bits_does_not_supply_a_missing_destination_proof() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("empty")).unwrap();
    w.write("empty/lib.prvb", "");
    let source = include_str!("../../testkit/tests/source-runs/float-ghost-cast.prvb")
        .replace("bits: 0x7fc01234u32", "bits: 0u32");
    w.write("main.prvb", &source);
    let rejected = w.run(&[
        "check",
        "--std",
        w.0.join("empty").to_str().unwrap(),
        "main.prvb",
    ]);
    assert!(!rejected.status.success());
    let error = text(&rejected);
    assert!(
        error.contains("P0312") && error.contains("restore(input)"),
        "{error}"
    );
}

#[test]
fn nested_mutable_place_keeps_the_issuing_corp() {
    let w = Workspace::new();
    let source = r#"use foundation::logical::len;
use foundation::corp::{Corp, Holding};
use std::perm::Charter;
use std::boxed::Box;
use std::vec::Vec;

#[derive(!Discard)]
pub struct Ticket<S: Charter, K: Corp<Stake = S>, U: Charter, L: Corp<Stake = U>, x: S, y: U> {
    permission: Holding<S, K, x>,
    lease: Holding<U, L, y>,
    history: S -> U -> Prop,
}

fn edit<S: Charter, K: Corp<Stake = S>, U: Charter, L: Corp<Stake = U>, x: S, y: U>(
    values: &mut Box<Vec<Box<Ticket<S, K, U, L, x, y>, Malloc>, Malloc>, Malloc>, i: usize,
) -> (out: &mut Ticket<S, K, U, L, x, y>)
    needs(@(i < len(Vec::elems(Box::value(snap!(values))))))
{
    values.get_mut().at_mut(i).get_mut()
}

fn main() {}
"#;
    w.write("main.prvb", source);
    success(w.run(&["typecheck", "main.prvb"]));

    // Identical stake and index, but another issuer. Keep the input
    // unchanged so the diagnostic must come from the projected result.
    w.write(
        "main.prvb",
        source
            .replace(
                "fn edit<S: Charter,",
                "fn edit<S: Charter, Other: Corp<Stake = S>,",
            )
            .replace(
                "out: &mut Ticket<S, K, U, L, x, y>",
                "out: &mut Ticket<S, Other, U, L, x, y>",
            ),
    );
    let bad = w.run(&["typecheck", "main.prvb"]);
    assert!(!bad.status.success());
    assert!(
        text(&bad)
            .contains("expected `Ticket<S, Other, U, L, x, y>`, found `Ticket<S, K, U, L, x, y>`"),
        "{}",
        text(&bad)
    );

    // Keep both issuers and change just the second claim's logical index.
    w.write(
        "main.prvb",
        source
            .replace("x: S, y: U>(", "x: S, y: U, z: U>(")
            .replace("x, y>)", "x, z>)"),
    );
    let bad = w.run(&["typecheck", "main.prvb"]);
    assert!(!bad.status.success());
    assert!(
        text(&bad)
            .contains("expected `Ticket<S, K, U, L, x, z>`, found `Ticket<S, K, U, L, x, y>`"),
        "{}",
        text(&bad)
    );
}

#[test]
fn pointer_add_requires_a_borrowed_run() {
    let w = Workspace::new();
    let source = r#"use foundation::logical::Nat;
use foundation::mem::{Loc, FULL};
use std::heap::Grants;
fn step<T: ?Discard, a: Loc, n: Nat>(
    p: Ptr<T>, run: &Grants<T, a, n, FULL>, i: usize,
) -> (q: Ptr<T>)
    needs(@(p.loc() === a), @(i < n))
    gives(@(q.loc() === a.elem<T>(i)), @(q.block_addr() === a.elem<T>(i).addr()))
{
    p.add(&run, i)
}
fn main() {}
"#;
    w.write("main.prvb", source);
    success(w.run(&["typecheck", "main.prvb"]));
    w.write("main.prvb", source.replace("p.add(&run, i)", "p.add(i)"));
    let bad = w.run(&["typecheck", "main.prvb"]);
    assert!(!bad.status.success());
    assert!(
        text(&bad).contains("`add` takes 2 arguments"),
        "{}",
        text(&bad)
    );
}

#[test]
fn allocator_tokens_cannot_be_forged_or_reindexed() {
    let w = Workspace::new();
    let source = r#"use foundation::corp::{AllocId, Born, Fresh};
use foundation::mem::Loc;
fn untagged<a: Loc, n: Nat, al: Nat, i: AllocId, j: AllocId>(
    f: Fresh<a, n, al, i>
) -> Fresh<a, n, al, i> { f }
fn tagged<K: ?Discard, L: ?Discard, a: Loc, b: Loc, n: Nat, al: Nat, i: AllocId>(
    t: Born<K, a, n, al, i>
) -> Born<K, a, n, al, i> { t }
fn main() {}
"#;
    w.write("main.prvb", source);
    success(w.run(&["typecheck", "main.prvb"]));
    for (from, to, reason) in [
        (
            "{ f }",
            "{ Fresh { _seal: () } }",
            "the field `_seal` of `Fresh` is visible only",
        ),
        (
            "{ t }",
            "{ Born { _seal: () } }",
            "the field `_seal` of `Born` is visible only",
        ),
        (
            "-> Born<K, a",
            "-> Born<L, a",
            "found `Born<K, a, n, al, i>`",
        ),
        (
            "-> Born<K, a",
            "-> Born<K, b",
            "found `Born<K, a, n, al, i>`",
        ),
        (
            "-> Fresh<a, n, al, i>",
            "-> Fresh<a, n, al, j>",
            "found `Fresh<a, n, al, i>`",
        ),
        (
            "-> Fresh<a, n, al, i>",
            "-> Fresh<a, al, n, i>",
            "found `Fresh<a, n, al, i>`",
        ),
    ] {
        w.write("main.prvb", source.replace(from, to));
        let result = w.run(&["typecheck", "main.prvb"]);
        assert!(
            !result.status.success() && text(&result).contains(reason),
            "{}",
            text(&result)
        );
    }
}

#[test]
fn return_receipts_are_sealed_and_indexed_by_the_exact_allocation() {
    let w = Workspace::new();
    let source = r#"use std::heap::Receipt;
use foundation::mem::Loc;
fn keep<a: Loc, b: Loc, n: Nat, m: Nat>(r: Receipt<a, n>) -> Receipt<a, n> { r }
fn main() {}
"#;
    w.write("main.prvb", source);
    success(w.run(&["typecheck", "main.prvb"]));
    for wrong in ["Receipt<b, n>", "Receipt<a, m>"] {
        w.write(
            "main.prvb",
            source.replace("-> Receipt<a, n>", &format!("-> {wrong}")),
        );
        let bad = w.run(&["typecheck", "main.prvb"]);
        assert!(!bad.status.success());
        assert!(
            text(&bad).contains(&format!("expected `{wrong}`, found `Receipt<a, n>`")),
            "{}",
            text(&bad)
        );
    }
    w.write(
        "main.prvb",
        r#"use std::heap::Receipt;
use foundation::mem::Loc;
fn fake<a: Loc, b: Loc, n: Nat>(real: Receipt<a, n>) -> Receipt<b, n> {
    let Receipt { w, start, born, token, entry, says } = real;
    Receipt { w, start, born, token, entry, says }
}
fn main() {}
"#,
    );
    // neither taken apart nor put together
    let forged = w.run(&["typecheck", "main.prvb"]);
    assert!(!forged.status.success());
    for field in ["w", "start", "born", "token", "entry", "says"] {
        let sealed = format!("the field `{field}` of `Receipt` is visible only");
        assert_eq!(
            text(&forged).matches(&sealed).count(),
            2,
            "{}",
            text(&forged)
        );
    }
}

// RFC 0094 owns the paper cases on #349. Exercise their unchanged source
// on this implementation branch, including the proof checker.
#[test]
fn logical_constants_in_claim_indices_and_proofs() {
    for (source, diagnostic) in [
        (
            include_str!("const-logical/index-names-constant.accept.prvb"),
            None,
        ),
        (
            include_str!("const-logical/initializer-calls-logic-fn.accept.prvb"),
            None,
        ),
        (
            include_str!("const-logical/value-in-logic.accept.prvb"),
            None,
        ),
        (
            include_str!("const-logical/index-other-constant.reject.prvb"),
            Some("P0200"),
        ),
        (
            include_str!("const-logical/initializer-calls-runtime-fn.reject.prvb"),
            Some("P0230"),
        ),
        (
            include_str!("const-logical/unfold-wrong-value.reject.prvb"),
            Some("P0312"),
        ),
    ] {
        let w = Workspace::new();
        w.write("main.prvb", source);
        let result = w.run(&["check", "main.prvb"]);
        if let Some(code) = diagnostic {
            assert!(
                !result.status.success() && text(&result).contains(code),
                "{source}\n{}",
                text(&result)
            );
        } else {
            success(result);
        }
    }
}

// `const.expr`, `const.eval`: operators in an initializer are worked out when
// the program is compiled.
#[test]
fn constants_compute_with_operators() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        "\
const BLOCK: usize = 4096;
const MASK: usize = BLOCK - 1;
const BIG: usize = 1 << 20;
const PAGES: usize = BIG / BLOCK;
const ALL: usize = !0;
const LOW: i32 = -(5 + 3);
const BYTE: u8 = (BLOCK >> 5) as u8 - 1;
const WITHIN: bool = 1 < PAGES <= 256 && !(MASK != 4095);
const GUARDED: bool = LOW == 0 || 40 / LOW == -5;
const LETTER: u32 = 'a' as u32;
const TABLE: [u32; 3] = [1 + 1, 2 * 2, LETTER];
const PAIR: (u8, bool) = (200 + 55, 1 < PAGES);
const FLIP: i8 = !-128;
const SHR: i32 = -3 >> 1;

#[derive(Literal)]
struct Size<T> { wide: T, low: u16 }
const SIZE: Size<u64> = Size { wide: 1 << 40, low: 256 * 2 - 1 };
static PAIRS: [u32; 2] = [LETTER * 2, LETTER + 1];

fn mask() -> (r: usize) gives(@(r === 4095)) { MASK }
fn within(n: usize) -> (r: usize) gives(@(r < BLOCK)) { n % BLOCK }

fn main() -> u32 {
    let numbers = BIG == 1048576 && ALL == usize::MAX && LOW == -8 && BYTE == 127;
    let truths = WITHIN && GUARDED && PAIR.1;
    let rest = PAIR.0 == 255 && FLIP == 127 && SHR == -2 && PAIRS[0] == 194 && PAIRS[1] == 98;
    let t = TABLE;
    let table = t[0] == 2 && t[1] == 4 && t[2] == 97;
    let s = SIZE;
    let size = s.wide == 1099511627776 && s.low == 511;
    if numbers && truths && rest && table && size && mask() == 4095 && within(4097) == 1 { 0 } else { 1 }
}
",
    );
    success(w.run(&["run", "main.prvb"]));

    for (source, code, found) in [
        (
            "const A: u8 = 200 + 56;",
            "P0207",
            "`200 + 56` overflows `u8`",
        ),
        (
            "const A: u8 = 200 + 100 - 100;",
            "P0207",
            "`200 + 100` overflows `u8`",
        ),
        (
            "const A: usize = 1; const B: usize = A - 2;",
            "P0207",
            "less than 0",
        ),
        (
            "const A: i32 = 0; const B: i32 = 5 / A;",
            "P0207",
            "`5 / 0` divides by 0",
        ),
        (
            "const A: i8 = -128; const B: i8 = A % -1;",
            "P0207",
            "the least `i8` divided by -1",
        ),
        (
            "const A: u8 = 256u32 as u8;",
            "P0207",
            "out of the range of `u8`",
        ),
        (
            "fn f() -> u32 { 1 } const A: u32 = f() + 1;",
            "P0330",
            "a constant cannot call a function",
        ),
        (
            "const A: u8 = 1u32 + 1;",
            "P0200",
            "expected `u8`, found `u32`",
        ),
        // reported once, where it stands
        (
            "const A: u8 = 200 + 56; const B: u8 = A + 1; const C: u8 = A;",
            "P0207",
            "`200 + 56`",
        ),
        // the values that it works on, whatever stands for them
        (
            "const A: (u8, [u8; 2]) = (200, [1, 100]); const B: u8 = A.0 + A.1[1];",
            "P0207",
            "`200 + 100` overflows `u8`",
        ),
        (
            "const A: u32 = 300; const B: u8 = A as u8;",
            "P0207",
            "`300 as u8` overflows `u8`",
        ),
        (
            "const A: i8 = -128; const B: i8 = -A;",
            "P0207",
            "`-(-128)` overflows `i8`",
        ),
    ] {
        w.write("main.prvb", format!("{source}\nfn main() {{}}\n"));
        let result = w.run(&["check", "main.prvb"]);
        let shown = text(&result);
        assert!(
            !result.status.success() && shown.contains(found),
            "{source}\n{shown}"
        );
        assert_eq!(shown.matches("error[").count(), 1, "{source}\n{shown}");
        assert!(shown.contains(code), "{source}\n{shown}");
    }
}

// `const.use`: a constant with parts in logical code, and an associated one.
#[test]
fn contracts_name_constants_with_parts() {
    let accepted = "\
const PRIMES: [u32; 3] = [2, 3, 5];
const PAIR: (u32, bool) = (3, true);
const NOTHING: () = ();

#[derive(Literal)]
struct Size { width: u32, open: bool }
#[derive(Literal)]
enum Shape { Empty, Square(u32) }
const DOOR: Size = Size { width: 90, open: false };
const TILE: Shape = Shape::Square(4);

fn next(x: usize) -> (r: usize) needs(@(x < usize::MAX)) gives(@(r === x + 1)) { x + 1 }
fn primes() -> (r: [u32; 3]) gives(@(r === PRIMES)) { PRIMES }
fn first() -> (r: u32) gives(@(r === PAIR.0)) { PAIR.0 }
fn nothing() -> (r: ()) gives(@(r === NOTHING)) { NOTHING }
fn door() -> (r: Size) gives(@(r === DOOR)) { DOOR }
fn narrow(x: u32) -> (r: u32) needs(@(x < DOOR.width)) gives(@(r === x)) { x }
fn tile() -> (r: Shape) gives(@(r === TILE)) { TILE }

fn main() -> u32 {
    let d = door();
    let same: @(d.width === DOOR.width) = _;
    let w: @(d.width === 90) = _;
    if next(6) == 7 && first() == 3 { narrow(89) - 89 } else { 1 }
}
";
    let w = Workspace::new();
    w.write("main.prvb", accepted);
    success(w.run(&["run", "main.prvb"]));

    for (from, to) in [
        ("next(6)", "next(usize::MAX)"),
        ("{ PRIMES }", "{ [2, 3, 7] }"),
        ("{ PAIR.0 }", "{ 4 }"),
        ("{ DOOR }", "{ Size { width: 90, open: true } }"),
        ("narrow(89)", "narrow(90)"),
        ("{ TILE }", "{ Shape::Empty }"),
    ] {
        assert_eq!(accepted.matches(from).count(), 1, "{from}");
        w.write("main.prvb", accepted.replace(from, to));
        let result = w.run(&["check", "main.prvb"]);
        assert!(
            !result.status.success() && text(&result).contains("P0312"),
            "{to}\n{}",
            text(&result)
        );
    }
}

#[test]
fn ordinary_methods_and_explicit_lending_are_independent() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"shared_receivers\"\n");
    w.write(
        "src/main.prvb",
        r#"
struct Owner { x: u32 }
impl Owner { fn get(&self) -> u32 { self.x } }
fn main() -> u32 {
    let owner = Owner { x: 21u32 };
    owner.get().wrapping_add(using owner.x.lend() as r { r.get() })
}
"#,
    );
    let out = w.run(&["run", "--backend", "c"]);
    assert_eq!(out.status.code(), Some(42), "{}", text(&out));
    w.write(
        "src/main.prvb",
        r#"
struct Owner { x: u32 }
impl Owner { fn get(&self, x: u32) -> u32 { x } }
fn main() { let owner = Owner { x: 21u32 }; let _ = owner.get(); }
"#,
    );
    let out = w.run(&["check"]);
    assert!(
        !out.status.success() && text(&out).contains("argument"),
        "{}",
        text(&out)
    );
}

#[test]
fn projected_callback_bounds_follow_the_selected_source() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"projected_calls\"\n");
    let source = r#"
pub trait Op<A> {
    type Output;
    fn eval(&self, x: A) -> Self::Output;
}
pub trait Source {
    type Value;
    fn read(&self) -> Self::Value;
    fn transform<F: Op<Self::Value>>(&self, f: F) -> F::Output {
        f.eval(self.read())
    }
}
pub struct Number {}
impl Source for Number {
    type Value = u32;
    fn read(&self) -> u32 { 21 }
}
pub struct Times {}
impl Op<u32> for Times {
    type Output = u32;
    fn eval(&self, x: u32) -> u32 { x.wrapping_add(x) }
}
fn apply<S: Source, F: Op<S::Value>>(s: S, f: F) -> F::Output {
    s.transform(f)
}
fn main() -> u32 {
    let n = Number {};
    let a = n.transform(|x| x.wrapping_add(x));
    let b = apply(Number {}, Times {});
    if a == b { b } else { 0 }
}
"#;
    w.write("src/main.prvb", source);
    let result = w.run(&["run", "--backend", "c"]);
    assert_eq!(result.status.code(), Some(42), "{}", text(&result));

    // Keep both implementations valid, but change the input required by
    // Source. The unrelated Op<u32> dictionary must no longer apply.
    w.write(
        "src/main.prvb",
        source
            .replace("type Value = u32", "type Value = u8")
            .replace("fn read(&self) -> u32", "fn read(&self) -> u8")
            .replace(
                "let a = n.transform(|x| x.wrapping_add(x));",
                "let a = 42u32;",
            ),
    );
    let result = w.run(&["check"]);
    assert!(
        !result.status.success()
            && text(&result).contains("Op")
            && !text(&result).contains("P0907"),
        "{}",
        text(&result)
    );
}

#[test]
fn projected_where_bounds_belong_to_the_method_and_follow_generic_calls() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"projected_where\"\n");
    let source = r#"
use std::cmp::{Ord, Ordering};
pub trait Source {
    type Value;
    fn get(self) -> Self::Value;
    fn pair(self) -> (Self::Value, Self::Value) where Self::Value: Copy {
        let x = self.get();
        (x, x)
    }
    fn greatest(self, other: Self::Value) -> Self::Value where Self::Value: Ord {
        choose(self.get(), other)
    }
}
fn choose<A: Ord>(x: A, y: A) -> A {
    match x.cmp(&y) { Ordering::Greater => x, _ => y, }
}
pub struct Number {}
impl Source for Number {
    type Value = u32;
    fn get(self) -> u32 { 42 }
}
pub struct Unordered {}
impl Source for Unordered {
    type Value = Unordered;
    fn get(self) -> Unordered { self }
    fn greatest(self, other: Unordered) -> Unordered { other }
}
fn relay<S: Source>(s: S, x: S::Value) -> S::Value where S::Value: Ord {
    s.greatest(x)
}
fn main() -> u32 {
    let _unused = Unordered {}.get();
    let pair = Number {}.pair();
    relay(Number {}, pair.1)
}
"#;
    w.write("src/main.prvb", source);
    for backend in backends() {
        let output = w.run(&["run", "--backend", backend]);
        assert_eq!(output.status.code(), Some(42), "{}", text(&output));
    }
    for (invalid, bound) in [
        (source.replace("where S::Value: Ord", ""), "Ord"),
        (
            source.replace("Unordered {}.get()", "Unordered {}.greatest(Unordered {})"),
            "Ord",
        ),
        (
            source.replace("Unordered {}.get()", "Unordered {}.pair()"),
            "Copy",
        ),
    ] {
        w.write("src/main.prvb", &invalid);
        let result = w.run(&["check"]);
        let log = text(&result);
        assert!(
            !result.status.success()
                && log.contains(bound)
                && !log.contains("P0907")
                && !log.contains("P0300"),
            "{log}"
        );
    }
}

#[test]
fn nested_projected_bounds_dispatch_constrained_defaults() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"nested_bounds\"\n");
    let source = r#"
use std::cmp::{Ord, Ordering};
pub trait Boxed {
    type Value;
    fn open(self) -> Self::Value;
}
pub trait Source {
    type Part;
    fn get(self) -> Self::Part;
    fn greater(self, other: <Self::Part as Boxed>::Value) -> <Self::Part as Boxed>::Value
    where <Self::Part as Boxed>::Value: Ord, Self::Part: Boxed {
        choose(self.get().open(), other)
    }
}
fn choose<A: Ord>(x: A, y: A) -> A {
    match x.cmp(&y) { Ordering::Greater => x, _ => y, }
}
pub struct Number {}
impl Boxed for Number {
    type Value = u32;
    fn open(self) -> u32 { 42 }
}
pub struct Outer {}
impl Source for Outer {
    type Part = Number;
    fn get(self) -> Number { Number {} }
}
fn relay<S: Source>(s: S, x: <S::Part as Boxed>::Value) -> <S::Part as Boxed>::Value
where S::Part: Boxed, <S::Part as Boxed>::Value: Ord { s.greater(x) }
pub struct Custom {}
impl Source for Custom {
    type Part = Number;
    fn get(self) -> Number { Number {} }
    fn greater(self, other: u32) -> u32 { other }
}
fn main() -> u32 {
    if relay(Outer {}, 2u32) == 42u32 && (Custom {}).greater(3u32) == 3u32 {
        relay(Custom {}, 2u32)
    } else { 0u32 }
}
"#;
    w.write("src/main.prvb", source);
    for backend in backends() {
        let output = w.run(&["run", "--backend", backend]);
        assert_eq!(output.status.code(), Some(2), "{}", text(&output));
    }
    w.write(
        "src/main.prvb",
        source.replace(", <S::Part as Boxed>::Value: Ord", ""),
    );
    let output = w.run(&["check"]);
    assert!(
        !output.status.success() && text(&output).contains("Ord"),
        "{}",
        text(&output)
    );
}

#[test]
fn constrained_defaults_require_receiver_evidence_only_when_called() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"receiver_bound\"\n");
    let source = r#"
pub trait Extra {
    fn value(self) -> u32;
}
pub trait Source {
    fn get(self) -> u32;
    fn special(self) -> u32 where Self: Extra { self.value() }
}
pub struct Plain {}
impl Source for Plain {
    fn get(self) -> u32 { 1 }
}
pub struct Inherited {}
impl Source for Inherited {
    fn get(self) -> u32 { 0 }
}
impl Extra for Inherited {
    fn value(self) -> u32 { 2 }
}
pub struct Custom {}
impl Source for Custom {
    fn get(self) -> u32 { 0 }
    fn special(self) -> u32 { 39 }
}
impl Extra for Custom {
    fn value(self) -> u32 { 0 }
}
fn relay<S: Source>(s: S) -> u32 where S: Extra { s.special() }
fn read<S: Source>(s: S) -> u32 { s.get() }
fn main() -> u32 {
    read(Plain {}).wrapping_add(relay(Custom {})).wrapping_add(relay(Inherited {}))
}
"#;
    w.write("src/main.prvb", source);
    for backend in backends() {
        let output = w.run(&["run", "--backend", backend]);
        assert_eq!(output.status.code(), Some(42), "{}", text(&output));
    }
    w.write(
        "src/main.prvb",
        source.replace("read(Plain {})", "Plain {}.special()"),
    );
    let output = w.run(&["check"]);
    assert!(
        !output.status.success() && text(&output).contains("Extra"),
        "{}",
        text(&output)
    );
}

#[test]
fn direct_capture_call_and_storage() {
    for case in [
        "caller", "direct", "empty", "mixed", "private", "stable", "stored",
    ] {
        check_package_case(&format!("direct-captures/{case}.accept"), false, None);
    }
    for (case, code) in [
        ("duplicate", "P0202"),
        ("absent", "P0209"),
        ("shared", "P0210"),
        ("immutable", "P0210"),
        ("lent", "P0211"),
        ("initializer", "P0010"),
        ("rest", "P0010"),
    ] {
        check_package_case(&format!("direct-captures/{case}.reject"), false, Some(code));
    }
    check_package_case("direct-captures/stale.reject", false, Some("P0312"));
    check_package_case("direct-captures/move-prefix.reject", false, Some("P0010"));
}

#[test]
fn callback_loans_follow_argument_order() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"callback_order\"\n");
    let functions = r#"
fn update(x: &mut u32) -> u32 { x = 21u32; x }
fn earlier(x: u32, f: || -> u32) -> u32 { x.wrapping_add(f()) }
fn later(f: || -> u32, x: u32) -> u32 { x.wrapping_add(f()) }
"#;
    w.write(
        "src/main.prvb",
        format!(
            "{functions}fn main() -> u32 {{ let mut x = 0u32; earlier(update(&mut x), [&x] || x) }}"
        ),
    );
    let run = w.run(&["run"]);
    assert_eq!(run.status.code(), Some(42), "{}", text(&run));
    w.write(
        "src/main.prvb",
        format!(
            "{functions}fn main() -> u32 {{ let mut x = 0u32; later([&x] || x, update(&mut x)) }}"
        ),
    );
    // A place is borrowed for the call, so an argument that stands later may
    // still change it. This is what `later(&x, update(&mut x))` does.
    let run = w.run(&["run"]);
    assert_eq!(run.status.code(), Some(42), "{}", text(&run));
}

#[test]
fn direct_capture_across_modules() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"cross_callback\"\n");
    w.write(
        "src/calls.prvb",
        r#"
pub fn twice(f: ||) { f(); f(); }
pub fn apply(f: |u32| -> u32) -> u32 { f(1u32) }
"#,
    );
    w.write(
        "src/main.prvb",
        r#"
mod calls;
fn main() -> u32 {
    let mut x = 36u32;
    calls::twice([&mut x] || { x=x.wrapping_add(2u32); });
    let inc=|v| v.wrapping_add(1u32);
    calls::apply(inc).wrapping_add(x)
}"#,
    );
    let run = w.run(&["run"]);
    assert_eq!(run.status.code(), Some(42), "{}", text(&run));
}

#[test]
fn direct_capture_local_rejection() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"capture_errors\"\n");
    for (body, code) in [
        ("let mut n=1u32;let f=[&n] || n;n=42u32;f()", "P0307"),
        ("let mut n=1u32;let f=[&mut n] || {n=42u32;};f();n", "P0307"),
        (
            "let v=2u32;let f=[v] |x| x.wrapping_add(v);let _a=f(38u32);f(true)",
            "P0200",
        ),
        ("let n=2u32;let f=[&n] || n;let _s=Stage{f:f};0u32", "P0211"),
        ("let n=2u32;let f=|| n;f()", "P0209"),
        ("let n=2u32;let f=[n] |n| n;f(1u32)", "P0202"),
        ("let x=X{n:1u32};let f=[x] || x.n;let _n=x.n;f()", "P0310"),
    ] {
        w.write(
            "src/main.prvb",
            format!("struct X{{ n:u32 }} struct Stage<T>{{ f:T }} fn main()->u32 {{ {body} }}"),
        );
        let out = w.run(&["check"]);
        assert!(
            !out.status.success() && text(&out).contains(code),
            "{body}: {}",
            text(&out)
        );
    }
}

#[test]
fn callback_loans_reject_escape_and_overlap() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"generic_loans\"\n");
    let api = r#"
trait Act { fn run(&mut self) -> bool; }
fn change(n: &mut u32) -> u32 { n = 1u32; n }
fn generic<F: Act>(mut f: F) -> bool { f.run() }
fn call(f: || -> bool, _n: u32) -> bool { f() }
fn escape<F: Act>(mut f: F) -> F { let _b = f.run(); f }
fn relay<F: Act>(f: F) -> F { escape(f) }
struct Saved<F> { f: F }
fn store<F: Act>(f: F) -> Saved<F> { Saved { f: f } }
fn save<F: Act>(f: F) -> Saved<F> { store(f) }
fn forward(f: || -> bool, n: u32) -> bool { call(f, n) }
"#;
    for (body, code) in [
        ("let _b=generic([&k] || k==1u32);", "P0211"),
        ("let f=[&k] || k==1u32; let _b=generic(f);", "P0211"),
        ("let _m=r.map([&k] |x| x.wrapping_add(k));", "P0211"),
        ("let _m=escape([&k] || k==1u32);", "P0211"),
        ("let _m=relay([&k] || k==1u32);", "P0211"),
        ("let _m=save([&k] || k==1u32);", "P0211"),
        ("let _b=r.any([&mut r] |x| r.next()==Some(x));", "P0307"),
        ("let _b=call([&k] || k,0u32);", "P0200"),
        ("let _b=r.any([&k] |x| { k=x; true });", "P0210"),
        ("let _b=r.any([&k] |x| x==k || x==z);", "P0209"),
    ] {
        w.write(
            "src/main.prvb",
            format!(
                "{api}fn main()->u32 {{let mut k=4u32;let z=5u32;let mut r=1u32..4u32;{body}0u32}}"
            ),
        );
        let out = w.run(&["check"]);
        assert!(
            !out.status.success() && text(&out).contains(code),
            "{body}: {}",
            text(&out)
        );
    }
}

#[test]
fn callback_loans_preserve_callee_names() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"module_loans\"\n");
    w.write(
        "src/main.prvb",
        r#"
mod source;
fn adjust(v: u32) -> u32 { v.wrapping_add(1u32) }
fn main() -> u32 {
    let x = 42u32;
    if source::consume(40u32, [&x] |a| a == x) { 42u32 } else { 1u32 }
}
"#,
    );
    w.write(
        "src/source.prvb",
        r#"
pub trait Test { fn check(&self, v: u32) -> bool; }
pub fn adjust(v: u32) -> u32 { v.wrapping_add(2u32) }
pub fn consume(v: u32, f: |u32| -> bool) -> bool { finish(f, v) }
pub fn finish(f: |u32| -> bool, v: u32) -> bool { f(adjust(v)) }
"#,
    );
    let run = w.run(&["run"]);
    assert_eq!(run.status.code(), Some(42), "{}", text(&run));
}

#[test]
fn callback_loans_dispatch_across_modules() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"callback_dispatch\"\n");
    w.write(
        "src/main.prvb",
        r#"
mod source;
use source::Ask;
struct S {}
impl Ask for S {
    fn ask(&self, f: |u32| -> u32) -> u32 { source::run(f, 41u32) }
}
fn through<A: Ask>(s: A) -> u32 {
    let k = 1u32;
    s.ask([&k] |x| x.wrapping_add(k))
}
fn main() -> u32 { through(S {}) }
"#,
    );
    w.write(
        "src/source.prvb",
        r#"
pub trait Test { fn test(&self, x: u32) -> u32; }
pub fn run(f: |u32| -> u32, x: u32) -> u32 { f(x) }
pub trait Ask {
    fn ask(&self, f: |u32| -> u32) -> u32 { run(f, 40u32) }
}
"#,
    );
    let run = w.run(&["run"]);
    assert_eq!(run.status.code(), Some(42), "{}", text(&run));
}

#[test]
fn callback_loans_enforce_contracts_and_storage() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"callback_contracts\"\n");
    let api = r#"
use std::perm::Fungible;
trait Action {
    type Power: ?Discard + Fungible;
    fn run(&mut self, x: u32) -> u32 needs(&Self::Power);
}
fn run<F: Action>(mut f: F) -> u32 needs(&F::Power) { f.run(41u32) }
fn pass<T>(x: T, f: |x: T| -> u32) -> u32 { f(x) }
struct Saved<F> { f: F }
fn save<F: Action>(f: F) -> Saved<F> { let alias = f; Saved { f: alias } }
"#;
    for (body, code) in [
        (
            "run([k] |x| needs(&std::perm::Abort) { assert(x > 0u32); x.wrapping_add(k) })",
            "P0224",
        ),
        ("pass<bool>(41u32, [&k] |x| x.wrapping_add(k))", "P0200"),
        (
            "let f: fn(u32) -> u32 = [k] |x| x.wrapping_add(k); f(41u32)",
            "P0226",
        ),
        (
            "let f: fn(u32) -> u32 = |x| x.wrapping_add(k); f(41u32)",
            "P0209",
        ),
        (
            "let f: fn(u32) -> u32 = |x| { assert(x > 0u32); x }; f(41u32)",
            "P0224",
        ),
        ("let _s = save([&k] |x| x.wrapping_add(k)); 0u32", "P0211"),
        (
            "let f = [&k] |x| x.wrapping_add(k); let g = f; let _s = save(g); 0u32",
            "P0211",
        ),
    ] {
        w.write(
            "src/main.prvb",
            format!("{api} fn main() -> u32 {{ let k = 1u32; {body} }}"),
        );
        let check = w.run(&["check"]);
        assert!(
            !check.status.success() && text(&check).contains(code),
            "{body}: {}",
            text(&check)
        );
    }
}

#[test]
fn callback_loans_accessor_keeps_implicit_permissions_until_release() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        r#"
struct Cell { n: u32 }
impl Cell {
    fn view(&mut self) -> &u32 needs(&((), ((), ()))) { &self.n }
}
fn main() -> u32 {
    let mut x = Cell { n: 41u32 };
    let n = { let slot = &x.view(); slot };
    x.n = n.wrapping_add(1u32);
    x.n
}
"#,
    );
    let out = w.run(&["run", "main.prvb"]);
    assert_eq!(out.status.code(), Some(42), "{}", text(&out));
}

#[test]
fn callback_loans_exclusive_group_in_one_place_or_in_parts() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"exclusive_group\"\n");
    let source = r#"
fn borrow() needs(_g: &mut ((), ((), ()))) {}
fn forward() needs(g: &mut ((), ((), ()))) { borrow() # (&mut g); }
fn separate() needs(a: &mut (), b: &mut ((), ())) { borrow(); }
fn main() -> u32 {
    let mut group = ((), ((), ()));
    forward() # (&mut group);
    let mut first = ();
    let mut rest = ((), ());
    separate() # (&mut first, &mut rest);
    42u32
}
"#;
    w.write("src/main.prvb", source);
    let out = w.run(&["run"]);
    assert_eq!(out.status.code(), Some(42), "{}", text(&out));
}

#[test]
fn generic_functions_call_pointers_whose_types_name_their_parameters() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"generic_pointers\"\n");
    w.write(
        "src/main.prvb",
        r#"
struct Job<T> { step: fn(&mut T, &u32) -> u32 }

fn through<T>(ctx: &mut T, n: &u32, f: fn(&mut T, &u32) -> u32) -> u32 { f(&mut ctx, &n) }
fn field<T>(ctx: &mut T, n: &u32, job: &Job<T>) -> u32 { (job.step)(&mut ctx, &n) }
fn value<T, U>(x: T, f: fn(T) -> U) -> U { f(x) }

fn keep(ctx: &mut u64, n: &u32) -> u32 { ctx = 4u64; n }
fn both(ctx: &mut (u8, u32), n: &u32) -> u32 { ctx.0 = 1u8; ctx.1.wrapping_add(n) }
fn half(x: u64) -> u8 { if x == 4u64 { 2u8 } else { 0u8 } }

fn main() -> u32 {
    let mut x = 3u64;
    let mut pair = (0u8, 30u32);
    let n = 5u32;
    let job = Job { step: both };
    let a = through(&mut x, &n, keep);
    let b = field(&mut pair, &n, &job);
    let c = value(x, half);
    if pair.0 == 1u8 && c == 2u8 { a.wrapping_add(b).wrapping_add(2u32) } else { 0u32 }
}
"#,
    );
    for backend in backends() {
        for profile in ["dev", "release"] {
            let out = w.run(&["run", "--backend", backend, "--profile", profile]);
            let code = out.status.code();
            assert_eq!(code, Some(42), "{backend} {profile}: {}", text(&out));
        }
    }
}

#[test]
fn callback_loans_nested_groups_across_backends() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"nested_loans\"\n");
    w.write(
        "src/main.prvb",
        r#"
use std::lifetime::Alive;
fn read(x: &((u32, bool), u32)) -> u32 {
    if (x.0).1 { (x.0).0.wrapping_add(x.1) } else { 0u32 }
}
fn forward(f: fn(&((u32, bool), u32)) -> u32, x: &((u32, bool), u32)) -> u32 { f(&x) }
fn main() -> u32 needs(Abort) {
    let inputs = ((10u32, true), 9u32);
    let a = forward(read, &inputs);
    let b = 20u32;
    using<k> a.lend() as r {
        using<j> b.lend() as s {
            (3u32..4u32).map([r,s] |x| -> u32 needs(&Alive<k>, &Alive<j>) { x.wrapping_add(r.get()).wrapping_add(s.get()) })
                .map(|x| x).rev().sum()
        }
    }
}
"#,
    );
    for backend in backends() {
        for profile in ["dev", "release"] {
            let out = w.run(&["run", "--backend", backend, "--profile", profile]);
            assert_eq!(
                out.status.code(),
                Some(42),
                "{backend} {profile}: {}",
                text(&out)
            );
        }
    }
}

/// `assert!` in a closure needs the permission `Abort`, not the function
/// `abort` that it calls.
#[test]
fn a_closure_that_asserts_borrows_abort() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"closure_asserts\"\n");
    w.write(
        "src/main.prvb",
        include_str!("../../elab/tests/closure-asserts.prvb"),
    );
    let out = w.run(&["run"]);
    assert_eq!(out.status.code(), Some(42), "{}", text(&out));
}

/// An impl may restate its trait's contract when it has const parameters
/// beside type parameters.
#[test]
fn an_impl_with_a_const_parameter_restates_its_contract() {
    returns_42_everywhere(
        "const_parameter_in_impl_contract",
        include_str!("../../elab/tests/const-parameter-in-impl-contract.prvb"),
    );
}

/// A call takes a free value for an entry of `needs`, and says that the only
/// one is held when there is no other.
#[test]
fn a_call_finds_a_free_value_for_an_entry() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"free_entry\"\n");
    let source = include_str!("../../elab/tests/free-entry.prvb");
    w.write("src/main.prvb", source);
    let out = w.run(&["run"]);
    assert_eq!(out.status.code(), Some(42), "{}", text(&out));
    for body in ["let _held = &mut only; write();", "write_with(&mut only);"] {
        let held = format!("{source}\nfn held() needs(only: &mut Book) {{ {body} }}\n");
        w.write("src/main.prvb", &held);
        let out = w.run(&["run"]);
        assert!(!out.status.success(), "{body}");
        assert!(text(&out).contains("P0307"), "{body}: {}", text(&out));
    }
}

/// A slice is an address and a length, so a generic function that takes one
/// by `&T` is not compiled through its shared body.
#[test]
fn closures_borrow_slices_and_text() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"borrows_slice\"\n");
    w.write(
        "src/main.prvb",
        include_str!("../../elab/tests/closure-borrows-slice.prvb"),
    );
    for backend in backends() {
        for profile in ["dev", "release"] {
            let out = w.run(&["run", "--backend", backend, "--profile", profile]);
            assert_eq!(
                out.status.code(),
                Some(42),
                "{backend} {profile}: {}",
                text(&out)
            );
        }
    }
}

/// Runs a program that returns 42 on every backend, in both profiles.
#[track_caller]
fn returns_42_everywhere(name: &str, source: &str) {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", format!("[package]\nname = \"{name}\"\n"));
    w.write("src/main.prvb", source);
    for backend in backends() {
        for profile in ["dev", "release"] {
            let out = w.run(&["run", "--backend", backend, "--profile", profile]);
            let code = out.status.code();
            assert_eq!(code, Some(42), "{backend} {profile}: {}", text(&out));
        }
    }
}

/// RFC 0136, with proofs in nested tuples, in the middle and about a unit.
#[test]
fn tuples_of_places_carry_proofs() {
    returns_42_everywhere(
        "place_proofs",
        include_str!("../../elab/tests/places-with-proofs.prvb"),
    );
}

/// RFC 0123, with facts about borrowed and owned captures, in closures that
/// are passed, kept in a `let` and nested.
#[test]
fn closures_list_facts() {
    returns_42_everywhere(
        "closure_facts",
        include_str!("../../elab/tests/closure-facts.prvb"),
    );
}

/// A closure uses nothing that it doesn't list (`fn.capture.all`), however
/// it is used. The message says what to write.
#[test]
fn what_a_closure_does_not_list_is_named() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"unlisted\"\n");
    let abort = "Write `needs(&Abort)` after its parameters";
    let fact = "a closure knows only the facts that it lists";
    for (body, said) in [
        ("apply(|x| { assert!(x < 9); x })", abort),
        ("let f = |x: u32| { assert!(x < 9); x }; f(1)", abort),
        ("(0u32..3).map(|x| { assert!(x < 9); x }).sum()", abort),
        (
            "let n = 1u32; using n.lend() as r { (0u32..3).filter([r] |x| x < r.get()).sum() }",
            "Write `needs(&Alive<..>)` after its parameters",
        ),
        ("let i = 1usize; apply([&xs, i] |x| xs[i])", fact),
        ("let i = 1usize; apply([&xs, &i] |x| xs[i])", fact),
    ] {
        let program = |body: &str| {
            format!(
                "fn apply(f: |u32| -> u32) -> u32 {{ f(1) }}\n\
                 fn run(xs: &[u32; 4]) -> u32 needs(&Abort) {{ {body} }}\n\
                 fn main() -> u32 {{ 0 }}\n"
            )
        };
        w.write("src/main.prvb", program(body));
        let out = w.run(&["check"]);
        assert!(!out.status.success(), "{body}");
        assert!(text(&out).contains(said), "{body}: {}", text(&out));
    }
}

/// What is wrong with a listed fact is said at the entry or at the proof.
#[test]
fn wrong_facts_in_a_closures_list_are_explained() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"wrong_facts\"\n");
    for (body, said) in [
        (
            "let h: @(1 < 2) = _; apply([&h] |x| x)",
            "a closure lists a proof by itself, without a mode",
        ),
        (
            "let n = 1u32; apply([@(n < 9), n] |x| x)",
            "the closure lists `n` after a fact about it",
        ),
        (
            "let n = 1u32; let h = lemma(n); apply([n, h] |x| x)",
            "cannot yet tell what `h` proves in a closure's list",
        ),
        (
            "let mut n = 1u32; let h: @(n < 9) = _; n = 20; apply([n, h] |x| x)",
            "`n` has changed since `h` was proved",
        ),
        (
            "let mut n = 1u32; let h: @(n < 9) = _; n = 20; need(n, h)",
            "`n` has changed since `h` was proved",
        ),
        // the function's own `n` did not change
        (
            "let n = 1u32; let h: @(n < 9) = _; let mut n = 20u32; n = 21; need(n, h)",
            "the term does not have the expected logical type",
        ),
    ] {
        w.write(
            "src/main.prvb",
            format!(
                "fn apply(f: |u32| -> u32) -> u32 {{ f(1) }}\n\
                 fn need(n: u32, h: @(n < 9)) -> u32 {{ n }}\n\
                 fn lemma(n: u32) -> @(n <= n) {{ _ }}\n\
                 fn main() -> u32 {{ {body} }}\n"
            ),
        );
        let out = w.run(&["check"]);
        assert!(!out.status.success(), "{body}");
        assert!(text(&out).contains(said), "{body}: {}", text(&out));
    }
}

/// A closure's body is also the `logic fn` of the trait that it stands for
/// (`fn.closure.function`), and its caller knows what it says.
#[test]
fn closures_are_also_read_as_logic() {
    returns_42_everywhere(
        "closure_read_as_logic",
        include_str!("../../elab/tests/closure-read-as-logic.prvb"),
    );
}

/// A closure without parameters is the job of a thread (`thread.start`), and
/// may name what its method is given (`fn.closure.generics`,
/// `fn.closure.needs.method`).
#[test]
fn closures_are_the_jobs_of_threads() {
    returns_42_everywhere(
        "closures_as_jobs",
        include_str!("../../elab/tests/closures-as-jobs.prvb"),
    );
}

/// Names that fit no parameter of the method, and entries that it isn't given.
#[test]
fn wrong_names_and_entries_of_a_job_are_explained() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"jobs\"\n");
    for (body, said) in [
        ("spawn([n]<t, u> || n).or_abort()", "`u` stands for nothing"),
        (
            "spawn([n]<> || n).or_abort()",
            "this closure leaves out `t`",
        ),
        (
            "spawn([n]<t: Lifetime> || n).or_abort()",
            "`t` has another bound",
        ),
        ("spawn([n]<t, t> || n).or_abort()", "`t` is declared twice"),
        (
            "let f = [n]<t> || n; f(); spawn([n] || n).or_abort()",
            "nothing says what the names in angle brackets stand for",
        ),
        (
            "call([n]<t> || n); spawn([n] || n).or_abort()",
            "nothing says what the names in angle brackets stand for",
        ),
        (
            "get([]<T> |x| x); spawn([n] || n).or_abort()",
            "a closure cannot name the parameter `T` of `get` yet",
        ),
        (
            "spawn([n] || needs(a: &Abort) { n }).or_abort()",
            "no call supplies `a: &Abort`",
        ),
        (
            "spawn([n]<t> || needs(c: &mut Current<t>) { n }).or_abort()",
            "no call supplies `c: &mut Current<t>`",
        ),
        (
            "spawn([n]<t> || needs(c: &Current<s>) { n }).or_abort()",
            "no call supplies `c: &Current<s>`",
        ),
        (
            "spawn([n]<t> || needs(c: &Current<t>, d: &Current<t>) { n }).or_abort()",
            "`Current<t>` is listed twice",
        ),
        (
            "spawn([n] || on<s>(n)).or_abort()",
            "mentions `s`, which names something of this context",
        ),
        (
            "spawn([&n] || n).or_abort()",
            "cannot keep a closure with a borrowed capture of `n`",
        ),
    ] {
        w.write(
            "src/main.prvb",
            format!(
                "use std::perm::Abort;\n\
                 use std::thread::{{Current, Thread, ThreadId, spawn}};\n\
                 trait Get {{ fn get<T>(&self, x: u32) -> u32; }}\n\
                 fn get<F: Get>(f: F) -> u32 {{ f.get<u8>(1) }}\n\
                 fn call(f: || -> u32) -> u32 {{ f() }}\n\
                 fn on<t: ThreadId>(n: u32) -> u32 needs(&Current<t>) {{ n }}\n\
                 fn start<s: ThreadId>(n: u32) -> Thread<u32> needs(&Spawn, &Abort, &Current<s>) {{\n\
                 {body}\n}}\n\
                 fn main() -> u32 {{ 42 }}\n"
            ),
        );
        let out = w.run(&["check"]);
        assert!(!out.status.success(), "{body}");
        assert!(text(&out).contains(said), "{body}: {}", text(&out));
    }
}

/// The caller imports neither the trait nor the names in its signatures.
#[test]
fn a_closure_answers_a_trait_of_another_module() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"elsewhere\"\n");
    w.write(
        "src/main.prvb",
        "mod asks;\nuse asks::told;\n\
         fn small(n: u32) -> (r: u32) needs(@(n < 9)) gives(@(r === n)) { n }\n\
         fn main() -> u32 {\n\
         let (n, most) = (5u32, 7u32);\n\
         if told([most] |v| v < most && v < 9, &n) { small(n) + 37 } else { 0 }\n}\n",
    );
    w.write(
        "src/asks.prvb",
        "use std::logical::ModelOf;\n\
         pub trait Condition<T: ?Discard> {\n\
         open logic fn answer(c: ModelOf<Self>, v: ModelOf<T>) -> Prop;\n\
         fn holds(&self, v: &T) -> (r: bool)\n\
         gives(@(r === true <==> Self::answer(self, v)));\n}\n\
         pub fn told<T, C: Condition<T>>(c: C, v: &T) -> (r: bool)\n\
         gives(@(r === true <==> C::answer(c, v))) { c.holds(&v) }\n",
    );
    let out = w.run(&["run"]);
    assert_eq!(out.status.code(), Some(42), "{}", text(&out));
}

/// What the logic has no reading for is named at that part of the closure
/// (`fn.closure.function`), and the caller knows only what the closure says.
#[test]
fn what_a_closure_says_is_read_from_its_body() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"conditions\"\n");
    let unread = "proofs cannot follow this part of the closure's body";
    let silent = "the contract of `silent` does not say what it returns";
    for (body, said) in [
        ("told(|v| silent(&v), &n)", silent),
        ("told(|v| v > 3 && !silent(&v), &n)", silent),
        ("told(|v| v < count(), &n)", "the contract of `count`"),
        ("told(|v| (v as u8) > 3, &n)", unread),
        ("told(|v| v >> 1 > 3, &n)", unread),
        ("told(|v| (if v < 2 { 1 } else { v }) > 3, &n)", unread),
        ("told(|v| { let low = v < 9; low }, &n)", unread),
        (
            "told([n] |v| match Some(v) { Some(v) => v < n, None => false }, &n)",
            unread,
        ),
        (
            "if told(|v| v < 10, &n) { let _ = small(n); } true",
            "the facts in scope do not imply it",
        ),
    ] {
        w.write(
            "src/main.prvb",
            format!(
                "use std::logical::ModelOf;\n\
                 trait Condition<T: ?Discard> {{\n\
                 open logic fn answer(c: ModelOf<Self>, v: ModelOf<T>) -> Prop;\n\
                 fn holds(&self, v: &T) -> (r: bool)\n\
                 gives(@(r === true <==> Self::answer(self, v)));\n}}\n\
                 fn told<T, C: Condition<T>>(c: C, v: &T) -> (r: bool)\n\
                 gives(@(r === true <==> C::answer(c, v))) {{ c.holds(&v) }}\n\
                 fn silent(n: &u32) -> bool {{ n > 3 }}\n\
                 fn count() -> u32 {{ 3 }}\n\
                 fn small(n: u32) -> u32 needs(@(n < 9)) {{ n }}\n\
                 fn run(n: u32) -> bool {{ {body} }}\n\
                 fn main() -> u32 {{ 0 }}\n"
            ),
        );
        let out = w.run(&["check"]);
        assert!(!out.status.success(), "{body}");
        assert!(text(&out).contains(said), "{body}: {}", text(&out));
        assert_eq!(text(&out).matches("error[").count(), 1, "{body}");
    }
}

/// A proof by cases in a closure of a run-time function, of a goal that
/// holds a proof itself, as `s[j]` does.
#[test]
fn a_closure_proves_a_goal_about_an_element_by_cases() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"closure_cases\"\n");
    w.write(
        "src/main.prvb",
        include_str!("../../elab/tests/closure-cases.prvb"),
    );
    let out = w.run(&["run"]);
    assert_eq!(out.status.code(), Some(42), "{}", text(&out));
}

/// An entry of a closure's list may be a type: `[&Abort]` holds a value of
/// that type from around the closure (`fn.capture.by-type`).
#[test]
fn closures_list_values_by_type() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"entries\"\n");
    w.write(
        "src/main.prvb",
        include_str!("../../elab/tests/closure-entries-by-type.prvb"),
    );
    for backend in backends() {
        for profile in ["dev", "release"] {
            let out = w.run(&["run", "--backend", backend, "--profile", profile]);
            assert_eq!(
                out.status.code(),
                Some(42),
                "{backend} {profile}: {}",
                text(&out)
            );
        }
    }
}

/// A closure's `needs` in each mode, stored and lent (`fn.closure.needs`).
#[test]
fn closures_have_what_they_need_from_each_call() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        include_str!("../../elab/tests/closure-needs.prvb"),
    );
    for backend in backends() {
        for profile in ["dev", "release"] {
            let out = w.run(&[
                "run",
                "main.prvb",
                "--backend",
                backend,
                "--profile",
                profile,
            ]);
            assert_eq!(
                out.status.code(),
                Some(42),
                "{backend} {profile}: {}",
                text(&out)
            );
        }
    }
}

/// The key of a `using` block, a number and a logical parameter in the type
/// of what a closure takes or holds.
#[test]
fn closures_take_values_of_types_with_logical_arguments() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"indexed_input\"\n");
    w.write(
        "src/main.prvb",
        include_str!("../../elab/tests/closure-indexed-parameter.prvb"),
    );
    for backend in backends() {
        for profile in ["dev", "release"] {
            let out = w.run(&["run", "--backend", backend, "--profile", profile]);
            assert_eq!(
                out.status.code(),
                Some(42),
                "{backend} {profile}: {}",
                text(&out)
            );
        }
    }
}

#[test]
fn callback_loans_scoped_mapper_requires_its_own_live_scope() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"scoped_mapper\"\n");
    for (source, code) in [
        (
            r#"
use std::lifetime::{Alive, Lifetime, Ref};
fn missing<k: Lifetime>(r: Ref<k, u32>) -> u32 needs(Abort) {
    (1u32..4u32).filter([r] |x| needs(&Alive<k>) { x < r.get() }).rev().sum()
}
fn main() -> u32 { 0u32 }
"#,
            "P0224",
        ),
        (
            r#"
use std::lifetime::{Alive, Lifetime, Ref};
fn missing<k: Lifetime>(r: Ref<k, u32>) -> u32 needs(Abort) {
    std::iter::from_fn([r] || needs(&Alive<k>) { Some(r.get()) }).take(1).sum()
}
fn main() -> u32 { 0u32 }
"#,
            "P0224",
        ),
        (
            r#"
use std::lifetime::Alive;
fn main() -> u32 needs(Abort) {
    let n = 20u32;
    let mapped = using<k> n.lend() as r {
        (0u32..2u32).map([r] |x| needs(&Alive<k>) { x.wrapping_add(r.get()) })
    };
    mapped.sum()
}
"#,
            "P0234",
        ),
        (
            r#"
use std::lifetime::{Alive, Lifetime, Ref};
fn missing<k: Lifetime>(r: Ref<k, u32>) -> u32 needs(Abort) {
    let other = 1u32;
    using other.lend() as _ {
        (0u32..2u32).map([r] |x| needs(&Alive<k>) { x.wrapping_add(r.get()) }).sum()
    }
}
fn main() -> u32 { 0u32 }
"#,
            "P0224",
        ),
        (
            r#"
use std::lifetime::{Alive, Lifetime, Ref};
fn missing<k: Lifetime>(r: Ref<k, u32>) -> u32 needs(Abort) {
    let n = 1u32;
    using<j> n.lend() as s {
        (1u32..3u32).map([r,s] |x| needs(&Alive<k>, &Alive<j>) { x.wrapping_add(r.get()).wrapping_add(s.get()) })
            .map(|x| x).rev().sum()
    }
}
fn main() -> u32 { 0u32 }
"#,
            "P0224",
        ),
    ] {
        w.write("src/main.prvb", source);
        let check = w.run(&["check"]);
        assert!(
            !check.status.success() && text(&check).contains(code),
            "{source}: {}",
            text(&check)
        );
    }
}

#[test]
fn callback_loans_use_public_spec_and_check_implementation() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"callback_spec\"\n");
    let api = r#"
spec mod api { pub fn apply(x:u32,f:|u32|->u32)->u32; }
impl mod api {
    fn private(x:u32)->u32{x.wrapping_add(1u32)}
    fn apply(x:u32,f:|u32|->u32)->u32{f(private(x))}
}
fn main()->u32 {let mut k=1u32;api::apply(40u32,[&mut k] |x| {k=k.wrapping_add(x);k})}
"#;
    w.write("src/main.prvb", api);
    let run = w.run(&["run"]);
    assert_eq!(run.status.code(), Some(42), "{}", text(&run));
    w.write(
        "src/main.prvb",
        api.replace("|u32|->u32", "|&u32|->u32")
            .replace("f(private(x))", "let v=private(x);f(&v)"),
    );
    let run = w.run(&["run"]);
    assert_eq!(run.status.code(), Some(42), "{}", text(&run));
    w.write(
        "src/main.prvb",
        api.replace("|u32|->u32)->u32{", "|bool|->u32)->u32{"),
    );
    let check = w.run(&["check"]);
    assert!(
        !check.status.success() && text(&check).contains("P0251"),
        "{}",
        text(&check)
    );
    w.write("src/main.prvb", "struct Box<F>{f:F} fn bad(f:|u32|->u32)->u32 {let _b=Box{f:f};42u32} fn main()->u32 {42u32}");
    let check = w.run(&["check"]);
    assert!(
        !check.status.success() && text(&check).contains("P0211"),
        "{}",
        text(&check)
    );
}

/// RFC 0115 is built in steps. The examples that wait for a later step are
/// listed with what they need.
#[test]
fn foreign_boundary_packages_reach_their_verdicts() {
    // floats across the boundary, and literals of bytes
    let results = [
        "c-string-with-a-zero-inside.reject.json",
        "enum-with-tag.accept.json",
        "plain-values.accept.json",
    ];
    // an object whose type names its thread, as `window<t>` does
    let threads = [
        "callback-on-a-pool.reject.json",
        "callback-runs-its-loop.reject.json",
        "callback-with-a-permission.accept.json",
        "callbacks-in-a-struct.accept.json",
        "function-with-its-own-rules.accept.json",
        "kept-context.accept.json",
        "posted-to-its-thread.accept.json",
        "state-as-an-object.accept.json",
        "struct-that-names-a-tied-object.accept.json",
        "tied-object-without-its-thread.reject.json",
        "window-carried-by-workers.accept.json",
        "window-on-another-thread.reject.json",
        "window-on-its-thread.accept.json",
        "window-used-by-workers.reject.json",
        "window-without-its-thread.reject.json",
    ];
    // a lifetime in the address of a function, and `std::rc`
    let library = [
        "loan-used-by-workers.accept.json",
        "one-thread-object-anywhere.reject.json",
        "one-thread-object-on-its-thread.accept.json",
    ];
    // `headers` in `[native.<name>]`
    let declarations = ["native-library.accept.json"];
    let pending = [&results[..], &threads, &library, &declarations].concat();
    assert_eq!(
        packages_reach_their_verdicts("foreign-boundary", &pending),
        122
    );
}

/// `test` checks a library without its tests on its own only where the tests
/// do more than add to it. What is wrong only there is still reported.
#[test]
fn a_library_is_checked_once_where_its_tests_only_add_to_it() {
    let base = "pub struct Held { pub n: u32 }\n\
        pub trait Size { fn extent(&self) -> u32; }\n\
        pub fn next(x: u32) -> u32 { x.wrapping_add(1u32) }\n\
        pub fn apply(f: |u32| -> u32, x: u32) -> u32 { f(x) }\n\
        pub fn shifted(x: u32) -> u32 { apply(|n| n.wrapping_add(2u32), x) }\n";
    let test = "#[test] fn works() needs(Abort) { assert(next(1u32) == 2u32); }\n";
    // the rest of the file, whether one check does, and what the other says
    let cases: &[(&str, bool, Option<&str>)] = &[
        ("", true, None),
        (
            "#[cfg(test)] mod inner { use crate::next; #[test] fn a() { let _x = next(1u32); } }",
            true,
            None,
        ),
        (
            "#[test] fn c() { let _x = apply(|n| n, 1u32); }",
            true,
            None,
        ),
        (
            "#[cfg(test)] fn helper() -> u32 { 1u32 }\n#[test] fn a() { let _x = helper(); }",
            true,
            None,
        ),
        (
            "#[cfg(test)] struct Mock {}\n#[cfg(test)] impl Size for Mock { fn extent(&self) -> u32 { 1u32 } }",
            true,
            None,
        ),
        (
            "#[cfg(test)] trait Seen { fn seen(&self) -> u32; }\n#[cfg(test)] impl Seen for Held { fn seen(&self) -> u32 { 1u32 } }",
            true,
            None,
        ),
        // a name that only tests have
        (
            "#[cfg(test)] fn helper() -> u32 { 1u32 }\npub fn uses() -> u32 { helper() }",
            false,
            Some("helper"),
        ),
        (
            "#[cfg(test)] mod inner { pub fn f() -> u32 { 1u32 } }\npub fn uses() -> u32 { crate::inner::f() }",
            false,
            Some("inner"),
        ),
        (
            "#[cfg(test)] fn helper(n: u32) -> u32 { n }\npub fn uses() -> u32 { apply(|n| helper(n), 1u32) }",
            false,
            Some("helper"),
        ),
        // an implementation that ordinary code can select
        (
            "#[cfg(test)] impl Size for Held { fn extent(&self) -> u32 { 1u32 } }\npub fn uses(h: &Held) -> u32 { h.extent() }",
            false,
            Some("extent"),
        ),
        (
            "#[cfg(test)] type Alias = Held;\n#[cfg(test)] impl Size for Alias { fn extent(&self) -> u32 { 1u32 } }\npub fn uses(h: &Held) -> u32 { h.extent() }",
            false,
            Some("extent"),
        ),
        (
            "#[cfg(test)] impl Held { fn own(&self) -> u32 { 1u32 } }\npub fn uses(h: &Held) -> u32 { h.own() }",
            false,
            Some("own"),
        ),
        // a closure of a test is a type and an implementation too
        (
            "#[cfg(test)] fn helper(n: u32) -> u32 { n }\n#[test] fn a() { let _x = apply(|n| helper(n), 1u32); }",
            true,
            None,
        ),
        // what a configuration changes
        (
            "#[cfg(not(test))] pub fn broken() -> u32 { missing() }",
            false,
            Some("missing"),
        ),
        ("pub fn choice() -> bool { cfg!(test) }", false, None),
        (
            "#[cfg(test)] pub fn one() -> u32 { 1u32 }\n#[cfg(not(test))] pub fn one() -> u32 { true }",
            false,
            Some("one"),
        ),
        // an import that is unused without the tests
        (
            "mod part { pub fn f() -> u32 { 1u32 } }\nuse crate::part::f;\n#[test] fn a() { let _x = f(); }",
            true,
            Some("unused import"),
        ),
        (
            "mod part { pub trait Own { fn own(&self) -> u32; } impl Own for u32 { fn own(&self) -> u32 { 1u32 } } }\nuse crate::part::Own;\n#[test] fn a() { let _x = 1u32.own(); }",
            true,
            Some("unused import"),
        ),
        (
            "mod part { pub trait Own { fn own(&self) -> u32; } impl Own for u32 { fn own(&self) -> u32 { 1u32 } } }\nuse crate::part::Own;\n#[test] fn a() { let _x = 1u32.own(); }\npub fn b() -> u32 { 1u32.own() }",
            true,
            None,
        ),
        (
            "mod part { pub fn f(n: u32) -> u32 { n } }\nuse crate::part::f;\n#[test] fn a() { let _x = apply(|n| f(n), 1u32); }",
            true,
            Some("unused import"),
        ),
        (
            "mod part { pub fn f(n: u32) -> u32 { n } }\nuse crate::part::f;\npub fn b() -> u32 { apply(|n| f(n), 1u32) }",
            true,
            None,
        ),
    ];
    std::thread::scope(|scope| {
        for (i, (rest, once, says)) in cases.iter().enumerate() {
            scope.spawn(move || {
                let w = Workspace::new();
                fs::create_dir(w.0.join("src")).unwrap();
                w.write("Proverb.toml", "[package]\nname = \"counted\"\n");
                w.write("src/lib.prvb", format!("{base}{test}{rest}\n"));
                let out = w.run(&["test", "--timings"]);
                let shown = text(&out);
                assert!(
                    String::from_utf8_lossy(&out.stdout).contains("test works ... ok"),
                    "case {i}: {shown}"
                );
                let (known, checked) = reuse_counts(&out, "library-check");
                assert_eq!(
                    (known, checked),
                    (usize::from(*once), usize::from(!once)),
                    "case {i}: {shown}"
                );
                if let Some(says) = says {
                    assert!(shown.contains(says), "case {i}: {shown}");
                }
                // The check of the library alone agrees.
                let alone = w.run(&["check"]);
                let reports = |shown: &str| -> std::collections::BTreeSet<String> {
                    let heads = shown
                        .lines()
                        .filter(|l| l.starts_with("warning[") || l.starts_with("error["));
                    heads.map(str::to_owned).collect()
                };
                let (of_check, of_test) = (reports(&text(&alone)), reports(&shown));
                assert!(
                    of_check.is_subset(&of_test),
                    "case {i}: {shown}\n{}",
                    text(&alone)
                );
                if says.is_none() {
                    assert!(!shown.contains("unused import"), "case {i}: {shown}");
                }
                assert_eq!(
                    alone.status.success(),
                    out.status.success(),
                    "case {i}: {shown}\n{}",
                    text(&alone)
                );
            });
        }
    });
}

#[test]
fn changing_the_type_of_an_empty_cell_requires_the_whole_grant() {
    let w = Workspace::new();
    let source = r#"use std::heap::{Grant, Slot};
use foundation::mem::{Loc, Frac, FULL, layout_size, layout_align};

fn retype<T: ?Discard, U: ?Discard, a: Loc>(empty: Grant<T, a, FULL>)
    -> (out: Grant<U, a, FULL>)
    needs(@(snap!(empty).slot() === Slot::Uninit), @(layout_size<T>() === layout_size<U>()),
        @(layout_align<T>() === layout_align<U>()))
    gives(@(snap!(out).slot() === Slot::Uninit))
{
    empty.retype_empty<U>()
}

fn main() {}
"#;
    w.write("main.prvb", source);
    success(w.run(&["typecheck", "main.prvb"]));
    let fractional = source
        .replace("a: Loc>", "a: Loc, f: Frac>")
        .replace("empty: Grant<T, a, FULL>", "empty: Grant<T, a, f>");
    w.write("main.prvb", fractional);
    let bad = w.run(&["typecheck", "main.prvb"]);
    assert!(!bad.status.success());
    assert!(
        text(&bad).contains("expected `Grant<T, a, FULL>`, found `Grant<T, a, f>`"),
        "{}",
        text(&bad)
    );
}

#[test]
fn a_write_to_a_part_of_an_accessors_place_keeps_the_rest() {
    let w = Workspace::new();
    let source = r#"
struct Inner { a: [u32; 3], b: (u32, u8) }
struct Outer { inner: Inner }
impl Outer {
    fn get(&mut self) -> &mut Inner { self.inner }
    fn cells(&mut self) -> &mut [u32; 3] { self.inner.a }
}

fn main() -> u32 {
    let mut o = Outer { inner: Inner { a: [1, 2, 3], b: (4, 5) } };
    o.cells()[1] = 20;
    o.get().a[2] = 30;
    o.get().b.0 = 40;
    if o.inner.a[0] == 1 && o.inner.a[1] == 20 && o.inner.a[2] == 30
        && o.inner.b.0 == 40 && o.inner.b.1 == 5
    {
        42
    } else {
        1
    }
}
"#;
    w.write("main.prvb", source);
    let run = w.run(&["run", "main.prvb"]);
    assert_eq!(run.status.code(), Some(42), "{}", text(&run));
    // The element still needs its bounds proof.
    w.write("main.prvb", source.replace("o.cells()[1]", "o.cells()[3]"));
    let bad = w.run(&["check", "main.prvb"]);
    assert!(!bad.status.success());
    assert!(
        text(&bad).contains("error[P0312]: cannot prove that `o.cells()[3]` is in bounds"),
        "{}",
        text(&bad)
    );
}

#[test]
fn a_test_calls_the_c_functions_that_a_build_calls() {
    let w = Workspace::new();
    fs::create_dir_all(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"distance\"\n");
    let source = "import c \"stdlib.h\" { trusted \"C17 7.22.6.1\" fn abs(x: i32) -> i32; }\n\
                  pub fn distance(x: i32) -> i32 { abs(x) }\n\
                  #[test]\n\
                  fn is_not_negative() needs(Abort) { std::ops::assert(distance(-3) == 3); }\n\
                  #[test]\n\
                  fn is_wrong() needs(Abort) { std::ops::assert(distance(-3) == 4); }\n";
    w.write("src/lib.prvb", source);
    for profile in [&[][..], &["--release"]] {
        let args = |filter| [&["test", filter][..], profile].concat();
        // The second run takes the linked runner from the cache.
        for _ in 0..2 {
            success(w.run(&args("is_not_negative")));
        }
        let out = w.run(&args("is_wrong"));
        assert!(!out.status.success());
        assert!(!text(&out).contains("error["), "{}", text(&out));
    }
    // The declaration is checked against its header, as in a build.
    w.write("src/lib.prvb", source.replace("x: i32)", "x: i64)"));
    let out = w.run(&["test"]);
    assert!(!out.status.success());
    assert!(text(&out).contains("error[P0909]"), "{}", text(&out));
}

/// Build `lib<name>.a`, whose one function `host_level` returns `level`,
/// in `native/` below the workspace.
fn native_library(w: &Workspace, name: &str, level: u32) {
    fs::create_dir_all(w.0.join("native")).unwrap();
    w.write(
        "native/level.c",
        format!("#include <stdint.h>\nuint32_t host_level(void) {{ return {level}u; }}\n"),
    );
    let run = |program: &str, args: &[&str]| {
        let mut command = Command::new(program);
        success(
            command
                .current_dir(w.0.join("native"))
                .args(args)
                .output()
                .unwrap(),
        );
    };
    let archive = format!("lib{name}.a");
    let _ = fs::remove_file(w.0.join("native").join(&archive));
    run("cc", &["-c", "level.c", "-o", "level.o"]);
    run("ar", &["rcs", &archive, "level.o"]);
}

/// A program and the package `level` it depends on, which imports a
/// function of the C library that its manifest names.
fn native_workspace(app: &str, level: &str) -> Workspace {
    let w = Workspace::new();
    for package in ["app", "level"] {
        fs::create_dir_all(w.0.join(package).join("src")).unwrap();
    }
    w.write(
        "app/Proverb.toml",
        format!(
            "[package]\nname = \"app\"\n[dependencies]\n\
             level = {{ path = \"../level\", trusted = \"*\" }}\n{app}"
        ),
    );
    w.write(
        "level/Proverb.toml",
        format!("[package]\nname = \"level\"\nversion = \"1.0.0\"\n{level}"),
    );
    w.write("app/src/main.prvb", "fn main() -> u32 { level::get() }\n");
    w.write(
        "level/src/level.h",
        "#include <stdint.h>\nuint32_t host_level(void);\n",
    );
    w.write(
        "level/src/lib.prvb",
        "import c \"level.h\" { trusted \"returns a number\" fn host_level() -> u32; }\n\
         pub fn get() -> u32 { host_level() }\n\
         #[test]\nfn is_forty_two() needs(Abort) { std::ops::assert(get() == 42); }\n",
    );
    w
}

const NATIVE_LEVEL: &str = "[native.level]\nlink = \"level\"\n";

#[test]
fn a_native_library_is_linked_for_the_package_that_names_it_and_its_users() {
    let w = native_workspace("", NATIVE_LEVEL);
    native_library(&w, "level", 42);
    let run = |args: &[&str]| {
        let mut command = w.command(args);
        command.env("LIBRARY_PATH", w.0.join("native"));
        command.output().unwrap()
    };
    for backend in backends() {
        for profile in ["dev", "release"] {
            let args = ["run", "app", "--backend", backend, "--profile", profile];
            let out = run(&args);
            assert_eq!(out.status.code(), Some(42), "{args:?}\n{}", text(&out));
        }
    }
    let manifest = "level/Proverb.toml";
    for profile in [&[][..], &["--release"]] {
        success(run(
            &[&["test", "--manifest-path", manifest], profile].concat()
        ));
    }
    // Naming the same library again is fine.
    let user = fs::read_to_string(w.0.join("app/Proverb.toml")).unwrap();
    w.write("app/Proverb.toml", format!("{user}{NATIVE_LEVEL}"));
    assert_eq!(run(&["run", "app"]).status.code(), Some(42));
}

#[test]
fn a_static_library_is_found_in_the_directories_its_package_names() {
    let w = native_workspace(
        "",
        "[native.level]\nlink = \"level\"\nkind = \"static\"\nsearch = [\"vendor\"]\n",
    );
    native_library(&w, "level", 42);
    fs::create_dir_all(w.0.join("level/vendor")).unwrap();
    fs::rename(
        w.0.join("native/liblevel.a"),
        w.0.join("level/vendor/liblevel.a"),
    )
    .unwrap();
    // No `LIBRARY_PATH`: the manifest says where the archive is.
    for backend in backends() {
        let out = w.run(&["run", "app", "--backend", backend]);
        assert_eq!(out.status.code(), Some(42), "{backend}\n{}", text(&out));
    }
    success(w.run(&["test", "--manifest-path", "level/Proverb.toml"]));
    // Another archive at the same path is linked in the next build.
    native_library(&w, "level", 43);
    fs::rename(
        w.0.join("native/liblevel.a"),
        w.0.join("level/vendor/liblevel.a"),
    )
    .unwrap();
    for backend in backends() {
        let out = w.run(&["run", "app", "--backend", backend]);
        assert_eq!(out.status.code(), Some(43), "{backend}\n{}", text(&out));
    }
}

#[test]
#[cfg(not(target_os = "macos"))]
fn a_static_library_without_search_is_taken_from_the_linkers_directories() {
    let w = native_workspace("", "[native.level]\nlink = \"level\"\nkind = \"static\"\n");
    native_library(&w, "level", 42);
    for backend in backends() {
        let out = w
            .command(&["run", "app", "--backend", backend])
            .env("LIBRARY_PATH", w.0.join("native"))
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(42), "{backend}\n{}", text(&out));
    }
}

#[test]
fn a_test_runner_is_linked_again_when_its_native_library_changes() {
    let w = native_workspace("", NATIVE_LEVEL);
    native_library(&w, "level", 42);
    native_library(&w, "loud", 90);
    let test = || {
        let mut command = w.command(&["test", "--manifest-path", "level/Proverb.toml"]);
        command.env("LIBRARY_PATH", w.0.join("native"));
        command.output().unwrap()
    };
    success(test());
    success(test());
    let manifest = fs::read_to_string(w.0.join("level/Proverb.toml")).unwrap();
    // Another library behind the same sources.
    w.write(
        "level/Proverb.toml",
        manifest.replace("link = \"level\"", "link = \"loud\""),
    );
    assert!(!test().status.success());
    // The same name, with other contents.
    w.write("level/Proverb.toml", manifest);
    success(test());
    native_library(&w, "level", 7);
    assert!(!test().status.success());
}

#[test]
fn native_library_tables_are_checked_before_anything_is_linked() {
    let reject = |app: &str, level: &str, expected: &str| {
        let w = native_workspace(app, level);
        let out = w.run(&["build", "app"]);
        assert!(!out.status.success(), "{level}");
        assert!(text(&out).contains(expected), "{level}\n{}", text(&out));
        assert!(!text(&out).contains("linking"), "{}", text(&out));
    };
    let table = |fields: &str| format!("[native.level]\n{fields}\n");
    for (fields, expected) in [
        ("", "`native.level` has no `link`"),
        ("link = 3", "`link` must be a string"),
        (
            "link = \"\"",
            "`native.level.link` must be a library's name",
        ),
        ("link = \"../liblevel.a\"", "must be a library's name"),
        ("link = \":liblevel.a\"", "must be a library's name"),
        (
            "link = \"level\"\nkind = \"shared\"",
            "`native.level.kind` must be \"dynamic\" or \"static\"",
        ),
        (
            "link = \"level\"\nsearch = \"native\"",
            "`native.level.search` must be a list of directories",
        ),
        (
            "link = \"level\"\nsearch = [\"/usr/lib\"]",
            "`/usr/lib` is outside the package",
        ),
        (
            "link = \"level\"\nsearch = [\"native/../..\"]",
            "`native/../..` is outside the package",
        ),
        (
            "link = \"level\"\nheaders = [\"include\"]",
            "does not support `headers` in `native.level` yet",
        ),
        (
            "link = \"level\"\nversion = \"1\"",
            "unknown key `native.level.version`",
        ),
    ] {
        reject("", &table(fields), expected);
    }
    reject(
        "",
        "[native]\nlevel = \"level\"\n",
        "`native.level` must be a table",
    );
    // One artifact has one provider of `level`.
    let w = native_workspace("[native.level]\nlink = \"loud\"\n", NATIVE_LEVEL);
    let out = w.run(&["build", "app"]);
    assert!(!out.status.success());
    for expected in [
        "two providers of the native library `level`",
        "level/Proverb.toml",
    ] {
        assert!(text(&out).contains(expected), "{}", text(&out));
    }
    // The packages are fine apart from each other.
    success(w.run(&["check", "level"]));
}

/// A trait and its subtrait whose contracts call the first one's logic fn.
const LEAD: &str = r#"
use foundation::perm::Fungible;
trait Lead {
    type Target: ?Discard;
    type Needs: ?Discard + Fungible;
    logic fn shows(p: Snap<Self>, v: Snap<Self::Target>) -> Prop;
    fn lead(&self) -> (r: &Self::Target)
        needs(&Self::Needs)
        gives(@(Self::shows(snap!(self), snap!(r))));
}
trait LeadMut: Lead {
    fn lead_mut(&mut self) -> (r: &mut <Self as Lead>::Target)
        needs(&<Self as Lead>::Needs)
        gives(@(<Self as Lead>::shows(snap!(self), snap!(r))),
              @(<Self as Lead>::shows(snap!(final!(self)), snap!(final!(r)))));
}
struct Hold<T> { id: u32, value: T }
impl<T> Lead for Hold<T> {
    type Target = T;
    type Needs = ();
    logic fn shows(p: Snap<Self>, v: Snap<T>) -> Prop { v === p.value }
    fn lead(&self) -> (r: &T)
        needs(&Self::Needs)
        gives(@(OWN)) { self.value }
}
impl<U> LeadMut for Hold<U> {
    fn lead_mut(&mut self) -> (r: &mut U)
        needs(&<Self as Lead>::Needs)
        gives(@(LENT), @(BACK)) { self.value }
}
"#;

/// The contract of an implementation may write out the logic fns of the
/// implementation that meets a supertrait, over snapshots and final values
/// (`gen.trait.contract.restate`).
#[test]
fn a_contract_writes_out_a_supertraits_logic_fn() {
    let w = Workspace::new();
    let main = r#"
fn bump<D: LeadMut + Lead<Target = u32>>(d: &mut D) needs(&<D as Lead>::Needs) { d.lead_mut() = 5; }
fn main() -> u32 {
    let mut h = Hold { id: 3, value: 1u32 };
    let first = h.lead();
    prove!(first === 1);
    h.lead_mut() = 9;
    prove!(h.value === 9);
    let kept = h.value;
    bump(&mut h);
    if first == 1 && kept == 9 && h.value == 5 && h.id == 3 { 0 } else { 1 }
}
"#;
    let unfolded = [
        "unfold!(Self::shows(snap!(self), snap!(r)))",
        "unfold!(<Self as Lead>::shows(snap!(self), snap!(r)))",
        "unfold!(<Self as Lead>::shows(snap!(final!(self)), snap!(final!(r))))",
    ];
    let written = [
        "snap!(r) === snap!(self).value",
        "snap!(r) === snap!(self).value",
        "snap!(final!(r)) === snap!(final!(self)).value",
    ];
    let trait_own = [
        "Self::shows(snap!(self), snap!(r))",
        "<Self as Lead>::shows(snap!(self), snap!(r))",
        "<Self as Lead>::shows(snap!(final!(self)), snap!(final!(r)))",
    ];
    let with = |[own, lent, back]: [&str; 3], main: &str| {
        LEAD.replace("OWN", own)
            .replace("LENT", lent)
            .replace("BACK", back)
            + main
    };
    for (name, forms) in [("unfolded", unfolded), ("written", written)] {
        w.write("main.prvb", with(forms, main));
        let out = w.run(&["run", "main.prvb"]);
        assert!(out.status.success(), "{name}: {}", text(&out));
    }

    // The trait's own form says nothing about `h.value` to a caller.
    w.write("main.prvb", with(trait_own, main));
    let hidden = w.run(&["check", "main.prvb"]);
    assert!(!hidden.status.success());
    assert!(text(&hidden).contains("cannot prove"), "{}", text(&hidden));

    // Another contract is refused, at the entry that differs.
    let stale = "snap!(final!(r)) === snap!(self).value";
    let stale_call = "unfold!(<Self as Lead>::shows(snap!(self), snap!(final!(r))))";
    for (name, forms, at) in [
        (
            "other-own",
            ["snap!(r) === snap!(r)", unfolded[1], unfolded[2]],
            "@(snap!(r) === snap!(r))",
        ),
        (
            "other-lent",
            [unfolded[0], "snap!(r) === snap!(r)", written[2]],
            "@(snap!(r) === snap!(r))",
        ),
        ("stale", [unfolded[0], unfolded[1], stale], stale),
        (
            "stale-call",
            [unfolded[0], unfolded[1], stale_call],
            stale_call,
        ),
    ] {
        w.write("main.prvb", with(forms, "fn main() -> u32 { 0 }"));
        let out = w.run(&["check", "main.prvb"]);
        assert!(!out.status.success(), "{name}");
        let out = text(&out);
        assert!(
            out.contains("the guarantee does not match the trait declaration"),
            "{name}: {out}"
        );
        assert!(out.contains(at), "{name}: {out}");
    }
}

/// `Box`, `Ref` and `RefMut` implement `Deref`, and `DerefMut` where their
/// value may be written (`ops.deref.std`).
#[test]
fn std_types_lead_to_their_values() {
    let w = Workspace::new();
    let source = r#"
use std::boxed::Box;
use std::lifetime::{Alive, Lifetime, Ref, RefMut};
use std::ops::{Deref, DerefMut};
use std::perm::{Abort, Heap};

struct Point { x: u32, y: u32 }
fn read<k: Lifetime>(r: Ref<k, Point>) -> u32 needs(&Alive<k>) {
    <Ref<k, Point> as Deref>::deref(&r).x
}
fn write<k: Lifetime>(m: RefMut<k, Point>) -> u32 needs(&Alive<k>) {
    let mut m = m;
    <RefMut<k, Point> as DerefMut>::deref_mut(&mut m) = Point { x: 8, y: 9 };
    <RefMut<k, Point> as DerefMut>::deref_mut(&mut m).x = 6;
    <RefMut<k, Point> as Deref>::deref(&m).x
}
fn first<D: ?Discard + Deref<Target = Point>>(d: &D) -> u32 needs(&D::Needs) { d.deref().x }
fn main() -> u32 needs(Heap, Abort) {
    let mut b: Box<u32, Malloc> = Box::new(3u32).or_abort();
    b.deref_mut() = 5;
    let held: @(Box::value(snap!(b)) === snap!(5u32)) = _;
    let n = b.deref();
    prove!(n === 5);
    let mut p = Point { x: 1, y: 2 };
    let a = using p.lend() as r { read(r) };
    let c = using p.lend_mut() as r { write(r) };
    let d: Box<Point, Malloc> = Box::new(Point { x: 7, y: 2 }).or_abort();
    let e = first(&d);
    let p2 = d.into_inner();
    if b.into_inner() == n && a == 1 && c == 6 && p.y == 9 && e == 7 && p2.y == 2 { 42 } else { 1 }
}
"#;
    w.write("main.prvb", source);
    let run = w.run(&["run", "main.prvb"]);
    assert_eq!(run.status.code(), Some(42), "{}", text(&run));

    // A shared reference is read only, and a dead one is not read at all.
    for (from, to, message) in [
        (
            "<RefMut<k, Point> as Deref>::deref(&m).x",
            "{ let mut r = m.freeze(); r.deref_mut().x = 1; 0 }",
            "has no method `deref_mut`",
        ),
        (
            "fn read<k: Lifetime>(r: Ref<k, Point>) -> u32 needs(&Alive<k>)",
            "fn read<k: Lifetime>(r: Ref<k, Point>) -> u32",
            "no local of type `Alive",
        ),
    ] {
        w.write("main.prvb", source.replace(from, to));
        let bad = w.run(&["check", "main.prvb"]);
        assert!(!bad.status.success());
        assert!(text(&bad).contains(message), "{}", text(&bad));
    }
}

/// Writes an `asm-code` package as `packages_reach_their_verdicts` does and
/// checks that it stops at its `asm` block, which the compiler cannot build yet.
fn stops_at_asm_block(name: &str) {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../litmus-packages/asm-code")
        .join(name);
    let fixture: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    let w = Workspace::new();
    let entry = proverb_testkit::package_fixture::materialize(
        &w.0.join("case"),
        fixture["entry"].as_str().unwrap(),
        &serde_json::from_value(fixture["files"].clone()).unwrap(),
    )
    .unwrap();
    let mut command = w.command(&["check", "--threads", "1", "--json"]);
    command.current_dir(entry);
    let out = command.output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(!out.status.success(), "{name}: {}", text(&out));
    assert!(
        stdout.contains("`asm` blocks are not supported yet"),
        "{name}: {stdout}{}",
        text(&out)
    );
}

/// `if cfg!(..)` leaves out the branch that is not selected, and `cfg!` is
/// refused in a signature (RFC 0121 `cfg.helpers`, `cfg.placement`).
#[test]
fn cfg_packages_reach_their_decided_verdicts() {
    // RFC 0138 allows the `if` that this example has refused
    let reversed = ["cfg-if-in-a-constant.reject.json"];
    // These parse but cannot be built yet: the compiler stops at their `asm` block.
    let not_built = [
        "cfg-if-in-asm-code.accept.json",
        "cfg-selected-write.accept.json",
    ];
    let pending: Vec<&str> = reversed.iter().chain(not_built.iter()).copied().collect();
    let checked = packages_reach_their_verdicts("asm-code/cfg-", &pending);
    for name in not_built {
        stops_at_asm_block(name);
    }
    assert_eq!(checked, 14);
    let helpers = packages_reach_their_verdicts("code-organization/cfg-helpers", &[]);
    assert_eq!(helpers, 1);
}

/// A name that stands only in a branch that configuration leaves out may be
/// used in another build, so there is no warning that it is unused.
#[test]
fn a_name_in_a_branch_that_is_left_out_is_not_unused() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        r#"use std::option::Option;
use std::result::Result;

fn early(on: bool, other: u32, never: u32) -> u32 {
    let size: u32 = 4;
    let spare: u32 = 5;
    if cfg!(false) && on { missing(size, other) } else { 0 }
}

fn in_a_block(x: u32) -> u32 {
    use std::cmp::Ordering;
    use std::mem::size_of;
    if cfg!(true) { x } else { Ordering::missing(x) }
}

fn imported(x: u32) -> u32 {
    if cfg!(true) { x } else { let y: Option<u32> = 4; x }
}

fn main() {}
"#,
    );
    let out = w.run(&["check", "--json", "main.prvb"]);
    assert!(out.status.success(), "{}", text(&out));
    let shown = String::from_utf8_lossy(&out.stdout);
    for unused in ["`Result`", "`never`", "`spare`", "`size_of`"] {
        assert!(shown.contains(unused), "{unused}: {shown}");
    }
    assert_eq!(shown.matches("\"warning\"").count(), 4, "{shown}");
}

#[test]
fn a_wrong_proof_argument_is_not_blamed_on_a_later_hole() {
    let w = Workspace::new();
    let source = r#"use std::logical::trans;
logic fn client(x: Nat, y: Nat, z: Nat, first: @(x === y), second: @(y === z)) -> @(x === z) {
    let both: @(x === z) = trans<Nat, x, y, z>(first, first);
    let _inside: @(0 < 1) = _;
    both
}"#;
    let call = "trans<Nat, x, y, z>(first, first)";
    // With a hole we fail while filling it. Without one we fail when
    // admitting the definition. Both errors belong to the same call.
    for (edited, line) in [
        (source.to_owned(), 3),
        (format!("// moved\n{source}"), 4),
        (source.replace("    let _inside: @(0 < 1) = _;\n", ""), 3),
    ] {
        w.write("main.prvb", &edited);
        let out = w.run(&["check", "main.prvb"]);
        let errors = text(&out);
        assert_eq!(out.status.code(), Some(1), "{errors}");
        assert!(errors.contains(&format!("main.prvb:{line}:28")), "{errors}");
        assert!(errors.contains("proof passed to a call"), "{errors}");
        let out = w.run(&["check", "main.prvb", "--json", "--verify-incremental"]);
        assert_eq!(out.status.code(), Some(1), "{}", text(&out));
        let d: Value = serde_json::from_slice(&out.stdout).unwrap();
        let start = edited.find(call).unwrap();
        assert_eq!(d["code"], "P0312", "{d}");
        assert_eq!(d["primary"]["start"], start, "{d}");
        assert_eq!(d["primary"]["end"], start + call.len(), "{d}");
        assert_eq!(d["primary"]["line"], line, "{d}");
    }

    let valid = source.replace("first, first", "first, second");
    w.write("main.prvb", valid.replace("0 < 1", "1 < 0"));
    let out = w.run(&["check", "main.prvb", "--verify-incremental"]);
    let errors = text(&out);
    assert_eq!(out.status.code(), Some(1), "{errors}");
    assert!(errors.contains("main.prvb:4:29"), "{errors}");
    w.write("main.prvb", valid);
    success(w.run(&["check", "main.prvb", "--verify-incremental"]));
}

#[test]
fn proof_inputs_keep_their_site_and_annotation_after_an_edit() {
    let w = Workspace::new();
    for (source, code, input, line, column, claims, repaired) in [
        (
            r#"fn demo(n: usize) {
    let prior: @(forall |j: Nat| j < n ==> j < n) = |_j, p| p;
    let _prev: @(forall |j: Nat| j < n ==> j + 1 < n) =
        |j, p| {
            prior(j, p)
        };
}"#,
            "P0200",
            "prior(j, p)",
            5,
            13,
            &["j + 1 < n", "j < n ==> j < n"][..],
            ("j + 1 < n", "j < n"),
        ),
        (
            r#"fn decode(token: u8) {
    let low = token & 7;
    let _lo: @(low === (token & 15)) = _;
}"#,
            "P0312",
            "_",
            3,
            40,
            &["low === (token & 15)", "low"][..],
            ("token & 7", "token & 15"),
        ),
    ] {
        for shift in [0, 1] {
            let edited = format!("{}{}", "// moved\n".repeat(shift), source);
            w.write("main.prvb", &edited);
            let out = w.run(&["check", "main.prvb"]);
            let errors = text(&out);
            assert_eq!(out.status.code(), Some(1), "{errors}");
            assert!(
                errors.contains(&format!("main.prvb:{}:{column}", line + shift)),
                "{errors}"
            );
            let out = w.run(&["check", "main.prvb", "--json"]);
            assert_eq!(out.status.code(), Some(1), "{}", text(&out));
            let d: Value = serde_json::from_slice(&out.stdout).unwrap();
            assert_eq!(d["code"], code, "{d}");
            let start = edited.rfind(input).unwrap();
            assert_eq!(d["primary"]["start"], start, "{d}");
            assert_eq!(d["primary"]["end"], start + input.len(), "{d}");
            assert_eq!(d["primary"]["line"], line + shift, "{d}");
            assert_eq!(d["primary"]["column"], column, "{d}");
            if code == "P0312" {
                assert!(errors.contains("let low = token & 7;"), "{errors}");
                assert_eq!(d["message"], "cannot prove `low === (token & 15)`");
                let why = "no fact in scope proves what this needs";
                assert_eq!(d["primary"]["label"], why, "{d}");
                assert!(errors.contains(why), "{errors}");
            }
            for (site, claim) in claims.iter().enumerate() {
                let span = &d["secondary"][site];
                let index = |key: &str| span[key].as_u64().unwrap() as usize;
                let shown = &edited[index("start")..index("end")];
                assert!(
                    shown.contains(claim) && errors.contains(claim),
                    "{d}\n{errors}"
                );
            }
        }
        w.write("main.prvb", source.replace(repaired.0, repaired.1));
        success(w.run(&["check", "main.prvb", "--verify-incremental"]));
    }

    // A binding before a write is not the value the failed claim read.
    w.write(
        "main.prvb",
        r#"fn changed(x: u8) {
    let mut low = 0u8;
    low = x;
    let _lo: @(low === 0) = _;
}"#,
    );
    let out = w.run(&["check", "main.prvb"]);
    let errors = text(&out);
    assert!(
        errors.contains("P0312") && !errors.contains("bound here"),
        "{errors}"
    );
}

/// The interface of a generic proposition's bound is a parameter of
/// the inductive family, including in a downstream package.
#[test]
fn proposition_interfaces_cross_packages_and_follow_changed_evidence() {
    let w = Workspace::new();
    for name in ["lib", "app"] {
        fs::create_dir_all(w.0.join(name).join("src")).unwrap();
    }
    w.write("lib/Proverb.toml", "[package]\nname = \"keys\"\n");
    w.write(
        "app/Proverb.toml",
        r#"[package]
name = "consumer"
[dependencies]
keys = { path = "../lib", public = true }
"#,
    );
    let keys = r#"use std::logical::ModelOf;
pub trait Key: Eq {
    logic fn hash_code(key: ModelOf<Self>) -> Nat;
}

impl Key for u32 {
    logic fn hash_code(key: Nat) -> Nat { key }
}

pub prop Seen<K: Copy + Key>(key: ModelOf<K>, hash: Nat) {
    Here => { K::hash_code(key) === hash }
}
"#;
    let app = r#"use keys::{Key, Seen};
use std::logical::ModelOf;

pub logic fn pack<K: Copy + Key>(key: ModelOf<K>, hash: Nat, h: @(K::hash_code(key) === hash))
    -> @Seen<K>(key, hash) {
    Seen::Here @ h
}

pub logic fn read<K: Copy + Key>(key: ModelOf<K>, hash: Nat, h: @Seen<K>(key, hash))
    -> @(K::hash_code(key) === hash) {
    let Seen::Here @ eq = h;
    eq
}

pub logic fn round_trip(key: Nat, hash: Nat, h: @(u32::hash_code(key) === hash))
    -> @(u32::hash_code(key) === hash) {
    let seen: @Seen<u32>(key, hash) = pack<u32>(key, hash, h);
    read<u32>(key, hash, seen)
}
"#;
    let check = || w.run(&["check", "app", "--verify-incremental", "--timings"]);
    w.write("lib/src/lib.prvb", keys);
    w.write("app/src/lib.prvb", app);
    assert_reuse(&success(check()), "typed-body", 0, 4);
    assert_reuse(&success(check()), "typed-body", 4, 0);
    // The application, the trait and the selected impl move independently.
    w.write(
        "lib/src/lib.prvb",
        format!("pub fn unrelated() {{}}\n{keys}"),
    );
    w.write("app/src/lib.prvb", format!("// shifted\n{app}"));
    success(check());
    for (wrong, expect) in [
        (
            app.replace("-> @Seen<K>(key, hash)", "-> @Seen<K>(key, hash + 1)"),
            "P0312",
        ),
        (
            format!(
                "{app}\npub logic fn missing(key: Nat, hash: Nat, _h: @Seen<u16>(key, hash)) -> @(key === key) {{ _ }}"
            ),
            "P0225",
        ),
    ] {
        assert_ne!(wrong, app);
        w.write("app/src/lib.prvb", wrong);
        let out = check();
        let err = text(&out);
        assert_eq!(out.status.code(), Some(1), "{err}");
        assert!(err.contains(expect) && !err.contains("P0900"), "{err}");
    }
    w.write("app/src/lib.prvb", app);
    success(check());
    w.write("lib/src/lib.prvb", keys);
    success(check());
    // The public condition changed despite all the API names remaining the same.
    w.write(
        "lib/src/lib.prvb",
        keys.replace("=== hash }", "=== hash + 1 }"),
    );
    let out = check();
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(text(&out).contains("P0312"), "{}", text(&out));
    assert_reuse(&out, "typed-body", 1, 3);
    w.write("lib/src/lib.prvb", keys);
    success(check());
}

#[test]
fn proposition_interfaces_require_the_declared_associated_type() {
    let w = Workspace::new();
    let source = r#"trait Kind {
    type Tag;
    logic fn is_valid() -> Prop;
}
impl Kind for u32 {
    type Tag = u8;
    logic fn is_valid() -> Prop { true }
}
prop Chosen<K: Copy + Kind<Tag = u16>>(n: Nat) {
    Ready => { K::is_valid() && n === 42 }
}
logic fn example(n: Nat, _h: @Chosen<u32>(n)) -> @(n === n) { _ }
"#;
    w.write("main.prvb", source);
    let check = || w.run(&["check", "main.prvb", "--verify-incremental"]);
    let out = check();
    let errors = text(&out);
    assert_eq!(out.status.code(), Some(1), "{errors}");
    assert!(
        errors.contains("P0225") && errors.contains("u8") && errors.contains("u16"),
        "{errors}"
    );
    w.write(
        "main.prvb",
        source.replace("Kind<Tag = u16>", "Kind<Tag = u8>"),
    );
    success(check());
}

#[test]
fn proposition_interfaces_keep_snapshots_distinct_from_models() {
    let w = Workspace::new();
    let source = r#"use std::logical::{List, length, read_at, ModelOf, Model};

trait Key: Eq {
    logic fn hash_code(key: ModelOf<Self>) -> Nat;
}

logic fn hash_of<K: Copy + Key>(key: ModelOf<K>) -> Nat {
    K::hash_code(key)
}

#[derive(Copy, Model)]
enum Slot<K: Copy, V: Copy> {
    Empty,
    Live(K, V),
}

prop Seen<K: Copy + Key, V: Copy>(
    xs: List<Snap<Slot<K, V>>>, key: ModelOf<K>, v: ModelOf<V>, hash: Nat,
) {
    At(i: Nat) => {
        (b: i < length(xs))
            && hash_of<K>(key) === hash
            && Slot<K, V>::model(read_at(xs, i, b)) === Slot::Live(key, v)
    }
}

logic fn pack<K: Copy + Key, V: Copy>(
    xs: List<Snap<Slot<K, V>>>, key: ModelOf<K>, v: ModelOf<V>, i: Nat,
    b: @(i < length(xs)),
    h: @(Slot<K, V>::model(read_at(xs, i, b)) === Slot::Live(key, v)),
) -> @Seen<K, V>(xs, key, v, hash_of<K>(key)) {
    Seen::At(i) @ (b, _, h)
}

logic fn read<K: Copy + Key, V: Copy>(
    xs: List<Snap<Slot<K, V>>>, key: ModelOf<K>, v: ModelOf<V>, hash: Nat,
    h: @Seen<K, V>(xs, key, v, hash),
) -> @(hash_of<K>(key) === hash) {
    let Seen::At(_i) @ (_b, code, _cell) = h;
    code
}
"#;
    w.write("main.prvb", source);
    let check = || w.run(&["check", "main.prvb", "--verify-incremental"]);
    success(check());
    w.write(
        "main.prvb",
        source.replace("=== Slot::Live(key, v)),", "=== Slot::Empty),"),
    );
    let out = check();
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(text(&out).contains("P0312"), "{}", text(&out));
    w.write("main.prvb", source);
    success(check());
}

#[test]
fn proposition_interfaces_stop_growing_supertrait_cycles() {
    let w = Workspace::new();
    let source = r#"trait Loop<T>: Loop<(T, u32)> {}
prop Bad<K: Copy + Loop<u32>>(n: Nat) {
    Here => { n === n }
}
"#;
    w.write("main.prvb", source);
    let out = w.run(&["check", "main.prvb", "--verify-incremental"]);
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    assert!(text(&out).contains("P0247"), "{}", text(&out));
}

#[test]
fn logical_impl_evidence_keeps_constants_in_the_receiver_and_trait_arguments() {
    let w = Workspace::new();
    let source = r#"trait Marker { logic fn always() -> Prop; }
impl<const N: usize> Marker for [u32; N] { logic fn always() -> Prop { true === true } }
fn require_marker<T: Marker>(_a: &T) {}

trait Family<A> { logic fn valid() -> Prop; }
struct Token {}
impl<const N: usize> Family<[u32; N]> for Token { logic fn valid() -> Prop { true === true } }
fn require_family<A, T: Family<A>>(_x: &T, _a: &A) {}

fn call(x: &Token, a: &[u32; 2]) {
    require_marker(&a);
    require_family(&x, &a);
}
"#;
    let check = |input: &str| {
        w.write("main.prvb", input);
        w.run(&["check", "main.prvb", "--verify-incremental"])
    };
    success(check(source));
    let missing = check(&source.replace("[u32; 2]", "[u8; 2]"));
    assert!(
        !missing.status.success() && text(&missing).contains("P0225"),
        "{}",
        text(&missing)
    );
    success(check(source));
}

#[test]
fn binary_congruence_transports_values_and_predicates() {
    let w = Workspace::new();
    let source = r#"use std::logical::{congr2, subst};

logic fn home(a: Nat, b: Nat, x: Nat, y: Nat, l: @(a === b), r: @(x === y)) -> @(a % x === b % y) {
    congr2(l, r, |n: Nat, d: Nat| n % d)
}

logic fn span(a: Nat, b: Nat, x: Nat, y: Nat, l: @(a === b), r: @(x === y), h: @(a < x)) -> @(b < y) {
    let same = congr2(l, r, |i: Nat, j: Nat| i < j);
    subst(same, |p: Prop| p, h)
}

logic fn mixed(a: Nat, b: Nat, x: bool, y: bool, l: @(a === b), r: @(x === y)) -> @(
    (a === 0 && x) === (b === 0 && y)
) {
    congr2(l, r, |i: Nat, c: bool| i === 0 && c)
}
"#;
    let check = |src: &str| {
        w.write("main.prvb", src);
        w.run(&[
            "check",
            "main.prvb",
            "--verify-incremental",
            "--deny-warnings",
        ])
    };
    success(check(source));
    for bad in [
        source.replace("n % d", "d % n"),
        source.replace("i < j", "j < i"),
        source.replace("b < y", "b + 1 < y"),
    ] {
        let out = check(&bad);
        assert!(
            !out.status.success() && text(&out).contains("P0312"),
            "{}",
            text(&out)
        );
    }
    success(check(source));
}

#[test]
fn fixed_array_comparisons_borrow_and_follow_the_element_relation() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"arraycmp\"\n");
    // The serial is deliberately absent from the model. Equal arrays can
    // have different bytes. Both non-Copy inputs must still be usable.
    w.write(
        "src/lib.prvb",
        r#"use std::logical::Model;

struct Item {
    value: u32,
    serial: u32,
}

impl Model for Item {
    type M = Nat;
    logic fn model(s: Snap<Self>) -> Nat { u32::model(s.value) }
}

impl PartialEq for Item {
    fn eq(&self, other: &Self) -> (r: bool) gives(@(r <==> self == other)) {
        self.value == other.value
    }
}

fn same(a: [u32; 2]) -> bool { a == [1u32, 2] }

fn generic<T: ?Discard + PartialEq, const N: usize>(a: &[T; N], b: &[T; N]) -> (r: bool)
    gives(@(r <==> a == b))
{
    a == b
}

fn require_eq<T: Eq>(_x: &T) {}

#[test]
fn compare() needs(Abort) {
    let a = [1u32, 2];
    let b = [1u32, 3];
    assert(same(a));
    assert(!same(b));
    assert(a != b);
    assert(a[1] == 2);
    assert(b[0] == 1);
    let x = [0u8; 0];
    let y = [1u8; 0];
    assert(x == y);
    assert(!(x != y));
    assert(generic(&a, &a));
    require_eq(&a);
    assert([a, b] != [b, a]);
    let first = [Item { value: 1, serial: 2 }];
    let second = [Item { value: 1, serial: 3 }];
    assert(first == second);
    assert(!(first != second));
    assert(first[0].serial == 2);
    assert(second[0].serial == 3);
}
"#,
    );
    let result = success(w.run(&["test", "--verify-incremental"]));
    assert_eq!(result.stdout, b"test compare ... ok\n");
}

#[test]
fn fixed_array_comparisons_check_element_bounds_types_lengths_and_laws() {
    let w = Workspace::new();
    for (source, code) in [
        (
            "fn bad(a: &[u32; 2], b: &[u32; 3]) -> bool { a == b }",
            "P0200",
        ),
        (
            "fn bad(a: &[u32; 2], b: &[u8; 2]) -> bool { a != b }",
            "P0200",
        ),
        (
            "struct Item { x: u32 } fn bad(a: &[Item; 0], b: &[Item; 0]) -> bool { a == b }",
            "P0206",
        ),
        (
            "fn bad(a: &[u32; 2], b: &[u32; 2]) -> (r: bool) gives(@(r <==> a == b)) { a != b }",
            "P0312",
        ),
    ] {
        w.write("main.prvb", source);
        let failed = w.run(&["check", "main.prvb", "--verify-incremental"]);
        assert!(
            !failed.status.success() && text(&failed).contains(code),
            "{source}: {}",
            text(&failed)
        );
    }
}

#[test]
fn repeated_elements_are_available_through_full_and_interior_slice_loans() {
    let w = Workspace::new();
    let source = r#"use std::logical::{Model, length, read_at, repeated_at, snapshots, take_index, drop_index, take_list, take_length, congr, trans};

fn first(v: u8) {
    let a = [v; 8];
    let s = &a[..];
    let xs = snapshots(snap!(s));
    let x = snap!(v);
    let _len: @(length(xs) === 8) = _;
    let _all: @(forall |j: Nat| j < 8 ==> s[j] === v) = |j, b| {
        let same: @(read_at(xs, j, _) === x) = repeated_at(8, x, j)(b);
        congr(same, |byte: Snap<u8>| u8::model(byte))
    };
}

fn empty(v: u8) {
    let a = [v; 0];
    let s = &a[..];
    let _len: @(length(snapshots(snap!(s))) === 0) = _;
}

fn inside(v: u8) {
    let a = [v; 8];
    let s = &a[..];
    let xs = snapshots(snap!(s));
    let mid = &s[2..6];
    let ys = snapshots(snap!(mid));
    let x = snap!(v);
    let _len: @(length(xs) === 8) = _;
    let _middle: @(length(ys) === 4) = _;
    let _first: @(length(take_list(6, xs)) === 6) = take_length(xs, 6)(_);
    let _all: @(forall |j: Nat| j < 4 ==> mid[j] === v) = |j: Nat, _b| {
        let t: @(j + 2 < length(take_list(6, xs))) = _;
        let b: @(j + 2 < length(xs)) = _;
        let start: @(read_at(ys, j, _) === read_at(take_list(6, xs), j + 2, _)) =
            drop_index(take_list(6, xs), 2)(j, _b, t);
        let old = take_index(xs, 6)(j + 2, t, b);
        let same: @(read_at(xs, j + 2, _) === x) = repeated_at(8, x, j + 2)(b);
        congr(trans(start, trans(old, same)), |byte: Snap<u8>| u8::model(byte))
    };
}

fn changed(v: u8) {
    let mut a = [v; 8];
    let s = &mut a[..];
    let before = snapshots(snap!(s));
    let _len: @(length(before) === 8) = _;
    let b: @(3 < length(before)) = _;
    let x = snap!(v);
    let was: @(read_at(before, 3, b) === x) = repeated_at(8, x, 3)(b);
    let current = snapshots(snap!(s));
    let _len_after: @(length(current) === 8) = _;
    let _now: @(read_at(current, 3, _) === x) = was;
}
"#;
    let check = |program: &str| {
        w.write("main.prvb", program);
        w.run(&["check", "main.prvb", "--verify-incremental"])
    };
    success(check(source));
    for (wrong, code) in [
        (source.replace("j < 8", "j < 9"), "P0312"),
        (source.replace("mid[j] === v", "mid[j] === 0"), "P0200"),
        (
            source.replace("let current =", "s[3] = 1; let current ="),
            "P0200",
        ),
        (
            r#"use std::logical::{read_at, repeated_at, snapshots};
fn empty(v: u8) {
    let a = [v; 0];
    let s = &a[..];
    let xs = snapshots(snap!(s));
    let _bad: @(read_at(xs, 0, _) === snap!(v)) = repeated_at(0, snap!(v), 0)(_);
}
"#
            .to_owned(),
            "P0312",
        ),
    ] {
        let out = check(&wrong);
        let errors = text(&out);
        assert_eq!(out.status.code(), Some(1), "{errors}");
        assert!(errors.contains(code), "{errors}");
    }
    success(check(source));
}

#[test]
fn proposition_qualifiers_use_the_import_in_builds_and_patterns() {
    let w = Workspace::new();
    let header = r#"mod evidence {
    pub prop Known(n: Nat) {
        Same => { n === n }
    }
}
use crate::evidence::Known as Witness;
"#;
    let check = |body: &str| {
        w.write("main.prvb", format!("{header}\n{body}\n"));
        w.run(&[
            "check",
            "main.prvb",
            "--deny-warnings",
            "--verify-incremental",
        ])
    };
    let build = "logic fn pack(n: Nat) -> @evidence::Known(n) { Witness::Same @ _ }";
    let pattern = "logic fn read(n: Nat, h: @evidence::Known(n)) -> @(n === n) { let Witness::Same @ eq = h; eq }";
    success(check(build));
    success(check(pattern));
    let out = check("logic fn read(n: Nat, _h: @evidence::Known(n)) -> @(n === n) { _ }");
    assert_eq!(out.status.code(), Some(1), "{}", text(&out));
    let warning = text(&out);
    assert!(
        warning.contains("W0001") && warning.contains("Witness"),
        "{warning}"
    );
    success(check(pattern));
}

#[test]
fn a_proof_match_uses_the_equation_of_the_current_read() {
    let w = Workspace::new();
    let source = r#"fn result(r: Option<usize>) needs(@(r === Some(0))) {
    prove!(r === Some(0)) by {
        match r {
            Some(_) => _,
            None => std::ops::unreachable(_),
        }
    };
}
"#;
    let check = |program: &str| {
        w.write("main.prvb", program);
        w.run(&["check", "main.prvb", "--verify-incremental"])
    };
    success(check(source));
    // The named arm exposes the same equation. Its payload is determined
    // by that equation and the premise together.
    success(check(&source.replace(
        "Some(_) => _,",
        "here: Some(i) => { let _case: @(r === Some(i)) = here; let _zero: @(i === 0) = _; _ },",
    )));
    for wrong in [
        source.replace(" needs(@(r === Some(0)))", ""),
        source.replace("needs(@(r === Some(0)))", "needs(@(r === Some(1)))"),
        source.replace("needs(@(r === Some(0)))", "needs(@(r === None))"),
        source
            .replace("result(r:", "result(mut r:")
            .replace("prove!", "r = None; prove!"),
        source
            .replace("result(r:", "result(s: Option<usize>, r:")
            .replace("match r", "match s"),
    ] {
        let out = check(&wrong);
        let errors = text(&out);
        assert_eq!(out.status.code(), Some(1), "{errors}");
        assert!(
            errors.contains("P0312") && !errors.contains("P0300"),
            "{errors}"
        );
    }
    success(check(source));
}

#[test]
fn a_failed_goal_can_point_to_a_quantified_fact_at_a_known_argument() {
    let w = Workspace::new();
    let source = r#"logic fn client(v: Nat, r: Option<Nat>, reads: @(forall |x: Nat| x < 5 ==> r === Some(x)), hit: @(v < 5)) -> @(r === Some(v)) {
    prove!(r === Some(v))
}
"#;
    let check = |src: &str| {
        w.write("main.prvb", src);
        w.run(&["check", "main.prvb", "--json"])
    };
    for suffix in ["", " by |g: std::proof::Goal| g.check()"] {
        let text = source.replace(
            "prove!(r === Some(v))",
            &format!("prove!(r === Some(v)){suffix}"),
        );
        for shift in [0, 1] {
            let out = check(&format!("{}{text}", "// moved\n".repeat(shift)));
            assert_eq!(out.status.code(), Some(1));
            let d: Value = serde_json::from_slice(&out.stdout).unwrap();
            assert_eq!(d["code"], "P0312", "{d}");
            assert_eq!(d["primary"]["line"], 2 + shift, "{d}");
            let log = d.to_string();
            assert!(
                log.contains("quantified fact `reads`")
                    && log.contains("Apply")
                    && log.contains("`v`")
                    && log.contains("one more argument")
                    && !log.contains("argument.."),
                "{log}"
            );
        }
    }
    // A similar conclusion about another result cannot prove this one.
    let wrong = source
        .replace("v: Nat,", "v: Nat, other: Option<Nat>,")
        .replace("==> r === Some(x)", "==> other === Some(x)");
    let out = check(&wrong);
    let log = String::from_utf8_lossy(&out.stdout);
    assert!(
        !out.status.success() && log.contains("P0312") && !log.contains("quantified fact"),
        "{log}"
    );
    // The same quantified variable cannot stand for two different arguments.
    let repeated = source
        .replace("r: Option<Nat>", "other: Nat")
        .replace("r === Some(x)", "x === x")
        .replace("r === Some(v)", "v === other");
    let out = check(&repeated);
    let log = String::from_utf8_lossy(&out.stdout);
    assert!(
        !out.status.success() && log.contains("P0312") && !log.contains("quantified fact"),
        "{log}"
    );
    success(check(
        &source.replace("prove!(r === Some(v))", "reads(v, hit)"),
    ));
}

#[test]
fn cursor_bounds_follow_current_values_on_short_circuit_paths() {
    let w = Workspace::new();
    let source = r#"
fn eat(input: &[u8], pos: &mut usize, c: u8) -> (matched: bool)
    needs(@(pos <= input.len()))
    gives(
        @(pos <= final!(pos)),
        @(final!(pos) <= input.len()),
        @(matched ==> final!(pos) === pos + 1),
        @(!matched ==> final!(pos) === pos),
    )
{
    if pos < input.len() && input[pos] == c {
        pos += 1;
        true
    } else {
        false
    }
}
fn pair(input: &[u8], pos: &mut usize) -> bool
    needs(@(pos <= input.len()))
    gives(@(final!(pos) <= input.len()))
{
    let _both = eat(&input, &mut pos, 97) && eat(&input, &mut pos, 98);
    eat(&input, &mut pos, 99)
}
"#;
    let check = |s: &str| {
        w.write("main.prvb", s);
        w.run(&["check", "main.prvb", "--verify-incremental"])
    };
    for op in ["&&", "||"] {
        let good = source.replace("&& eat", &format!("{op} eat"));
        success(check(&good));
        let moved = good
            .replace(
                "    let _both",
                "    let before = model!(pos);\n    let _both",
            )
            .replace(
                "    eat(&input, &mut pos, 99)",
                "    prove!(before === pos);\n    eat(&input, &mut pos, 99)",
            );
        let strict = good.replace(
            "    eat(&input, &mut pos, 99)",
            "    prove!(pos < input.len());\n    eat(&input, &mut pos, 99)",
        );
        let broken = good
            .replace(
                "fn pair(",
                "fn damage(p: &mut usize) -> bool { p = 100; true }\nfn pair(",
            )
            .replace("eat(&input, &mut pos, 98)", "damage(&mut pos)");
        for (bad, at) in [
            (moved, "before === pos"),
            (strict, "pos < input.len()"),
            (broken, "eat(&input, &mut pos, 99)"),
        ] {
            let out = check(&bad);
            let log = text(&out);
            assert!(
                !out.status.success() && log.contains("P0312") && log.contains(at),
                "{log}"
            );
        }
        success(check(&good));
    }
    let ordinary = source.replace(
        "let _both = eat(&input, &mut pos, 97) && eat(&input, &mut pos, 98);",
        "if eat(&input, &mut pos, 97) { let _b = eat(&input, &mut pos, 98); }",
    );
    // A statement's guarantee ends with its explicit block
    // (logic.facts.exits). It can be carried by a kept binding.
    let out = check(&ordinary);
    let log = text(&out);
    assert!(
        !out.status.success() && log.contains("P0312") && log.contains("eat(&input, &mut pos, 99)"),
        "{log}"
    );
    let kept = ordinary.replace(
        "if eat(&input, &mut pos, 97) { let _b = eat(&input, &mut pos, 98); }",
        "let mut valid: @(pos <= input.len()) = _;
    if eat(&input, &mut pos, 97) {
        let _b = eat(&input, &mut pos, 98);
        valid = _;
    } else {
        valid = _;
    }",
    );
    success(check(&kept));
}

#[test]
fn explain_a_kept_proof_immediately_after_a_branch() {
    let w = Workspace::new();
    let source = r#"fn descend(p: bool, n: usize) -> (i: usize)
    needs(@(0 < n), @(n <= 16))
    gives(@(i < n))
{
    let mut lo = 0usize;
    let mut hi = n;
    let mut bounds: @(lo < hi && hi <= n) = _;
    while lo + 1 < hi {
        let mid = (lo + hi) / 2;
        let _inside: @(lo < mid && mid < hi) = _;
        if p {
            lo = mid;
        } else {
            hi = mid;
        }
        bounds = _;
    }
    lo
}
"#;
    let check = |program: &str| {
        w.write("main.prvb", program);
        w.run(&["check", "main.prvb", "--verify-incremental", "--json"])
    };
    let diagnostic = |program: &str| {
        let out = check(program);
        let errors = String::from_utf8(out.stdout).unwrap();
        assert_eq!(out.status.code(), Some(1), "{errors}");
        let error: Value = serde_json::from_str(&errors).unwrap();
        assert_eq!(error["code"], "P0312", "{errors}");
        error
    };
    for (prefix, offset) in [("", 0), ("\n\n", 2)] {
        let d = diagnostic(&format!("{prefix}{source}"));
        assert_eq!(d["primary"]["line"], 16 + offset, "{d}");
        assert_eq!(d["secondary"][0]["line"], 11 + offset, "{d}");
        assert!(d.to_string().contains("same form on every path"), "{d}");
        assert!(d.to_string().contains("moving `bounds = _`"), "{d}");
    }
    let carried = source
        .replace("        bounds = _;\n", "")
        .replace(" = mid;", " = mid;\n            bounds = _;");
    success(check(&carried));
    let bad_arm = diagnostic(&carried.replace("lo = mid;", "lo = hi;"));
    assert_eq!(bad_arm["primary"]["line"], 13, "{bad_arm}");
    assert!(!bad_arm.to_string().contains("each arm"), "{bad_arm}");
    success(check(&carried));
}

#[test]
fn indexing_captured_arrays_uses_the_snapshot_and_checks_the_bound() {
    let w = Workspace::new();
    let source = "logic fn first(x: Snap<[u8; 2]>) -> Snap<u8> { x[0] }
        logic fn second<T>(x: Snap<[T; 2]>) -> Snap<T> { x[1] }
        fn main() {}";
    w.write("main.prvb", source);
    success(w.run(&["check", "main.prvb"]));
    w.write("main.prvb", source.replace("x[1]", "x[2]"));
    let output = w.run(&["check", "main.prvb"]);
    assert!(!output.status.success());
    assert!(text(&output).contains("P0312"), "{}", text(&output));
}

#[test]
fn representation_changes_require_the_selected_visible_image() {
    for name in [
        "agreement",
        "alignment",
        "headers",
        "history",
        "mutable",
        "padded",
        "percent",
        "regroup",
        "seal",
        "spare",
        "ticket",
    ] {
        let topic = format!("representation-change/{name}.");
        assert_eq!(packages_reach_their_verdicts(&topic, &[]), 2, "{name}");
    }
}

/// The body of a function that takes a closure is followed as well where
/// a trait or a specification states its signature again, and what is
/// wrong with the closure there is reported as in a fresh build.
#[test]
fn chapter13_live_callbacks_follow_the_bodies_of_stated_signatures() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"stated\"\n");
    let file = |method: &str, function: &str, inner: &str| {
        format!(
            "mod inner;
             spec mod api {{ pub fn given(x: u32, f: |u32| -> u32) -> u32; }}
             impl mod api {{ fn given(x: u32, f: |u32| -> u32) -> u32 {{ {inner} }} }}
             trait Fed {{ fn fed(&self, f: |u32| -> u32) -> u32; }}
             struct Held {{ n: u32 }}
             impl Fed for Held {{ fn fed(&self, f: |u32| -> u32) -> u32 {{ {method} }} }}
             fn apply(f: |u32| -> u32) -> u32 {{ {function} }}
             #[test] fn total() -> Result<(), u32> {{
                 let held = Held {{ n: 3u32 }};
                 let k = 1u32;
                 let a = held.fed([k] |x| x.wrapping_add(k));
                 let b = apply([k] |x| x.wrapping_mul(k)).wrapping_add(inner::twice(5u32));
                 Err(a.wrapping_add(b).wrapping_add(api::given(7u32, [k] |x| x.wrapping_add(k))))
             }}"
        )
    };
    let twice = |by: u32| {
        format!("pub fn twice(n: u32) -> u32 {{ crate::apply([n] |x| x.wrapping_add({by}u32)) }}")
    };
    let args = ["test", "--session", "--timings"];
    let (mut child, mut request) = live_session(w.command(&args), w.0.join("stderr"));
    let base = ["f(self.n)", "f(2u32)", "f(x)"];
    let stored = "let kept = (f, 1u32); 1u32";
    for (i, ([method, function, inner], by)) in [
        (base, 0),
        ([base[0], "f(3u32)", base[2]], 0),
        ([base[0], "f(3u32)", base[2]], 7),
        (["f(4u32)", base[1], base[2]], 0),
        ([base[0], "f(5u32)", base[2]], 0),
        ([base[0], base[1], "f(x).wrapping_add(1u32)"], 0),
        (base, 9),
        ([stored, base[1], base[2]], 9),
        (base, 9),
        ([base[0], stored, base[2]], 9),
        (base, 9),
        ([base[0], base[1], stored], 9),
        ([base[0], base[1], "f(x, x)"], 9),
        (base, 9),
    ]
    .into_iter()
    .enumerate()
    {
        w.write("src/lib.prvb", file(method, function, inner));
        w.write("src/inner.prvb", twice(by));
        let (events, done) = request();
        let alone = Workspace::new();
        fs::create_dir(alone.0.join("src")).unwrap();
        for name in ["Proverb.toml", "src/lib.prvb", "src/inner.prvb"] {
            fs::copy(w.0.join(name), alone.0.join(name)).unwrap();
        }
        let command = alone.command(&args);
        let (mut other, mut fresh) = live_session(command, alone.0.join("stderr"));
        let (expected, _) = fresh();
        drop(fresh);
        other.wait().unwrap();
        let said = |events: &[Value]| {
            let told = events
                .iter()
                .filter(|e| e["event"] == "finished" || e["code"].is_string());
            let told = told.map(|e| {
                let at = &e["primary"];
                (
                    e["code"].clone(),
                    e["message"].clone(),
                    at["start"].clone(),
                    at["end"].clone(),
                )
            });
            told.collect::<Vec<_>>()
        };
        let counts = revision_counts(done["stages"].as_array().unwrap(), "callback-expansion");
        // No other function is expanded again. The one that a trait or a
        // specification states still takes the whole package.
        if matches!(i, 1 | 2) {
            assert_eq!(counts, [(1, 1)], "{i}");
        }
        assert_eq!(
            said(&events),
            said(&expected),
            "{i}: {method}; {function}; {inner}; {by}"
        );
        assert!(!said(&events).is_empty(), "{events:?}");
    }
    drop(request);
    child.wait().unwrap();
}

#[test]
fn readable_c_modules_keep_exports_in_their_source_module() {
    let w = Workspace::new();
    w.write("Proverb.toml", "[package]\nname = \"readable\"\n");
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("src/lib.prvb", "pub mod helpers;\npub extern fn readable_root(value: u32) -> u32 { helpers::readable_value(value) }\n");
    w.write(
        "src/helpers.prvb",
        "/// The input survives this call.\n\
         pub fn identity(value: u32) -> (answer: u32) gives(@(answer === value)) { value }\n\
         pub extern fn readable_value(value: u32) -> u32 { identity(value) }\n",
    );
    let emit = [
        "build",
        ".",
        "--backend",
        "c",
        "--emit",
        "c",
        "-o",
        "bundle",
    ];
    success(w.run(&emit));
    let path = w.0.join("bundle");
    let module = path.join("module_readable_helpers.c");
    let source = fs::read_to_string(&module).unwrap();
    assert!(source.contains("The input survives this call."), "{source}");
    assert!(source.contains("Gives: answer === value"), "{source}");
    assert!(source.contains("readable_value("), "{source}");
    assert!(!path.join("exports.c").exists());
    success(w.run(&emit));
    assert_eq!(fs::read_to_string(&module).unwrap(), source);
    let other = Workspace::new();
    fs::create_dir(other.0.join("src")).unwrap();
    other.write("Proverb.toml", "[package]\nname = \"readable\"\n");
    other.write("src/lib.prvb", "pub mod helpers;\npub extern fn other_root(value: u32) -> u32 { helpers::readable_value(value) }\n");
    other.write(
        "src/helpers.prvb",
        "pub fn readable_value(value: u32) -> u32 { value.wrapping_add(1) }\n",
    );
    success(other.run(&emit));
    w.write("caller.c", "#include <stdint.h>\nuint32_t readable_root(uint32_t);\nuint32_t other_root(uint32_t);\nint main(void) { return readable_root(41) != 41 || other_root(41) != 42; }\n");
    let mut cc = Command::new(std::env::var_os("CC").unwrap_or_else(|| "cc".into()));
    cc.current_dir(&w.0).args(proverb_backend_c::COMPILER_FLAGS);
    for bundle in [path, other.0.join("bundle")] {
        for entry in fs::read_dir(bundle).unwrap() {
            let entry = entry.unwrap().path();
            if entry.extension().is_some_and(|ext| ext == "c") {
                cc.arg(entry);
            }
        }
    }
    success(cc.args(["caller.c", "-o", "caller"]).output().unwrap());
    success(Command::new(w.0.join("caller")).output().unwrap());
    w.write("bundle/notes.txt", "keep these notes");
    let refused = w.run(&emit);
    assert!(
        !refused.status.success() && text(&refused).contains("contains other files"),
        "{refused:?}"
    );
    assert_eq!(fs::read_to_string(&module).unwrap(), source);
}

/// `fn.closure.move.trait`: associated types are taken from the body, each of
/// those in the result.
#[test]
fn a_closure_gives_each_associated_type_of_its_result() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        "trait Step { type Out; type Bad; fn run(&self, x: u32) -> Result<Out, Bad>; }
trait Same { type Out; fn run(&self, x: u32) -> Result<Out, Out>; }
fn step<F: Step>(f: F, x: u32) -> Result<F::Out, F::Bad> { f.run(x) }
fn same<F: Same>(f: F, x: u32) -> Result<F::Out, F::Out> { f.run(x) }
fn main() -> u32 {
    let a = match step([] |x| -> Result<u64, bool> { if x == 1 { Ok(4) } else { Err(true) } }, 2) { Ok(_) => false, Err(e) => e };
    let b = match same([] |x| -> Result<u64, u64> { if x == 1 { Ok(4) } else { Err(5) } }, 1) { Ok(n) => n == 4, Err(_) => false };
    if a && b { 7u32 } else { 8u32 }
}
",
    );
    let run = w.run(&["run", "main.prvb"]);
    assert_eq!(run.status.code(), Some(7), "{run:?}");
}

/// `fn.closure.move.class`: a closure is dropped field by field, also where
/// the `drop` of a field asks for a permission.
#[test]
fn a_closure_drops_a_value_that_needs_a_permission() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        "use std::perm::Heap;
struct Loud { n: u32 }
impl Drop for Loud {
    type Needs = Heap; type NeedsMut = (); type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
trait Once { fn run(self) -> u32 needs(&Heap); }
fn once<F: Once + ?Discard>(f: F) -> u32 needs(&Heap) { f.run() }
fn main() -> u32 needs(Heap) {
    let a = Loud { n: 7 };
    once([a] || -> u32 needs(&Heap) { a.n })
}
",
    );
    let run = w.run(&["run", "main.prvb"]);
    assert_eq!(run.status.code(), Some(7), "{run:?}");
}

#[test]
fn c_release_preserves_a_side_effect_free_loop_that_never_ends() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        "fn b(n: u32) -> bool {
    let mut i = n;
    let mut go = true;
    while go { i = i.wrapping_mul(3u32); go = i != 0u32; }
    true
}

fn main() -> u32 { if b(1u32) { 7 } else { 8 } }
",
    );
    let mut build = w.command(&[
        "build",
        "main.prvb",
        "--backend",
        "c",
        "--profile",
        "release",
        "-o",
        "app",
    ]);
    if Command::new("clang")
        .arg("--version")
        .output()
        .is_ok_and(|v| v.status.success())
    {
        build.env("CC", "clang");
    }
    success(build.output().unwrap());

    let mut child = Command::new(w.0.join("app")).spawn().unwrap();
    let start = std::time::Instant::now();
    while start.elapsed() < std::time::Duration::from_millis(500) {
        assert_eq!(child.try_wait().unwrap(), None, "the loop returned");
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
    child.kill().unwrap();
    child.wait().unwrap();

    // Check the portable C contract even on a compiler that happens to
    // leave the loop alone when its condition is not constant.
    success(w.run(&[
        "build",
        "main.prvb",
        "--backend",
        "c",
        "--profile",
        "release",
        "--emit",
        "c",
        "-o",
        "app.c",
    ]));
    let source = fs::read_to_string(w.0.join("app.c")).unwrap();
    assert!(
        source.contains("while (true) {"),
        "missing constant loop condition"
    );
    assert!(!source.contains("while (go) {"), "variable loop condition");
}

#[test]
fn c_uses_the_receiver_name_for_primitive_impl_methods() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        "fn main() -> u32 { 7u32.wrapping_mul(3u32) }\n",
    );
    success(w.run(&[
        "build",
        "main.prvb",
        "--backend",
        "c",
        "--emit",
        "c",
        "-o",
        "app.c",
    ]));
    let c = fs::read_to_string(w.0.join("app.c")).unwrap();
    assert!(c.contains("_u32_wrapping_mul("), "{c}");
    assert!(!c.contains("_impl_"), "{c}");
}

/// `type Part: Source<Item = Self::Item>` holds of every implementation, so a
/// bound by the trait brings it (`gen.assoc`): also at a trait's required
/// member, as in `Serialize::serialize<S: Serializer>`.
#[test]
fn what_an_associated_types_bound_fixes_holds_in_generic_code() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"bindings\"\n");
    let serializer = r#"
trait SStruct: ?Send { type Ok: ?Discard + ?Send; type Error: ?Discard + ?Send; fn field(&mut self, n: u32) -> Result<(), Self::Error>; fn end(self) -> Result<Self::Ok, Self::Error>; }
trait Serializer: ?Send { type Ok: ?Discard + ?Send; type Error: ?Discard + ?Send; type Struct: SStruct<Ok = Self::Ok, Error = Self::Error> + ?Send;
  fn strukt(self, len: usize) -> Result<Self::Struct, Self::Error>; }
trait Serialize { fn serialize<S: Serializer + ?Send>(&self, s: S) -> Result<S::Ok, S::Error>; }
struct P { x: u32, y: u32 }
impl Serialize for P {
  fn serialize<S: Serializer + ?Send>(&self, s: S) -> Result<S::Ok, S::Error> {
    match s.strukt(2) {
      Ok(t) => { let mut t = t;
        match t.field(self.x) { Ok(_) => {} Err(e) => { return Err(e); } }
        match t.field(self.y) { Ok(_) => {} Err(e) => { return Err(e); } }
        t.end() }
      Err(e) => Err(e),
    }
  }
}
fn twice<S: Serializer + ?Send>(p: &P, s: S) -> Result<S::Ok, S::Error> { p.serialize(s) }
struct Sum { n: u32 }
struct Part { n: u32 }
impl SStruct for Part { type Ok = u32; type Error = u8; fn field(&mut self, n: u32) -> Result<(), u8> { self.n = self.n.wrapping_add(n); Ok(()) } fn end(self) -> Result<u32, u8> { Ok(self.n) } }
impl Serializer for Sum { type Ok = u32; type Error = u8; type Struct = Part;
  fn strukt(self, len: usize) -> Result<Part, u8> { Ok(Part { n: self.n }) } }
fn main() -> u32 { let p = P { x: 4, y: 5 }; match twice(&p, Sum { n: 1 }) { Ok(10) => 0, Ok(n) => n, Err(_) => 99 } }
"#;
    let others = r#"
trait Source { type Item; fn next(&mut self) -> Self::Item; }
trait Whole { type Item; type Part: Source<Item = Self::Item>; fn start(&self) -> Self::Part; }
trait Node { type Item; type Child: Node<Item = Self::Item>; fn item(&self) -> Self::Item; fn child(&self) -> Self::Child; }
struct Count { n: u32 }
struct From { n: u32 }
impl Source for Count { type Item = u32; fn next(&mut self) -> u32 { self.n = self.n.wrapping_add(1); self.n } }
impl Whole for From { type Item = u32; type Part = Count; fn start(&self) -> Count { Count { n: self.n } } }
impl Node for From { type Item = u32; type Child = From; fn item(&self) -> u32 { self.n } fn child(&self) -> From { From { n: self.n.wrapping_add(1) } } }
fn second<W: Whole>(w: &W) -> W::Item { let mut p = w.start(); let _ = p.next(); p.next() }
struct Both<W: Whole> { w: W }
impl<W: Whole> Both<W> { fn first(&self) -> W::Item { let mut p = self.w.start(); p.next() } }
fn below<N: Node>(n: &N) -> N::Item { n.child().item() }
fn main() -> u32 {
    let f = From { n: 3 };
    if second(&f) != 5 { return 1; }
    let b = Both { w: From { n: 7 } };
    if b.first() != 8 { return 2; }
    if below(&f) != 4 { return 5; }
    0
}
"#;
    // `Ok` has a bound that fixes something in both traits, and is one type
    let drops = r#"
pub type Rust = std::perm::Abort;
trait SStruct: ?Send {
    type Ok: ?Discard + ?Send + Lose;
    type Error: ?Discard + ?Send + Lose;
    fn field<T: Ser>(&mut self, name: Static<str>, t: &T) -> Result<(), Self::Error> needs(&Rust);
    fn end(self) -> Result<Self::Ok, Self::Error> needs(&Rust);
}
trait Serializer: ?Send {
    type Ok: ?Discard + ?Send + Lose;
    type Error: ?Discard + ?Send + Lose;
    type Struct: ?Discard + ?Send + Lose + SStruct<Ok = Self::Ok, Error = Self::Error>;
    fn int(self, x: u32) -> Result<Self::Ok, Self::Error> needs(&Rust);
    fn structure(self, name: Static<str>, n: usize) -> Result<Self::Struct, Self::Error> needs(&Rust);
}
trait Ser: ?Send {
    fn ser<S: ?Discard + ?Send + Lose + Serializer>(&self, s: S) -> Result<S::Ok, S::Error> needs(&Rust);
}
impl Ser for u32 { fn ser<S: ?Discard + ?Send + Lose + Serializer>(&self, s: S) -> Result<S::Ok, S::Error> needs(&Rust) { s.int(self) } }
struct Point { x: u32, y: u32 }
impl Ser for Point {
    fn ser<S: ?Discard + ?Send + Lose + Serializer>(&self, s: S) -> Result<S::Ok, S::Error> needs(&Rust) {
        let mut st = s.structure("Point", 2)?;
        st.field("x", &self.x)?;
        st.field("y", &self.y)?;
        st.end()
    }
}
pub struct POk { at: u32 } pub struct PErr { at: u32 } pub struct PSt { at: u32 } pub struct PS { at: u32 }
impl Drop for POk { type Needs = Rust; DROP }
impl Drop for PErr { type Needs = Rust; DROP }
impl Drop for PSt { type Needs = Rust; DROP }
impl Drop for PS { type Needs = Rust; DROP }
impl SStruct for PSt { type Ok = POk; type Error = PErr;
    fn field<T: Ser>(&mut self, name: Static<str>, t: &T) -> Result<(), PErr> needs(&Rust) { self.at = self.at.wrapping_add(1); Ok(()) }
    fn end(self) -> Result<POk, PErr> needs(&Rust) { let n = self.at; Ok(POk { at: n }) } }
impl Serializer for PS { type Ok = POk; type Error = PErr; type Struct = PSt;
    fn int(self, x: u32) -> Result<POk, PErr> needs(&Rust) { Ok(POk { at: x }) }
    fn structure(self, name: Static<str>, n: usize) -> Result<PSt, PErr> needs(&Rust) { Ok(PSt { at: 40 }) } }
fn go() -> u32 needs(&Rust) {
    match (Point { x: 1, y: 2 }).ser(PS { at: 0 }) { Ok(a) => a.at, Err(_) => 1 }
}
fn main() -> u32 needs(std::perm::Abort) { if go() != 42 { return 1; } 0 }
"#;
    let drops = drops
        .replace("Lose", "Drop<Needs = Rust, NeedsMut = (), Gives = ()>")
        .replace("DROP", "type NeedsMut = (); type Gives = (); fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}");
    for source in [serializer, others, &drops] {
        w.write("src/main.prvb", source);
        for backend in backends() {
            let output = w.run(&["run", "--backend", backend]);
            assert_eq!(output.status.code(), Some(0), "{}", text(&output));
        }
    }
    w.write(
        "src/main.prvb",
        serializer.replace(
            "type Error = u8; type Struct = Part;",
            "type Error = u16; type Struct = Part;",
        ),
    );
    let log = text(&w.run(&["check"]));
    assert!(
        log.contains("needs `<<Sum as Serializer>::Struct as SStruct>::Error` to be `u16`"),
        "{log}"
    );
}

#[test]
fn chapter13_live_const_fn_mark_invalidates_the_caller() {
    let w = Workspace::new();
    fs::create_dir(w.0.join("src")).unwrap();
    w.write("Proverb.toml", "[package]\nname = \"marks\"\n");
    let (mut child, mut request) = live_session(
        w.command(&[
            "test",
            "--session",
            "--timings",
            "--verify-incremental",
            "report",
        ]),
        w.0.join("stderr"),
    );
    for mark in ["const ", "", "const "] {
        w.write(
            "src/lib.prvb",
            format!(
                "{mark}fn value() -> u32 {{ 42 }}
             const fn caller() -> u32 {{ value() }}
             #[test] fn report() -> Result<(),u32> {{ Err(caller()) }}"
            ),
        );
        let (events, _) = request();
        if mark.is_empty() {
            assert!(events.iter().any(|e| e["code"] == "P0299"), "{events:?}");
            assert!(!events.iter().any(|e| e["event"] == "finished"));
        } else {
            assert!(
                events
                    .iter()
                    .any(|e| e["event"] == "finished" && e["code"] == 42),
                "{events:?}"
            );
        }
    }
    drop(request);
    assert_eq!(child.wait().unwrap().code(), Some(1));
}

//! End-to-end backend timings, including the external C compiler and linker.
use serde_json::{Value, json};
use std::{fs, io::Write, path::Path, process::Command, time::Instant};

type Result<T> = std::result::Result<T, String>;
fn ms(start: Instant) -> f64 {
    start.elapsed().as_secs_f64() * 1000.0
}
fn output(root: &Path, name: &str, args: &[&str]) -> String {
    Command::new(name)
        .args(args)
        .current_dir(root)
        .output()
        .ok()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().into())
        .unwrap_or_default()
}
fn tool(command: &mut Command) -> Result<f64> {
    let start = Instant::now();
    let out = command
        .output()
        .map_err(|e| format!("cannot start {command:?}: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "{command:?} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(ms(start))
}
fn sample(
    p: &proverb_core::Program,
    dir: &Path,
    cc: &std::ffi::OsStr,
    backend: &str,
    optimize: bool,
    threads: usize,
) -> Result<Value> {
    let total = Instant::now();
    let started = Instant::now();
    let checked = proverb_erase::Checked::new(p).map_err(|e| e.to_string())?;
    let check_prepare_ms = ms(started);
    let started = Instant::now();
    let ir = proverb_erase::erase(&checked, threads).map_err(|e| e.to_string())?;
    let erase_ms = ms(started);
    let mut options = proverb_testkit::test_options();
    options.threads = threads;
    let started = Instant::now();
    let prepared = proverb_codegen::Prepared::new(&ir, &options)?;
    let backend_prepare_ms = ms(started);
    let c_path = dir.join("program.c");
    let object = dir.join("program.o");
    let library = dir.join("program.so");
    let mut llvm_verify_ms = 0.0;
    let mut llvm_optimize_ms = 0.0;
    let (codegen_ms, object_ms, c_compile_ms, write_ms, source_bytes, target) = if backend == "c" {
        let started = Instant::now();
        let source = proverb_backend_c::emit_prepared(&prepared)?;
        let codegen_ms = ms(started);
        let started = Instant::now();
        fs::write(&c_path, &source).map_err(|e| e.to_string())?;
        let write_ms = ms(started);
        let c_compile_ms = tool(
            Command::new(cc)
                .args([
                    "-std=c11",
                    "-fPIC",
                    "-c",
                    if optimize { "-O2" } else { "-O0" },
                ])
                .arg(&c_path)
                .arg("-o")
                .arg(&object),
        )?;
        (
            codegen_ms,
            0.0,
            c_compile_ms,
            write_ms,
            source.len(),
            "host C target".to_string(),
        )
    } else if backend == "llvm" {
        let result = proverb_backend_llvm::emit_prepared(
            &prepared,
            &proverb_backend_llvm::NativeOptions {
                optimize,
                retain_ir: false,
            },
        )?;
        llvm_verify_ms = result.verify_ms;
        llvm_optimize_ms = result.optimize_ms;
        let started = Instant::now();
        fs::write(&object, &result.object).map_err(|e| e.to_string())?;
        (
            result.lower_ms,
            result.object_ms,
            0.0,
            ms(started),
            0,
            result.target,
        )
    } else {
        let result = proverb_backend_cranelift::emit_prepared(
            &prepared,
            &proverb_backend_cranelift::NativeOptions {
                skip_verifier: false,
                optimize,
                runtime: proverb_backend_cranelift::Runtime::Hosted,
                retain_ir: false,
            },
        )?;
        let started = Instant::now();
        fs::write(&object, &result.object).map_err(|e| e.to_string())?;
        (
            result.lower_compile_ms,
            result.object_ms,
            0.0,
            ms(started),
            0,
            result.target,
        )
    };
    let link_ms = tool(
        Command::new(cc)
            .args(["-shared", "-Wl,-z,defs"])
            .arg(&object)
            .arg(dir.join("bindings.o"))
            .arg("-o")
            .arg(&library),
    )?;
    let total_ms = ms(total);
    Ok(
        json!({ "backend":backend, "profile":if optimize { "release" } else { "dev" }, "threads":threads,
        "target":target, "check_prepare_ms":check_prepare_ms, "erase_ms":erase_ms, "backend_prepare_ms":backend_prepare_ms,
        "llvm_verify_ms":llvm_verify_ms, "llvm_optimize_ms":llvm_optimize_ms, "codegen_ms":codegen_ms, "object_ms":object_ms, "c_compile_ms":c_compile_ms, "write_ms":write_ms, "link_ms":link_ms, "total_ms":total_ms,
        "source_bytes":source_bytes, "object_bytes":fs::metadata(object).map_err(|e| e.to_string())?.len(),
        "artifact_bytes":fs::metadata(library).map_err(|e| e.to_string())?.len() }),
    )
}
fn execute(root: &Path, args: &[String]) -> Result<()> {
    if cfg!(debug_assertions) {
        return Err(
            "use `cargo xtask bench-backends` to build the measuring process with optimization"
                .into(),
        );
    }
    let number = |name: &str, default: usize| -> Result<usize> {
        crate::flag(args, name)
            .map(|s| s.parse().map_err(|_| format!("{name} expects an integer")))
            .unwrap_or(Ok(default))
    };
    let functions = number("--functions", 100)?;
    let units = number("--units", 7)?;
    let runs = number("--runs", 3)?;
    let threads = number("--threads", 0)?;
    if functions == 0 || units == 0 || runs == 0 {
        return Err("functions, units and runs must be positive".into());
    }
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--record" => i += 1,
            "--functions" | "--units" | "--threads" | "--runs" | "--note" if i + 1 < args.len() => {
                i += 2
            }
            s => return Err(format!("unknown or incomplete option {s}")),
        }
    }
    let dir = root.join(format!(
        "compiler/target/bench-backends/{}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let p = crate::bench::backend_program(functions, units);
    let cc = std::env::var_os("CC").unwrap_or_else(|| "cc".into());
    let cc_version = Command::new(&cc)
        .arg("--version")
        .output()
        .map_err(|e| e.to_string())?;
    // The workload includes the model's test-only ticket primitives. Compile
    // their observer bindings once, shared by every backend/profile, and report
    // that external C cost separately rather than hiding it in native timings.
    fs::write(
        dir.join("bindings.c"),
        "void test_mint(void) {}\nvoid test_redeem(void) {}\n",
    )
    .map_err(|e| e.to_string())?;
    let fixture_compile_ms = tool(
        Command::new(&cc)
            .args(["-std=c11", "-O2", "-fPIC", "-c"])
            .arg(dir.join("bindings.c"))
            .arg("-o")
            .arg(dir.join("bindings.o")),
    )?;
    println!("test-only C bindings: {fixture_compile_ms:.2} ms once, shared by all samples");
    let mut results = Vec::new();
    println!(
        "backend    profile run   check    erase  prepare  codegen  LLVM verify  LLVM opt   object  C compile     link    total (ms)"
    );
    for backend in ["c", "cranelift", "llvm"] {
        for optimize in [false, true] {
            for iteration in 0..runs {
                let mut result = sample(&p, &dir, &cc, backend, optimize, threads)
                    .map_err(|e| format!("{e}\nartifacts: {}", dir.display()))?;
                result["run"] = json!(iteration + 1);
                println!(
                    "{:<10} {:<7} {:>3} {:>7.2} {:>8.2} {:>8.2} {:>8.2} {:>11.2} {:>9.2} {:>8.2} {:>10.2} {:>8.2} {:>8.2}",
                    backend,
                    if optimize { "release" } else { "dev" },
                    iteration + 1,
                    result["check_prepare_ms"].as_f64().unwrap(),
                    result["erase_ms"].as_f64().unwrap(),
                    result["backend_prepare_ms"].as_f64().unwrap(),
                    result["codegen_ms"].as_f64().unwrap(),
                    result["llvm_verify_ms"].as_f64().unwrap(),
                    result["llvm_optimize_ms"].as_f64().unwrap(),
                    result["object_ms"].as_f64().unwrap(),
                    result["c_compile_ms"].as_f64().unwrap(),
                    result["link_ms"].as_f64().unwrap(),
                    result["total_ms"].as_f64().unwrap()
                );
                results.push(result);
            }
        }
    }
    if args.iter().any(|a| a == "--record") {
        let cpu = fs::read_to_string("/proc/cpuinfo")
            .unwrap_or_default()
            .lines()
            .find(|l| l.starts_with("model name"))
            .unwrap_or("unknown")
            .to_string();
        let commit = output(root, "git", &["rev-parse", "--short", "HEAD"]);
        let dirty = !output(root, "git", &["status", "--porcelain"]).is_empty();
        let line = json!({"schema":1, "date":output(root,"date",&["-u","+%Y-%m-%dT%H:%M:%SZ"]),
            "commit":format!("{commit}{}",if dirty { "+changes" } else { "" }), "note":crate::flag(args,"--note").unwrap_or_default(),
            "machine":{"cpu":cpu,"cores":std::thread::available_parallelism().map_or(1, usize::from)},
            "rustc":output(root,"rustc",&["--version"]), "cranelift":"0.138.0", "llvm":"19",
            "cc":cc.to_string_lossy(), "cc_version":String::from_utf8_lossy(&cc_version.stdout).lines().next().unwrap_or("unknown"),
            "functions":functions, "units":units, "fixture_bindings_compile_ms":fixture_compile_ms, "artifact":"shared-library", "results":results});
        let mut file = fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(root.join("perf/backends.jsonl"))
            .map_err(|e| e.to_string())?;
        writeln!(file, "{line}").map_err(|e| e.to_string())?;
        println!("recorded in perf/backends.jsonl");
    }
    fs::remove_dir_all(&dir).map_err(|e| e.to_string())?;
    Ok(())
}
pub fn run(root: &Path, args: &[String]) -> bool {
    match execute(root, args) {
        Ok(()) => true,
        Err(e) => {
            eprintln!("error: {e}");
            false
        }
    }
}
pub fn launch(root: &Path, args: &[String]) -> bool {
    Command::new("cargo")
        .args([
            "run",
            "--release",
            "--quiet",
            "--package",
            "xtask",
            "--",
            "bench-backends-run",
        ])
        .args(args)
        .current_dir(root.join("compiler"))
        .status()
        .is_ok_and(|s| s.success())
}

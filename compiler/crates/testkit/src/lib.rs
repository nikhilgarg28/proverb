//! Native execution harness for comparison with the Lean interpreter.
pub mod checked;
pub mod litmus;
mod native;
pub mod package_fixture;
pub use native::{run_cranelift, run_ir_native, run_llvm};
use proverb_backend_c::{Binding, Options, c_function, c_type};
use proverb_erase::{Checked, Program, Type, erase};
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

static NEXT: AtomicUsize = AtomicUsize::new(0);
pub type Result<T> = std::result::Result<T, String>;

pub fn fixtures() -> Vec<(PathBuf, proverb_core::Fixture)> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../litmus-core");
    let mut fixtures = Vec::new();
    for e in fs::read_dir(root).unwrap() {
        let path = e.unwrap().path();
        if path.extension().is_some_and(|e| e == "json") {
            let f = proverb_core::Fixture::from_json(&fs::read_to_string(&path).unwrap()).unwrap();
            fixtures.push((path, f));
        }
    }
    fixtures.sort_by(|a, b| a.0.cmp(&b.0));
    fixtures
}

pub fn test_options() -> Options {
    let mut options = Options::model_memory();
    options
        .bindings
        .insert("mint".into(), Binding::External("test_mint".into()));
    options
        .bindings
        .insert("redeem".into(), Binding::External("test_redeem".into()));
    options
}

fn harness(p: &Program) -> Result<String> {
    let mut out = String::from("\n#include <inttypes.h>\n");
    // Only test declarations, never a fallback for arbitrary trusted code.
    for f in &p.functions {
        if f.body.is_some() {
            continue;
        }
        match f.name.as_str() {
            "mint" => {
                let Type::Struct(s) = p.types[f.result.0] else {
                    return Err("test mint does not return a struct".into());
                };
                if !p.structs[s].fields.is_empty() || !f.params.is_empty() {
                    return Err("test mint signature changed".into());
                }
                out.push_str(&format!(
                    "{} test_mint(void) {{ return; }} /* {} */\n",
                    c_type(f.result),
                    c_type(f.result)
                ));
            }
            "redeem" => {
                if f.params.len() != 1 || p.types[f.result.0] != Type::Unit {
                    return Err("test redeem signature changed".into());
                }
                let t = f.locals[f.params[0].local.0].ty;
                out.push_str(&format!(
                    "{} test_redeem(void) {{ return; }} /* {} */\n",
                    c_type(f.result),
                    c_type(t)
                ));
            }
            _ => (),
        }
    }
    let (id, f) = p
        .functions
        .iter()
        .enumerate()
        .find(|(_, f)| f.name == "main")
        .ok_or("no core main")?;
    if !f.params.is_empty() {
        return Err("the test entry needs runtime arguments".into());
    }
    out.push_str("int main(void) {\n");
    let call = format!("{}()", c_function(id));
    match p.types[f.result.0] {
        Type::Integer { bits: 128, signed } => {
            // Print the actual result bits. Rust formats the result afterward;
            // the C observer neither requires __int128 nor divides using the
            // wide arithmetic helpers it is testing.
            let bits = if signed {
                format!("pv_i128_bits({call})")
            } else {
                call
            };
            out.push_str(&format!(
                "  pv_u128 bits = {bits};\n  printf(\"wide %016\" PRIx64 \"%016\" PRIx64 \"\\n\", pv_u128_hi(bits), pv_u128_lo(bits));\n"
            ));
        }
        Type::Integer { signed, .. } => out.push_str(&format!(
            "  printf(\"returns %\" PRI{}64 \"\\n\", ({}int64_t){call});\n",
            if signed { "i" } else { "u" },
            if signed { "" } else { "u" }
        )),
        Type::U32 => out.push_str(&format!(
            "  printf(\"returns %\" PRIu32 \"\\n\", {call});\n"
        )),
        Type::Bool => out.push_str(&format!(
            "  printf(\"returns %s\\n\", {call} ? \"true\" : \"false\");\n"
        )),
        Type::Unit => out.push_str(&format!("  (void){call}; puts(\"returns ()\");\n")),
        _ => return Err("the test harness observes only scalar and unit entry results".into()),
    }
    out.push_str("  return 0;\n}\n");
    Ok(out)
}

// Wide observations preserve both limbs. The native adapter passes a
// pointer to avoid introducing a public C ABI for wide scalar arguments.
const WIDE_OBSERVER: &str = r#"
__extension__ typedef unsigned __int128 test_u128;
__extension__ typedef __int128 test_i128;
static void test_print_wide(test_u128 n, bool negative) {
    char text[40];
    char *p = text + sizeof(text);
    *--p = '\0';
    do {
        *--p = (char)('0' + (unsigned)(n % 10));
        n /= 10;
    } while (n != 0);
    printf("returns %s%s\n", negative ? "-" : "", p);
}
"#;

/// Run test tooling with a deadline and retained output files.
pub fn run_bounded(
    command: &mut Command,
    seconds: u64,
    dir: &std::path::Path,
    name: &str,
) -> Result<Output> {
    // Files avoid pipe-buffer deadlocks even for a misbehaving executable.
    let stdout = dir.join(format!("{name}.stdout"));
    let stderr = dir.join(format!("{name}.stderr"));
    let mut child = command
        .stdout(Stdio::from(
            fs::File::create(&stdout).map_err(|e| e.to_string())?,
        ))
        .stderr(Stdio::from(
            fs::File::create(&stderr).map_err(|e| e.to_string())?,
        ))
        .spawn()
        .map_err(|e| format!("cannot start {command:?}: {e}"))?;
    let start = Instant::now();
    loop {
        if let Some(status) = child.try_wait().map_err(|e| e.to_string())? {
            return Ok(Output {
                status,
                stdout: fs::read(stdout).map_err(|e| e.to_string())?,
                stderr: fs::read(stderr).map_err(|e| e.to_string())?,
            });
        }
        if start.elapsed() > Duration::from_secs(seconds) {
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!("{name} timed out after {seconds}s"));
        }
        std::thread::sleep(Duration::from_millis(5));
    }
}

pub fn run_c(source: &str, optimized: bool, sanitize: bool) -> Result<String> {
    run_c_with_objects(source, &[], optimized, sanitize)
}

pub fn run_c_with_objects(
    source: &str,
    objects: &[&[u8]],
    optimized: bool,
    sanitize: bool,
) -> Result<String> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../target/runs")
        .join(format!(
            "{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let result = (|| {
        let code = dir.join("program.c");
        let bin = dir.join("program");
        fs::write(&code, source).map_err(|e| e.to_string())?;
        let mut compiler = Command::new(std::env::var_os("CC").unwrap_or_else(|| "cc".into()));
        compiler.args([
            "-std=c11",
            "-pedantic-errors",
            "-Wall",
            "-Wextra",
            "-Werror",
            if optimized { "-O2" } else { "-O0" },
        ]);
        if sanitize {
            compiler.args([
                "-fsanitize=address,undefined",
                "-fno-sanitize-recover=all",
                "-fno-omit-frame-pointer",
                "-fno-pie",
                "-no-pie",
            ]);
        }
        compiler.arg(&code);
        for (i, bytes) in objects.iter().enumerate() {
            let path = dir.join(format!("native-{i}.o"));
            fs::write(&path, bytes).map_err(|e| e.to_string())?;
            compiler.arg(path);
        }
        compiler.arg("-o").arg(&bin);
        let built = run_bounded(&mut compiler, 60, &dir, "compile")?;
        if !built.status.success() {
            return Err(format!(
                "C compilation failed: {}",
                String::from_utf8_lossy(&built.stderr)
            ));
        }
        let mut command = Command::new(&bin);
        command
            .current_dir(&dir)
            .env("ASAN_OPTIONS", "detect_leaks=1:abort_on_error=1")
            .env("UBSAN_OPTIONS", "halt_on_error=1:print_stacktrace=1");
        let ran = run_bounded(&mut command, 10, &dir, "run")?;
        let stderr = String::from_utf8_lossy(&ran.stderr);
        if stderr.contains("Sanitizer") || stderr.contains("runtime error:") {
            return Err(format!("sanitizer failure: {stderr}"));
        }
        if ran.status.success() {
            return Ok(String::from_utf8_lossy(&ran.stdout).trim().to_string());
        }
        #[cfg(unix)]
        {
            use std::os::unix::process::ExitStatusExt;
            if ran.status.signal() == Some(6) && stderr.starts_with("proverb: ") {
                return Ok("aborts".into());
            }
        }
        Err(format!("unexpected exit {}: {stderr}", ran.status))
    })();
    match result {
        Ok(r) => {
            fs::remove_dir_all(&dir).map_err(|e| e.to_string())?;
            Ok(r)
        }
        Err(e) => Err(format!("{e}\nartifacts: {}", dir.display())),
    }
}

/// Compile erased runtime IR to C with the test harness around its `main`,
/// run it, and return what the harness prints (`returns <value>`).
pub fn run_ir_c(ir: &Program, optimized: bool, sanitize: bool) -> Result<String> {
    run_ir_c_with_prefix(ir, optimized, sanitize, "")
}

pub fn run_ir_c_portable(ir: &Program, optimized: bool, sanitize: bool) -> Result<String> {
    run_ir_c_with_prefix(
        ir,
        optimized,
        sanitize,
        "#define PROVERB_FORCE_PORTABLE_INT128 1\n",
    )
}

fn run_ir_c_with_prefix(
    ir: &Program,
    optimized: bool,
    sanitize: bool,
    prefix: &str,
) -> Result<String> {
    let mut source = String::from(prefix);
    source.push_str(&proverb_backend_c::emit(ir, &test_options())?);
    source.push_str(&proverb_backend_c::namespace_types(ir, &harness(ir)?));
    let output = run_c(&source, optimized, sanitize)?;
    // The harness prints a 128-bit result's bits; read them at main's type.
    let Some(hex) = output.strip_prefix("wide ") else {
        return Ok(output);
    };
    let bits =
        u128::from_str_radix(hex, 16).map_err(|_| format!("invalid wide result: {output}"))?;
    let main = ir
        .functions
        .iter()
        .find(|f| f.name == "main")
        .ok_or("no main")?;
    match ir.types[main.result.0] {
        Type::Integer {
            bits: 128,
            signed: false,
        } => Ok(format!("returns {bits}")),
        Type::Integer {
            bits: 128,
            signed: true,
        } => Ok(format!("returns {}", bits as i128)),
        _ => Err(format!("unexpected wide result: {output}")),
    }
}

pub fn run_program(p: &proverb_core::Program, optimized: bool, sanitize: bool) -> Result<String> {
    run_program_c(p, optimized, sanitize, false)
}

/// Compile the same generated C with its portable wide representation forced.
pub fn run_program_portable_int128(
    p: &proverb_core::Program,
    optimized: bool,
    sanitize: bool,
) -> Result<String> {
    run_program_c(p, optimized, sanitize, true)
}

fn run_program_c(
    p: &proverb_core::Program,
    optimized: bool,
    sanitize: bool,
    portable_int128: bool,
) -> Result<String> {
    proverb_core::foreign::check_test_entry(p)?;
    let checked = Checked::new(p).map_err(|e| e.to_string())?;
    let erased = erase(&checked, 1).map_err(|e| e.to_string())?;
    let mut source = String::new();
    if portable_int128 {
        source.push_str("#define PROVERB_FORCE_PORTABLE_INT128 1\n");
    }
    source.push_str(&proverb_backend_c::emit(&erased, &test_options())?);
    source.push_str(&proverb_backend_c::namespace_types(
        &erased,
        &harness(&erased)?,
    ));
    let output = run_c(&source, optimized, sanitize)?;
    if let Some(hex) = output.strip_prefix("wide ") {
        let bits =
            u128::from_str_radix(hex, 16).map_err(|_| format!("invalid wide result: {output}"))?;
        let result = p.fn_("main").unwrap();
        return match result.ret {
            proverb_core::Ty::Int(128) => Ok(format!("returns {bits}")),
            proverb_core::Ty::SInt(128) => Ok(format!("returns {}", bits as i128)),
            _ => Err(format!("unexpected wide result: {output}")),
        };
    }
    Ok(output)
}

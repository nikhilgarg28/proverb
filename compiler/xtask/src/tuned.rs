//! `cargo xtask tuned-build`: a `proverb` that is laid out for what it spends
//! its time on. The compiler is built twice. The first build counts how often
//! each branch and call is taken while it compiles std and an example, and
//! the second is optimized with these counts. An ordinary release build is not
//! affected: this one has its own target directory.

use std::ffi::OsString;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread::sleep;
use std::time::{Duration, Instant};

/// What is compiled besides std to count. CI runs its tests too.
const PACKAGE: &str = "examples/iterators/Proverb.toml";

/// How long a daemon may take to write its counts after its command.
const LEAVING: Duration = Duration::from_secs(60);

pub fn build(root: &Path) -> bool {
    match tuned(root) {
        Ok(driver) => {
            println!("{}", driver.display());
            true
        }
        Err(message) => {
            eprintln!("error: {message}");
            false
        }
    }
}

fn tuned(root: &Path) -> Result<PathBuf, String> {
    // Look for it first: the builds before it take minutes.
    let merge = profdata()?;
    let target = root.join("compiler/target/tuned");
    let work = target.join("profile");
    let counts = work.join("counts");
    if work.exists() {
        fs::remove_dir_all(&work).map_err(said(&work))?;
    }
    fs::create_dir_all(&counts).map_err(said(&counts))?;

    eprintln!("1/3 building a compiler that counts");
    let driver = compile(root, &target, "-Cprofile-generate=", &counts)?;
    // The second build replaces it.
    let counting = work.join("proverb");
    fs::copy(&driver, &counting).map_err(said(&counting))?;

    eprintln!("2/3 compiling std and an example with it");
    exercise(root, &counting, &work, &counts)?;
    let profile = work.join("proverb.profdata");
    let mut command = Command::new(merge);
    run(command.arg("merge").arg("-o").arg(&profile).arg(&counts))?;

    eprintln!("3/3 building the compiler with these counts");
    compile(root, &target, "-Cprofile-use=", &profile)
}

/// Build the release driver with one more flag for rustc.
fn compile(root: &Path, target: &Path, flag: &str, path: &Path) -> Result<PathBuf, String> {
    let mut flag = OsString::from(flag);
    flag.push(path);
    // The encoded form allows spaces in the path. It takes the place of
    // `RUSTFLAGS`, whose flags are kept.
    let given = std::env::var("RUSTFLAGS").unwrap_or_default();
    let mut flags = OsString::new();
    for given in given.split_whitespace() {
        flags.push(given);
        flags.push("\x1f");
    }
    flags.push(flag);
    let mut cargo = Command::new("cargo");
    cargo
        .args(["build", "--release", "--package", "proverb-driver"])
        .arg("--target-dir")
        .arg(target)
        .env("CARGO_ENCODED_RUSTFLAGS", flags)
        .current_dir(root.join("compiler"));
    run(&mut cargo)?;
    let name = format!("proverb{}", std::env::consts::EXE_SUFFIX);
    Ok(target.join("release").join(name))
}

/// Compile std and the package, whose tests run from memory and as a program.
fn exercise(root: &Path, driver: &Path, work: &Path, counts: &Path) -> Result<(), String> {
    let proverb = |arguments: &[&str]| {
        let mut command = Command::new(driver);
        command
            .args(arguments)
            .env("PROVERB_SYSROOT", work.join("std"))
            .env("PROVERB_CACHE_DIR", work.join("cache"))
            .env("PROVERB_DAEMON_IDLE", "0")
            // A file for each process, so that one can wait for the last.
            .env("LLVM_PROFILE_FILE", counts.join("%p.profraw"))
            .stdout(Stdio::null());
        command
    };
    run(&mut proverb(&["std", "build"]))?;
    let package = root.join(PACKAGE);
    for kind in ["--jit", "--aot"] {
        let cache = work.join("cache");
        if cache.exists() {
            fs::remove_dir_all(&cache).map_err(said(&cache))?;
        }
        let before = written(counts)?;
        run(proverb(&["test", kind, "--manifest-path"]).arg(&package))?;
        // The command and its daemon each write a file as they end, and the
        // daemon ends last.
        let start = Instant::now();
        while written(counts)? < before + 2 {
            if start.elapsed() > LEAVING {
                return Err("the daemon wrote no counts".into());
            }
            sleep(Duration::from_millis(100));
        }
    }
    settle(counts)
}

/// How many processes have written their counts.
fn written(counts: &Path) -> Result<usize, String> {
    let entries = fs::read_dir(counts).map_err(said(counts))?;
    Ok(entries.count())
}

/// Wait until no file grows any more.
fn settle(counts: &Path) -> Result<(), String> {
    let sizes = || {
        let entries = fs::read_dir(counts)?;
        let size = |entry: io::Result<fs::DirEntry>| Ok(entry?.metadata()?.len());
        entries.map(size).sum::<io::Result<u64>>()
    };
    let mut last = sizes().map_err(said(counts))?;
    loop {
        sleep(Duration::from_secs(1));
        let now = sizes().map_err(said(counts))?;
        if now == last {
            return Ok(());
        }
        last = now;
    }
}

/// The tool that merges counts, as it comes with this Rust.
fn profdata() -> Result<PathBuf, String> {
    let output = Command::new("rustc")
        .args(["--print", "target-libdir"])
        .output()
        .map_err(|e| format!("rustc: {e}"))?;
    let library = PathBuf::from(String::from_utf8_lossy(&output.stdout).trim());
    let name = format!("llvm-profdata{}", std::env::consts::EXE_SUFFIX);
    let tool = library.with_file_name("bin").join(name);
    if tool.is_file() {
        return Ok(tool);
    }
    Err("this needs `llvm-profdata`: run `rustup component add llvm-tools` in `compiler/`".into())
}

fn run(command: &mut Command) -> Result<(), String> {
    let name = command.get_program().to_string_lossy().into_owned();
    match command.status() {
        Ok(status) if status.success() => Ok(()),
        Ok(status) => Err(format!("{name}: {status}")),
        Err(e) => Err(format!("{name}: {e}")),
    }
}

fn said(path: &Path) -> impl Fn(io::Error) -> String {
    move |e| format!("{}: {e}", path.display())
}

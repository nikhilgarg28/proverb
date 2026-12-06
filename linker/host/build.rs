// Bootstrap the independent relocation auditor with the existing compiler.
use std::{env, path::PathBuf, process::Command};

fn run(command: &mut Command) {
    let status = command.status().expect("start linker bootstrap tool");
    assert!(status.success(), "{command:?} failed with {status}");
}

fn main() {
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let compiler = env::var_os("PROVERB").unwrap_or_else(|| "proverb".into());
    println!("cargo:rerun-if-env-changed=PROVERB");
    println!("cargo:rerun-if-changed=../src");
    println!("cargo:rerun-if-changed=../Proverb.toml");
    println!("cargo:rerun-if-changed=../Proverb.lock");
    if std::path::Path::new(&compiler).is_file() {
        println!("cargo:rerun-if-changed={}", compiler.to_string_lossy());
    }
    assert_eq!(
        env::var("HOST").unwrap(),
        env::var("TARGET").unwrap(),
        "the bootstrap currently requires a native build"
    );
    assert_eq!(env::var("CARGO_CFG_TARGET_OS").unwrap(), "linux");
    assert_eq!(env::var("CARGO_CFG_TARGET_ARCH").unwrap(), "x86_64");
    println!("cargo:rerun-if-changed=src/start-x86_64.s");
    run(Command::new("as")
        .args(["--64", "src/start-x86_64.s", "-o"])
        .arg(out.join("start.o")));
    let object = out.join("audit.o");
    run(Command::new(compiler)
        .args([
            "build",
            "--backend",
            "cranelift",
            "--emit",
            "obj",
            "--lib",
            "--locked",
            "--manifest-path",
            "../Proverb.toml",
            "-o",
        ])
        .arg(&object));
    run(Command::new("ar")
        .arg("crs")
        .arg(out.join("libproverb_audit.a"))
        .arg(object));
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static=proverb_audit");
}

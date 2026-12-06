// Bootstrap the independent relocation auditor with the existing compiler.
use std::{env, path::PathBuf, process::Command};

#[path = "../../compiler/abort_messages.rs"]
mod abort_messages;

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
    let os = env::var("CARGO_CFG_TARGET_OS").unwrap();
    let arch = env::var("CARGO_CFG_TARGET_ARCH").unwrap();
    let backend = match (os.as_str(), arch.as_str()) {
        ("linux", "x86_64") => {
            println!("cargo:rerun-if-changed=src/start-x86_64.s");
            println!("cargo:rerun-if-changed=../../compiler/abort_messages.rs");
            println!(
                "cargo:rerun-if-changed=../../compiler/crates/backend_cranelift/src/abort_messages.txt"
            );
            abort_messages::assemble(&out);
            run(Command::new("as")
                .arg("-I")
                .arg(&out)
                .args(["--64", "src/start-x86_64.s", "-o"])
                .arg(out.join("start.o")));
            "cranelift"
        }
        // Bootstrap the scalar verifier with the supported native C backend.
        ("macos", "aarch64") => "c",
        _ => panic!("proverb-link cannot build natively for {arch}-{os}"),
    };
    let object = out.join("audit.o");
    run(Command::new(compiler)
        .args([
            "build",
            "--backend",
            backend,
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

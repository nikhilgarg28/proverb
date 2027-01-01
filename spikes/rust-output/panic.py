"""Workspace profiles, libtest, host tools and a runner that isolates tests."""
from trials import *
import json, shutil, signal

ROOT = WORK/"panic"
ABORT = '[profile.dev]\npanic = "abort"\n[profile.release]\npanic = "abort"\n'
GUARD = """#[cfg(all(panic = "unwind", test))]
compile_error!("guard: test unwind");
#[cfg(all(panic = "unwind", not(test)))]
compile_error!("guard: ordinary unwind");
"""
CHECK = "check --workspace --message-format=json --all-targets"

def cargo(path, command, expect, **env):
    p = run(Q, *command.split(), cwd=path, env=env, ok=False)
    lines = []
    for line in p.stdout.splitlines():
        if line.startswith("{"):
            msg = json.loads(line).get("message", {})
            line = msg.get("message","")
        if any(k in line for k in ["guard:", "host:", "caught", "child:", "panicked at", "passed;", "error:"]):
            lines.append(line[:145])
    print(path.name, command, env, p.returncode, " ".join(dict.fromkeys(lines))[:390], flush=True)
    assert p.returncode == expect, p.stdout[-2000:]
    return p.stdout

def package(path, name, manifest, code, file="lib"):
    if "[workspace]" not in manifest: manifest+="\n[workspace]\n"
    write(path/"Cargo.toml",f'[package]\nname = "{name}"\nversion = "0.1.0"\nedition = "2024"\n'+manifest)
    write(path/f"src/{file}.rs", code)

def explore():
    if ROOT.exists(): shutil.rmtree(ROOT)
    binary, lib, user, tool, leaf = (ROOT/n for n in ["binary", "guarded", "consumer", "tool", "leaf"])
    package(leaf,"leaf","",'''pub fn fail() { panic!("rust dependency"); }
pub fn thread() { let _ = std::thread::spawn(fail).join(); }
''')
    package(binary,"binary",ABORT+'[dependencies]\nleaf = { path = "../leaf" }\n',GUARD+'''
fn main() {
    match std::env::args().nth(1).as_deref() {
        Some("own") => panic!("generated code"),
        Some("dep") => leaf::fail(),
        Some("thread") => leaf::thread(),
        _ => println!("child: ok"),
    }
}
''',"main")
    write(binary/"build.rs",'''fn main() {
    println!("cargo:warning=host: unwind={} target={}", cfg!(panic="unwind"),
             std::env::var("CARGO_CFG_PANIC").unwrap());
}''')
    for cmd in ["build", "build --release", "check", "clippy", "run"]:
        cargo(binary,cmd,0)
    for cmd in ["test",CHECK,"clippy --all-targets"]:
        cargo(binary,cmd,101)
    cargo(binary,"build",101,CARGO_PROFILE_DEV_PANIC="unwind")
    for mode in ["own","dep","thread"]:
        cargo(binary,"run --release -- "+mode,-signal.SIGABRT)
    package(lib,"guarded",ABORT,"#![no_std]\n"+GUARD+"pub fn n() -> usize { 42 }\n")
    cargo(lib,"build --release",0)
    cargo(lib,"test --lib",101)
    # Exempting cfg(test) only helps unit tests. Now try the normal library too.
    write(lib/"src/lib.rs","#![no_std]\n"+GUARD[GUARD.index("#[cfg(all(panic",1):]+"""
pub fn n() -> usize { 42 }
#[test] fn t() { assert_eq!(n(),42); }
""")
    cargo(lib,"test --lib",0)
    write(lib/"tests/client.rs","#[test] fn t() { assert_eq!(guarded::n(),42); }")
    cargo(lib,"test",101)
    package(user,"consumer",'[workspace]\n[dependencies]\nguarded = { path = "../guarded" }\n',
            'fn main() { assert_eq!(guarded::n(),42); }',"main")
    for cmd in ["build","build --release","check","clippy",CHECK]:
        cargo(user,cmd,101)
    write(user/"Cargo.toml",(user/"Cargo.toml").read_text()+ABORT)
    for cmd in ["build","run --release","check","clippy"]:
        cargo(user,cmd,0)
    for cmd in ["test","test --release",CHECK]:
        cargo(user,cmd,101)
    package(tool,"tool",ABORT+'[build-dependencies]\nguarded = { path = "../guarded" }\n','')
    write(tool/"build.rs","fn main() { assert_eq!(guarded::n(),42); }")
    cargo(tool,"build",101)
    # Counterexample with no guard, no unsafe code and a wholly safe Rust caller.
    witness=ROOT/"witness"
    package(witness,"witness",'[dependencies]\nleaf = { path = "../leaf" }\n','''
fn replace(x: &mut u32) {
    *x = 0;
    leaf::fail();
    *x = 1;
}
fn main() {
    let mut x = 1;
    let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| replace(&mut x)));
    leaf::thread();
    println!("caught, x={x}");
}
''',"main")
    assert "caught, x=0" in cargo(witness,"run",0)

if __name__=="__main__": explore()

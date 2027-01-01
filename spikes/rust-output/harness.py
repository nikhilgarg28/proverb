"""Can ordinary Cargo commands coexist with a strict guard in one workspace?"""
from panic import *

def trial():
    d=WORK/"joint"
    if d.exists(): shutil.rmtree(d)
    write(d/"Cargo.toml",'[workspace]\nmembers = ["code", "checks"]\nresolver = "3"\n'+ABORT)
    write(d/"code/Cargo.toml",'''[package]
name = "checked"
version = "0.1.0"
edition = "2024"
[[bin]]
name = "checked"
path = "src/main.rs"
test = false
''')
    write(d/"code/src/main.rs",GUARD+'fn main() { assert!(cfg!(panic = "abort")); }')
    write(d/"checks/Cargo.toml",'''[package]
name = "checks"
version = "0.1.0"
edition = "2024"
[lib]
doctest = false
''')
    write(d/"checks/src/lib.rs",'''#[cfg(test)]
mod tests {
    #[test]
    fn checked() {
        let mut cmd = std::process::Command::new(std::env::var_os("QCARGO").unwrap());
        cmd.args(["run","--offline","--locked","-p","checked"]);
        if !cfg!(debug_assertions) { cmd.arg("--release"); }
        assert!(cmd.status().unwrap().success());
    }
}
''')
    for cmd in ["build","check","clippy","test","test --release",CHECK,"clippy --all-targets","test --all-targets"]:
        p=run(Q,*cmd.split(),cwd=d,ok=False,env={"QCARGO":Q})
        print(cmd,p.returncode,"test ran" if "1 passed" in p.stdout else "",
              "test unwind" if "guard: test unwind" in p.stdout else "")
        if p.returncode and "guard:" not in p.stdout: print(p.stdout[-600:])
    # Cargo checks --all-targets even for a test=false crate. Make this
    # compilation empty: under cfg(test) it exports and runs no Proverb code.
    f=d/"code/src/main.rs"
    write(f,"#![cfg(not(test))]\n"+f.read_text())
    for cmd in [CHECK,"clippy --all-targets","test --all-targets","test"]:
        p=cargo(d,cmd,0,QCARGO=Q)
        if cmd.startswith("test"): assert "1 passed" in p
    cargo(d,"build",101,CARGO_PROFILE_DEV_PANIC="unwind",QCARGO=Q)
    # Dependency crates of the empty test target still build without cfg(test).
    write(d/"code/Cargo.toml",(d/"code/Cargo.toml").read_text()+'[dependencies]\ninner={path="../inner"}\n')
    write(d/"inner/Cargo.toml",'''[package]
name = "inner"
version = "0.1.0"
edition = "2024"
[lib]
test = false
doctest = false
''')
    write(d/"inner/src/lib.rs",'#![no_std]\n#![cfg(not(test))]\n'+GUARD+'pub fn n() -> u32 {42}')
    cargo(d,"test",0,QCARGO=Q)
    cargo(d,CHECK,101,QCARGO=Q)

if __name__=="__main__": trial()

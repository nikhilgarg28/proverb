"""A single package. Test compilations contain proxies only, never the payload."""
from panic import ABORT, CHECK
from trials import Q, WORK, run, write
import shutil

MANIFEST = '''[package]
name = "guarded_lib"
edition = "2024"
version = "0.1.0"
autotests = false
autobins = false
[lib]
doctest = false
[[bin]]
name = "test-child"
path = "tests/child.rs"
test = false
required-features = ["test-child"]
[features]
test-child = []
[workspace]
resolver = "3"
'''

# Mutually exclusive items keep #[test] in the original module.
CODE = r'''
#[cfg(all(not(test), panic="unwind"))]
compile_error!("guarded payload requires abort");
#[cfg(not(test))]
pub fn invoke(f: impl FnOnce()) { f() }

#[cfg(all(not(test), feature="test-child"))]
pub fn exercise() {
    invoke(|| {
        if std::env::var_os("WORKER_PANIC").is_some() {
            let _ = std::thread::spawn(|| panic!("worker")).join();
        }
        println!("case completed");
    });
}

#[cfg(test)]
#[test]
fn exercise() {
    let mut cmd = std::process::Command::new(env!("CARGO"));
    cmd.args(["run","--quiet","--locked","--offline","--features","test-child","--bin","test-child"]);
    if !cfg!(debug_assertions) { cmd.arg("--release"); }
    let r = cmd.output().unwrap();
    assert!(r.status.success(), "{:?}", r);
    assert_eq!(r.stdout, b"case completed\n");
}
'''
CHILD = '''#[cfg(not(test))]
fn main() { guarded_lib::inner::exercise() }
'''

def test():
    d = WORK/"one-package"
    if d.exists(): shutil.rmtree(d)
    write(d/"Cargo.toml",MANIFEST + ABORT)
    write(d/"src/lib.rs","pub mod inner;")
    # The experiment uses the required local wrapper even in the proxy.
    write(d/"src/inner.rs",CODE.replace('env!("CARGO")',f'"{Q}"'))
    write(d/"tests/child.rs",CHILD)
    def try_cmd(cmd, status, **env):
        p=run(Q,*cmd.split(),"--offline",env=env,cwd=d,ok=False)
        assert p.returncode==status, p.stdout[-1600:]
        print(cmd,env,status,[l for l in p.stdout.splitlines() if 'test result' in l or 'error: guarded' in l],flush=True)
        return p.stdout
    for cmd in ["build", "test","test --release",CHECK,"clippy --all-targets"]:
        log=try_cmd(cmd,0)
        if cmd.startswith("test"): assert "1 passed" in log
    # Explicitly selecting the child as a test asks for an unwinding library.
    assert "guarded payload requires abort" in try_cmd("test --all-features --all-targets",101)
    assert "1 failed" in try_cmd("test",101,WORKER_PANIC="1")
    for cmd in ["build","build --all-features", "build --all-features --all-targets","build --lib --tests"]:
        assert "guarded payload requires abort" in try_cmd(cmd,101,CARGO_PROFILE_DEV_PANIC="unwind")

if __name__=="__main__": test()

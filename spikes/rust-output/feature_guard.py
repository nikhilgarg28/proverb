"""Can a test-only Cargo feature also disable the guard on ordinary code?"""
from trials import Q, WORK, run, write
from panic import ABORT, CHECK
import shutil

LIB = """
#[cfg(all(panic="unwind",not(any(test,feature="unwinding-tests"))))]
compile_error!("requires abort");
/// ```
/// assert_eq!(genlib::n(), 42);
/// ```
pub fn n() -> u32 { 42 }
pub fn feature() -> bool { cfg!(feature="unwinding-tests") }
pub fn witness(x: &mut i32, f: impl FnOnce()) { *x=0; f(); *x=1; }
#[test] fn unit() { assert_eq!(n(),42) }
"""
CLIENT = """
fn main() {
    let mut x = 1;
    if cfg!(panic="unwind") {
        let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(||
            genlib::witness(&mut x, || panic!("callback"))));
    }
    println!("client test={} unwind={} feature={} x={}", cfg!(test),
             cfg!(panic="unwind"),genlib::feature(), x);
}
"""
DEV = '[dev-dependencies]\ngenlib={path="../genlib", features=["unwinding-tests"]}\n'
ROOT = WORK/"features"

def trial(directory, cmd, override=False):
    env = {"CARGO_PROFILE_DEV_PANIC":"unwind", "CARGO_PROFILE_RELEASE_PANIC":"unwind"} if override else {}
    r = run(Q, *cmd.split(), "--offline", cwd=directory, env=env, ok=False)
    markers = [l for l in r.stdout.splitlines() if l.startswith("client test=") or "test result:" in l]
    if r.returncode:
        assert "requires abort" in r.stdout, r.stdout[-1700:]
    print(directory.name, cmd, "override" if override else "default", r.returncode, *markers, flush=True)
    return r

def setup(resolver):
    d = ROOT/f"v{resolver}"
    g = d/"genlib"
    c = d/"client"
    write(d/"Cargo.toml", f'[workspace]\nmembers=["genlib","client"]\nresolver="{resolver}"\n'+ABORT)
    write(g/"Cargo.toml",'''[package]
name="genlib"
version="0.1.0"
edition="2024"
[features]
unwinding-tests=[]
[dev-dependencies]
genlib={path=".", features=["unwinding-tests"]}
''')
    write(g/"src/lib.rs", LIB)
    write(g/"tests/external.rs", "#[test] fn external() { assert_eq!(genlib::n(),42); }")
    write(c/"Cargo.toml",'''[package]
name="client"
version="0.1.0"
edition="2024"
[dependencies]
genlib={path="../genlib"}
''')
    write(c/"src/main.rs", CLIENT)
    write(c/"examples/demo.rs", CLIENT)
    write(c/"tests/client.rs", "#[test] fn works() { assert_eq!(genlib::n(),42); }")
    return d,g,c

if __name__ == "__main__":
    if ROOT.exists(): shutil.rmtree(ROOT)
    for resolver in (3,2,1):
        d,g,c=setup(resolver)
        print("resolver",resolver,"only self-dev")
        if resolver == 3:
            for cmd in ("test", "test --release", CHECK.replace(" --workspace",""), "clippy --all-targets"):
                assert trial(g,cmd).returncode==0
        for cmd in ("build --workspace", "build --workspace --all-targets",
                    "build --workspace --bins --tests", "build --workspace --all-features",
                    "run -p client", "run -p client --features genlib/unwinding-tests"):
            trial(d,cmd,True)
        trial(d,"test -p client")
        trial(d,"test --workspace")
        print("resolver",resolver,"self-dev plus consumer dev")
        write(c/"Cargo.toml",(c/"Cargo.toml").read_text()+DEV)
        for cmd in ("test -p client", "test --workspace", CHECK, "clippy --workspace --all-targets"):
            trial(d,cmd)
        for cmd in ("build --workspace", "build -p client --bins --tests", "build --workspace --all-targets",
                    "run -p client", "run -p client --example demo", "run -p client --release"):
            trial(d,cmd,True)
        # Marker makes a normal, callable binary build observable without
        # executing any binary directly from a target directory.
        write(c/"src/main.rs",CLIENT+'\n#[cfg(all(not(test),panic="unwind"))]\ncompile_error!("ordinary client with unwind");')
        for cmd in ("build --workspace --all-targets", "build -p client --bins --tests"):
            p=run(Q,*cmd.split(),"--offline",cwd=d,env={"CARGO_PROFILE_DEV_PANIC":"unwind"},ok=False)
            print(cmd, "compiled ordinary client", "ordinary client with unwind" in p.stdout,
                  "stopped at guard", "requires abort" in p.stdout,flush=True)

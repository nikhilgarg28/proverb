"""A checked dependency-free program, including a permitted abort after a write."""
from trials import Q, WORK, proverb, run, write
import shutil
import signal

source = """
use std::perm::Abort;

fn replace(x: &mut u32, ok: bool) needs(&Abort) {
    x = 0;
    std::ops::assert(ok);
    x = 1;
}

fn main() -> u32 needs(Abort) {
    let mut x = 1u32;
    replace(&mut x, false);
    x
}
"""
if __name__ == "__main__":
    root=WORK/"pure-assert"
    if root.exists(): shutil.rmtree(root)
    d=root/"input"
    out=root/"out"
    write(d/"Proverb.toml",'[package]\nname="pure_assert"\nversion="0.1.0"\n')
    write(d/"src/main.prvb",source)
    proverb("build",d,"--offline","--profile","release","--backend","c","-o",root/"app")
    c=run(root/"app",ok=False)
    assert c.returncode == -signal.SIGABRT
    print("Proverb C",c.returncode,flush=True)
    run(Q,"run","--offline","--locked","-q","--",d,out)
    file=out/"src/main.rs"
    printed=file.read_text()
    print(printed,flush=True)
    # Retain the printed operation and replace only the launcher with
    # a Rust caller to test the proposed unguarded case. No dependency.
    assert "assert!(ok)" in printed and "compile_error!" not in printed
    write(file,printed.split("fn run()")[0]+"""
fn main() {
    let mut x = 1;
    let r=std::panic::catch_unwind(std::panic::AssertUnwindSafe(||replace(&mut x,false)));
    println!("caught={} x={}",r.is_err(),x);
}
""")
    for flags in [[],["--release"]]:
        p=run(Q,"run","--offline",*flags,cwd=out,env={"CARGO_PROFILE_DEV_PANIC":"unwind","CARGO_PROFILE_RELEASE_PANIC":"unwind"})
        assert "caught=true x=0" in p.stdout,p.stdout
        print(flags,p.stdout.splitlines()[-1],flush=True)

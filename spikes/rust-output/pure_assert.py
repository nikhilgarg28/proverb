"""Check a dependency-free abort under an unwind host. Damage the lowering too."""
from trials import Q, WORK, proverb, run, write
import shutil
from signal import SIGABRT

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

host = """
fn main() {
    let mut x = 1;
    let ok = std::env::args().len() > 1;
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| replace(&mut x, ok)));
    println!("caught={} x={}", r.is_err(), x);
}
"""

if __name__ == "__main__":
    root = WORK/"pure-assert"
    if root.exists():
        shutil.rmtree(root)
    d, out = root/"input", root/"out"
    write(d/"Proverb.toml", '[package]\nname="pure_assert"\nversion="0.1.0"\n')
    write(d/"src/main.prvb", source)
    proverb("build", d, "--offline", "--profile", "release", "--backend", "c", "-o", root/"app")
    c = run(root/"app", ok=False)
    assert c.returncode == -SIGABRT
    print("Proverb C", c.returncode, flush=True)
    run(Q, "run", "--offline", "--locked", "-q", "--", d, out)
    file = out/"src/main.rs"
    printed = file.read_text()
    print(printed, flush=True)
    assert "assert(ok)" in printed and "compile_error!" not in printed
    assert "std::process::abort" in (out/"src/runtime.rs").read_text()
    prefix = printed.split("fn run()")[0]
    env = {"CARGO_PROFILE_DEV_PANIC":"unwind", "CARGO_PROFILE_RELEASE_PANIC":"unwind",
           "RUSTFLAGS":"-Dwarnings"}
    for flags in [[], ["--release"]]:
        def launch(*args):
            return run(Q, "run", "--offline", *flags, "--", *args, cwd=out, env=env, ok=False)
        write(file, prefix+"mod runtime;\n"+host)
        p = launch("ok")
        assert p.returncode == 0 and "caught=false x=1" in p.stdout, p.stdout
        p = launch()
        assert p.returncode == -SIGABRT and "caught=" not in p.stdout, (p.returncode, p.stdout)
        print(flags, "success x=1, failure SIGABRT, catch never returned")
        write(file, prefix.replace("use crate::runtime::assert;", "").replace("assert(ok)", "assert!(ok)")+host)
        p = launch()
        assert p.returncode == 0 and "caught=true x=0" in p.stdout, p.stdout
        print(flags, "damaged", p.stdout.splitlines()[-1], flush=True)
    write(file, printed)

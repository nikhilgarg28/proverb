"""C as built and as published, macOS. The program is the same for all three."""
from trials import *
import shutil, sys

RUST = """
pub fn answer(n: u32) -> u32 {
    if n == 1 { panic!("dependency panic") }
    if n == 3 {
        let _ = std::thread::spawn(|| panic!("thread panic")).join();
    }
    42
}
pub trait Ask { fn ask(&self) -> u32; }
pub fn via(a: &dyn Ask) -> u32 { a.ask() }
"""
RIGHTS = """use std::perm::{Abort, Globals, Heap};
use std::thread::{Deadlock, Spawn};
"""
CALLBACK = """use rust::Rust;
use rust::helpers::{Ask, via};

struct Question { n: u32 }
impl Ask for Question {
    fn ask(&self) -> u32 needs(&Rust) { answer(self.n) }
}
"""
HEADER = """#include <stdint.h>
#ifdef __cplusplus
extern "C"
#endif
uint32_t native_answer(void);
"""
C = """#include "answer.h"
uint32_t native_answer(void) { return 42; }
"""
CPP = """#include "answer.h"
#include <string>
uint32_t native_answer() { return std::string(42, 'a').size(); }
"""
IMPORT = """import c "answer.h" {
    trusted "returns a number" fn native_answer() -> u32;
}
"""
SYSTEM = """use std::ffi::c_ulong;
import c "zlib.h" {
    trusted "reports the flags of zlib" fn zlibCompileFlags() -> c_ulong;
}
"""
LAUNCH = """#include "api.h"
int main(void) { return probe() == 42 ? 0 : 1; }
"""
CASES = ["system", "dynamic", "source", "static", "cpp", "rust", "panic", "callback", "thread",
         "callback_ok", "override", "c_sources", "cpp_sources", "headers"]

def setup(case, d):
    pkg = d/"pkg"
    src = pkg/"src"
    src.mkdir(parents=True)
    manifest = '[package]\nname = "trial"\nversion = "0.1.0"\n'
    own = lend = ""
    libs = []
    if case in ("rust","panic","callback","callback_ok","thread","override"):
        manifest += '[dependencies.rust]\nhelpers = { path = "helpers" }\n'
        write(pkg/"helpers/Cargo.toml", '[package]\nname = "helpers"\nversion = "0.1.0"\nedition = "2024"\n')
        write(pkg/"helpers/src/lib.rs", RUST)
        pre = RIGHTS + "use rust::helpers::answer;\n"
        own = " needs(Abort, Heap, Globals, Spawn, Deadlock)"
        lend = " needs(&Abort, &Heap, &Globals, &Spawn, &Deadlock)"
        if case.startswith("callback"):
            pre += CALLBACK
            body = "let q = Question { n: %d }; via(&q)" % (case == "callback")
        else:
            body = "answer(%d)" % {"rust":0, "panic":1, "thread":3, "override":3}[case]
    elif case == "system":
        pre = SYSTEM
        manifest += '[native.zlib]\nlink = "z"\n'
        body = "if zlibCompileFlags() != 0 { 42 } else { 0 }"
        libs = ["-lz"]
    else:
        pre, body = IMPORT, "native_answer()"
        write(src/"answer.h", HEADER)
        cpp = case.startswith("cpp")
        file = "answer.cc" if cpp else "answer.c"
        write(src/file, CPP if cpp else C)
        if case == "source":
            libs = [src/file]
        elif case == "dynamic":
            lib = pkg/"libanswer.dylib"
            run("cc", "-dynamiclib", src/file, "-o", lib)
            manifest += '[native.answer]\nlink = "answer"\nkind = "dynamic"\nsearch = ["."]\n'
            libs = [lib]
        elif case in ("static","cpp"):
            run("c++" if cpp else "cc", "-c", src/file, "-o", d/"answer.o")
            archive = pkg/"libanswer.a"
            run("ar", "rcs", archive, d/"answer.o")
            manifest += '[native.answer]\nlink = "answer"\nkind = "static"\nsearch = ["."]\n'
            libs = [archive]
            if cpp:
                manifest += '[native.runtime]\nlink = "c++"\n'
                libs.append("-lc++")
        else:
            key = 'headers = ["src"]' if case == "headers" else f'sources = ["src/{file}"]'
            manifest += '[native.answer]\nlink = "answer"\n' + key + '\n'
    write(pkg/"Proverb.toml", manifest)
    write(src/"main.prvb", pre + f"""
pub extern fn probe() -> u32{lend} {{ {body} }}
fn main() -> u32{own} {{ if probe() == 42 {{ 0 }} else {{ 1 }} }}
""")
    write(d/"caller.c", LAUNCH)
    return libs

def run_case(case):
    d = WORK/"matrix"/case
    if d.exists(): shutil.rmtree(d)
    libs = setup(case, d)
    def build(*args, **kw):
        if case=="override": kw["env"]={"CARGO_PROFILE_RELEASE_PANIC":"unwind"}
        return proverb("build", d/"pkg", "--offline", "--backend", "c", "--no-cache", *args, ok=False, **kw)
    def show(p):
        return str(p.returncode) + " " + brief(p.stdout).split("on by default")[-1].strip()[:290]
    def check_run(p):
        import signal
        panic = case in ("panic", "callback", "thread")
        assert p.returncode == (-signal.SIGABRT if panic else 0), p.stdout
        if panic or case == "override":
            assert "panicked at" in p.stdout
        return p
    invalid = case in ("c_sources", "cpp_sources", "headers")
    exe = d/"app"
    b = build("-o", exe)
    print(case, "build", show(b if b.returncode else check_run(run(exe, ok=False))), flush=True)
    assert bool(b.returncode) == (invalid or case=="source"), b.stdout
    if b.returncode: assert "P0903" in b.stdout
    h = build("--emit", "header", "-o", d/"api.h")
    assert bool(h.returncode) == invalid, h.stdout
    if h.returncode: print("  header", show(h))
    for name in ("single.c","modules"):
        path = d/name
        p = build("--emit","c","-o", path)
        assert bool(p.returncode) == invalid, p.stdout
        if p.returncode or h.returncode:
            print(" ", name, "emit", show(p))
            continue
        files = sorted(path.glob("*.c")) if path.is_dir() else [path]
        def cc(*flags):
            return run("cc","-std=c11",*files,d/"caller.c","-o",exe,*flags,ok=False)
        bare = cc()
        assert bare.returncode and "Undefined symbols" in bare.stdout, bare.stdout
        print(" ", name, "alone", show(bare))
        archive = list((d/"pkg").rglob("libproverb_rust_shim.a"))
        if archive:
            native = next((d/"pkg").rglob("native.txt"))
            libs = [archive[0], *native.read_text().split()]
        assert libs
        linked = cc(*libs)
        assert not linked.returncode, linked.stdout
        print("  supplied",show(check_run(run(exe,ok=False))),flush=True)

if __name__ == "__main__":
    for name in sys.argv[1:] or CASES:
        assert name in CASES
        run_case(name)

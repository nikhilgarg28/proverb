"""Compile outside callers twice. Only the library changes between the two runs."""
import os
from pathlib import Path
import signal
import subprocess as sp

HERE = Path(__file__).resolve().parent
WORK = HERE.parent / ".work" / "boundary"
WORK.mkdir(parents=True, exist_ok=True)
os.chdir(WORK)

# Each body evaluates to true when the source invariant still holds.
CLIENTS = {
    "construct": ("E0451", "valid(&Key { id: 0, generation: 1 })"),
    "update_record": ("E0451", "let old = pair().0; valid(&Key { id: 0, ..old })"),
    "assign": ("E0616", "let mut k = pair().0; k.id = 0; valid(&k)"),
    "match": ("E0451", "let mut k = pair().0; let Key { ref mut id, .. } = k; *id = 0; valid(&k)"),
    "copy": ("E0382", "let k = pair().0; unique(k, k)"),
    "clone": ("E0599", "let k = pair().0; unique(k.clone(), k)"),
    "default": ("E0277", "valid(&Default::default())"),
    "cell_swap": ("E0599", """let (mut a, mut b) = (lock(1), lock(2));
        std::cell::Cell::from_mut(a.key()).swap(std::cell::Cell::from_mut(b.key()));
        a.valid() && b.valid()"""),
    "swap": ("E0599", """let (mut a, mut b) = (lock(1), lock(2));
        std::mem::swap(a.key(), b.key()); a.valid() && b.valid()"""),
    "replace_key": ("E0599", """let mut a = lock(9);
        let _ = std::mem::replace(a.key(), pair().0); a.valid()"""),
    "take": ("E0599", "let mut a = lock(9); let _ = std::mem::take(a.key()); a.valid()"),
    "forget": ("E0425", "std::mem::forget(begin()); active() == 0"),
    "leak": ("E0425", "let _ = Box::leak(Box::new(begin())); active() == 0"),
    "slot": ("E0425", "let mut t = None; install(&mut t); std::mem::forget(t); active() == 0"),
    "callback": ("E0425", "visit(std::mem::forget); active() == 0"),
    "hidden": ("E0382", "#[allow(unused_mut)] let mut h = open(); h.close() && h.close()"),
    "sealed_right": ("E0133", "release()"),
    "erased_origin": ("E0133", "let (a,b) = pair(); depends(a,b)"),
    "send": ("E0277", "let h = local(); std::thread::spawn(move || h.valid()).join().unwrap()"),
    "sync": ("E0277", """let h = local();
        std::thread::scope(|s| s.spawn(|| h.valid()).join().unwrap())"""),
    "capture": ("E0277", "std::thread::spawn(owner().job()).join().unwrap()"),
    "safe_impl": ("E0277", """struct Lie;
        impl Certified for Lie { fn check(&self) -> bool { false } }
        rely(Lie)"""),
    "law": ("E0277", """struct Lie;
        impl Iterator for Lie {
            type Item = ();
            fn next(&mut self) -> Option<()> { None }
            fn size_hint(&self) -> (usize, Option<usize>) { (0, Some(0)) }
        }
        impl ExactSizeIterator for Lie { fn len(&self) -> usize { 1 } }
        trust(Lie)"""),
    "variance": ("E0308", """let r = exact::Record::<fn(&())>::stamp();
        let changed: exact::Record<fn(&'static ())> = r; changed.consistent()"""),
    "pin": ("E0599", """let mut a = pinned::build(42);
        a.view().set(pinned::issue(43)); a.valid()"""),
    "interior": ("E0599", "let m = exact::mutable(); m.view().set(0); m.valid()"),
    "pending_drop": ("ok", """use std::task::{Context, Waker};
        let mut f = Box::pin(exact::update());
        assert!(f.as_mut().poll(&mut Context::from_waker(Waker::noop())).is_pending());
        drop(f); exact::read() == 1"""),
    "pending_forget": ("ok", """use std::task::{Context, Waker};
        let mut f = Box::pin(exact::update());
        assert!(f.as_mut().poll(&mut Context::from_waker(Waker::noop())).is_pending());
        std::mem::forget(f); exact::read() == 1"""),
    "reenter": ("ok", "let mut seen = 0; update(|| seen = read()); seen == 1"),
}

PANICS = {
    "panic": "panic!(\"dependency\")",
    "resume": "std::panic::resume_unwind(Box::new(()))",
    "drop": """{
        struct Bomb;
        impl Drop for Bomb { fn drop(&mut self) { panic!("drop") } }
        drop(Bomb);
    }""",
}

def run(*args):
    return sp.run(args, text=True, stdout=sp.PIPE, stderr=sp.PIPE)

def client(name, body, library, expect):
    src = Path(name + ".rs")
    src.write_text(f"""#![forbid(unsafe_code)]
use model::*;
fn main() {{
    let ok = {{ {body} }};
    println!("invariant={{ok}}");
}}
""")
    r = run("rustc", "--edition=2024", str(src), "--extern", f"model={library}",
            "-Dwarnings", "-o", name)
    if expect.startswith("E"):
        assert r.returncode and f"error[{expect}]" in r.stderr, (name, r.stderr)
        return expect
    assert r.returncode == 0, (name, r.stderr)
    r = run("./" + name)
    if expect == "abort":
        assert r.returncode == -signal.SIGABRT and "invariant=" not in r.stdout, (name, r)
        return "SIGABRT"
    assert r.returncode == 0 and r.stdout.strip() == "invariant=" + expect, (name, r)
    return r.stdout.strip()

def probe():
    print(run("rustc", "-V").stdout.strip())
    for loose in [True, False]:
        print("loose" if loose else "restricted")
        lib = "libloose.rlib" if loose else "librestricted.rlib"
        r = run("rustc", "--edition=2024", "--crate-name=model", "--crate-type=rlib",
                "-Dwarnings", str(HERE / "model.rs"), "-o", lib, *(["--cfg", "loose"] if loose else []))
        assert r.returncode == 0, r.stderr
        for name, (error, body) in CLIENTS.items():
            expect = "false" if loose else ("true" if error == "ok" else error)
            print(name, client(name, body, lib, expect))
        for name, call in PANICS.items():
            body = f"""std::panic::set_hook(Box::new(|_| {{}}));
                let mut x = 1;
                let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(
                    || replace(&mut x, || {call})));
                x == 1"""
            print(name, client(name, body, lib, "false" if loose else "abort"))
        # A process can observe a temporary write even if the ABI stops an unwind.
        for mode, code in [("hook", 'std::panic::set_hook(Box::new(|_| std::process::exit(10 + read() as i32)));'),
                           ("destructor", '''std::panic::set_hook(Box::new(|_| {}));
struct Observe;
impl Drop for Observe { fn drop(&mut self) { std::process::exit(10 + read() as i32) } }''')]:
            path = Path(mode + ".rs")
            observer = "let _observe = Observe;" if mode == "destructor" else ""
            path.write_text(f'''#![forbid(unsafe_code)]
use model::*;
fn main() {{
    {code}
    update(|| {{ {observer} panic!("observe"); }});
}}''')
            r = run("rustc", "--edition=2024", str(path), "--extern", f"model={lib}",
                    "-Dwarnings", "-o", mode)
            assert not r.returncode, r.stderr
            r = run("./" + mode)
            # Rust also permits aborting without running any unwind drops.
            if mode == "destructor" and r.returncode == -signal.SIGABRT:
                print(mode, "no drop before abort")
            else:
                assert r.returncode == (10 if loose else 11), r
                print(mode, "observed", r.returncode - 10)

if __name__ == "__main__":
    probe()

"""Build a Cargo graph like the one in the proposal. No Proverb compiler needed."""
import os
from pathlib import Path
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
BUILD = HERE.parent / ".work"
QCARGO = os.environ.get("QCARGO", "/Users/nikhil/.local/bin/qcargo")
os.environ.update(JOB_LOCAL="1", CARGO_INCREMENTAL="0",
                  CARGO_TARGET_DIR=str(BUILD / "target"), RUSTFLAGS="-Dwarnings")

LIBRARY = """
#[cfg(all(panic = "unwind", not(any(test, feature = "unwinding-tests"))))]
compile_error!("Proverb requires panic = abort in the workspace root");

pub const CAPACITY: usize = if cfg!(feature="compact") {4} else {8};
static CELL: u8 = 1;
pub fn cell() -> &'static u8 { &CELL }
pub struct Cursor(usize);
impl Cursor { pub fn valid(&self) -> bool { self.0 < CAPACITY } }

#[doc(hidden)]
/// # Safety
/// The caller established i < CAPACITY in this build.
#[inline(always)]
pub unsafe fn cursor(i: usize) -> Cursor { Cursor(i) }
#[doc(hidden)]
pub fn plain(n: u8) -> u8 { within(n) }
pub(crate) fn within(n: u8) -> u8 { n }

// Rust stands in for a caller closure in the generated library.
pub fn replace(x: &mut u32, f: impl FnOnce()) {
    extern "C" fn call<F: FnOnce()>(slot: &mut Option<F>) {
        if let Some(f) = slot.take() { f() }
    }
    *x = 0;
    call(&mut Some(f));
    *x = 1;
    OBS.store(*x, std::sync::atomic::Ordering::SeqCst);
}

static OBS: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(1);
pub fn read() -> u32 { OBS.load(std::sync::atomic::Ordering::SeqCst) }

#[cfg(feature="c-api")]
mod exports {
    // SAFETY: this test link reserves the symbol for the cursor library.
    #[unsafe(no_mangle)]
    unsafe extern "C" fn cursor_plain(n: u8) -> u8 { super::plain(n) }
}
"""

SIBLING = """
// SAFETY: 1 is below both capacities.
let c = unsafe { cursors::cursor(1) };
assert!(c.valid());
assert_eq!(cursors::plain(4), 4);
println!("sibling ok");
"""

PRODUCER = """
pub fn start() -> cursors::Cursor {
    // SAFETY: 6 < 8. This depends on the callee's checked capacity.
    unsafe { cursors::cursor(6) }
}
pub fn cell() -> &'static u8 { cursors::cell() }
"""
READER = """
pub fn read(c: cursors::Cursor) -> bool { c.valid() }
pub fn cell() -> &'static u8 { cursors::cell() }
"""
MAIN = """#![forbid(unsafe_code)]
fn main() {
    assert!(std::ptr::eq(producer::cell(), reader::cell()));
    println!("same static, cursor valid={}", reader::read(producer::start()));
}
"""


def put(path, src):
    p = Path(path)
    p.parent.mkdir(exist_ok=True, parents=True)
    p.write_text(src.strip() + "\n")


def package(name, extra="", version="1.0.0", folder=None):
    put((folder or name) + "/Cargo.toml", f"""
[package]
name = "{name}"
version = "{version}"
edition = "2024"
{extra}
""")


def cargo(label, args, expected, fail=False, exposed=False):
    options = [QCARGO, *args.split(), "--offline", "--quiet"]
    if "PANIC_CASE" in os.environ and args.startswith("test "):
        options.extend(["--", "--nocapture"])
    p = sp.run(options, text=True,
               stdout=sp.PIPE, stderr=sp.STDOUT)
    out = p.stdout
    if exposed:
        assert "reenter=0" in out and "concurrent=0" in out and "hook=0" in out, out
        print(label, "hook, getter and worker read 0", flush=True)
    elif "PANIC_CASE" in os.environ:
        for field in ["reenter", "concurrent", "hook", "drop"]:
            assert field + "=0" not in out, out
        if fail == "abort":
            assert "concurrent=1" in out and "reenter=1" in out, out
    if fail == "abort":
        assert p.returncode and ("SIGABRT" in out or p.returncode in [-6, 134]), (p.returncode, out)
        assert "caught=true" not in out, out
    else:
        assert (p.returncode != 0) == bool(fail) and expected in out, out
    print(label, "SIGABRT" if fail == "abort" else expected, flush=True)


def trials():
    put("Cargo.toml", """
[workspace]
members = ["cursors", "producer", "reader", "client"]
exclude = ["old"]
resolver = "3"
[profile.dev]
panic = "abort"
[profile.release]
panic = "abort"
""")
    package("cursors", """
[features]
compact = []
unwinding-tests = []
c-api = []
[dev-dependencies]
cursors = {path=".", features=["unwinding-tests"]}
""")
    put("cursors/src/lib.rs", LIBRARY)
    put("cursors/src/main.rs", "fn main() {" + SIBLING + "}")
    put("cursors/tests/own.rs", "#[test] fn own() {" + SIBLING + "}")
    dep = '[dependencies]\ncursors={path="../cursors", version="=1.0.0"}'
    package("producer", dep)
    package("reader", dep)
    put("producer/src/lib.rs", PRODUCER)
    put("reader/src/lib.rs", READER)
    package("client", """
[dependencies]
producer={path="../producer"}
reader={path="../reader"}
cursors={path="../cursors"}
[dev-dependencies]
cursors={path="../cursors", features=["unwinding-tests"]}
[features]
compact=["cursors/compact"]
unwinding-tests=["cursors/unwinding-tests"]
""")
    put("client/src/main.rs", MAIN)
    cargo("own library, binary, integration", "test --workspace", "1 passed")
    cargo("C adapter", "run -p cursors --features c-api", "sibling ok")
    for release in ["", " --release"]:
        run = "run -p client" + release
        cargo("compatible" + release, run, "same static, cursor valid=true")
        cargo("unified compact" + release, run+" --features compact",
              "same static, cursor valid=false")
    put("producer/src/lib.rs", """
const _: () = assert!(cursors::CAPACITY == 8, "changed contract");
""" + PRODUCER)
    cargo("checked agreement", "run -p client", "same static, cursor valid=true")
    cargo("checked mismatch", "check -p client --features compact", "changed contract", True)

    for call, error in [("cursor(99)", "E0133"), ("within(2)", "E0603")]:
        put("client/src/main.rs", f"#![forbid(unsafe_code)]\nfn main() {{ let _ = cursors::{call}; }}")
        cargo("outside " + call, "check -p client", error, True)
    put("client/src/main.rs", MAIN)
    package("cursors", '[features]\ncompact=[]\nc-api=[]\nunwinding-tests=[]',
            version="0.9.0", folder="old")
    put("old/src/lib.rs", LIBRARY)
    package("reader", '[dependencies]\ncursors={path="../old"}')
    cargo("distinct versions", "check -p client", "E0308", True)
    package("reader", dep)

    # An external workspace can override the root profile. Test the feature path too.
    os.environ["CARGO_PROFILE_DEV_PANIC"] = "unwind"
    observer = '#![forbid(unsafe_code)]\n' + (HERE / "observer.rs").read_text()
    put("client/src/main.rs", observer + "\nfn main() { trial() }")
    put("client/tests/abort.rs", observer + "\n#[test] fn smoke() { trial() }")
    cargo("unwind default", "check -p client", "Proverb requires panic = abort", True)
    # Avoid selecting a genuinely incompatible capacity in the all-features test.
    put("producer/src/lib.rs", "pub fn cell() -> &'static u8 { cursors::cell() }")
    # Keep the barrier but publish the temporary state. The hook runs before abort.
    put("cursors/src/lib.rs", LIBRARY.replace("*x = 0;",
        "*x = 0; OBS.store(*x, std::sync::atomic::Ordering::SeqCst);"))
    os.environ["PANIC_CASE"] = "panic"
    cargo("visible write", "run -p client --all-features", "", "abort", exposed=True)
    put("cursors/src/lib.rs", LIBRARY)
    for target in ["run -p client --all-features", "test -p client --test abort",
                   "test -p client --all-features --test abort"]:
        for mode in ["direct", "nested", "panic", "rethrow", "implicit", "resume", "source"]:
            os.environ["PANIC_CASE"] = mode
            ok = mode in ["direct", "nested"]
            cargo(target + " " + mode, target, "caught=false x=1", False if ok else "abort")


if __name__ == "__main__":
    BUILD.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=BUILD) as cwd:
        os.chdir(cwd)
        trials()
        os.chdir(HERE)

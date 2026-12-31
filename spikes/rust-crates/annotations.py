"""Right and wrong uses of `#[proverb::needs(..)]`. Each case is a program of its own.

    annotations.py <rust-bridge> <proverb> <folder to work in>
"""
import os, pathlib, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

here = pathlib.Path(__file__).parent.resolve()
bridge, proverb, work = sys.argv[1], sys.argv[2], pathlib.Path(sys.argv[3]).resolve()
RUST = """use std::collections::BTreeMap;
#[derive(Default)]
pub struct Book { words: BTreeMap<String, u32> }
impl Book {
    #[proverb::needs(Heap, Abort, why = "only makes a map")]
    pub fn new() -> Self { Self::default() }
    #[proverb::needs(why = "reads one field")]
    pub fn len(&self) -> usize { self.words.len() }
    pub fn add(&mut self, word: &str) { *self.words.entry(word.into()).or_default() += 1; }
}
#[proverb::needs(Heap, why = "only counts")]
pub fn count(text: &str) -> usize { text.split(' ').count() }
#[proverb::needs(Rust, Suspend)]
pub fn nap() { std::thread::sleep(std::time::Duration::from_millis(1)); }
"""
USE = """use rust::{Book, Rust, count};
use std::ops::abort;
use std::perm::{Abort, Globals, Heap};
use std::thread::{Deadlock, Spawn};
"""
MAIN = "fn main() -> u32 needs(Abort, Heap, Globals, Spawn, Deadlock) {\n%s\n    0\n}\n"
ALL = MAIN % "    let mut b = Book::new();\n    b.add(\"a\");\n    if quiet(&b) != 1 { abort() }\n    if words() != 2 { abort() }"
FEWER = "fn quiet(b: &Book) -> usize { b.len() }\nfn words() -> usize needs(&Heap) { count(\"a b\") }\n"
CASES = {
    # name: (more Rust, Proverb, what has to be said, or None if it runs)
    "fewer": ("", FEWER + ALL, None),
    "heap-is-still-needed": ("", "fn f() -> usize { count(\"a b\") }\n" + MAIN % "    let _ = f();", "`Heap`"),
    "without-an-annotation-all": ("", "fn f(b: &mut Book) needs(&Heap) { b.add(\"a\"); }\n" + MAIN % "    let mut b = Book::new();\n    f(&mut b);", "`Abort`"),
    "drop-still-needs-all": ("", "fn f(b: Book) { let _ = 1u32; }\n" + MAIN % "    f(Book::new());", "drop"),
    "no-reason": ("#[proverb::needs(Heap)]\npub fn f() {}\n", FEWER + ALL, "say why"),
    "no-such-permission": ("#[proverb::needs(Disk, why = \"a\")]\npub fn f() {}\n", FEWER + ALL, "`Disk` is no permission"),
    "a-value-in-a-box-needs-heap": ("#[proverb::needs(why = \"a\")]\npub fn f() -> Book { Book::new() }\n", "use rust::f;\n" + FEWER + ALL, "needs `Heap` and `Abort` too"),
    "a-callback-may-do-all": ("#[proverb::needs(why = \"a\")]\npub fn f(g: impl Fn(u32)) { g(1) }\n", "use rust::f;\n" + FEWER + ALL, "takes a callback"),
    "a-method-of-a-trait": ("impl Drop for Book { #[proverb::needs(why = \"a\")] fn drop(&mut self) {} }\n", FEWER + ALL, "belongs to a trait"),
}
MANIFEST = f"""[package]
name = "app_rust"
version = "0.0.0"
edition = "2024"

[workspace]

[dependencies]
proverb = {{ path = "{here}/needs" }}
"""


def run(case):
    name, (rust, code, says) = case
    package = work / "annotations" / name
    for file, text in {
        "Proverb.toml": "manifest-version = 1\n[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n[dependencies]\nrust = { path = \"rust\", trusted = \"=0.0.0\" }\n",
        "src/main.prvb": USE + code, "rust/Cargo.toml": MANIFEST, "rust/src/lib.rs": RUST + rust,
    }.items():
        (package / file).parent.mkdir(parents=True, exist_ok=True)
        (package / file).write_text(text)
    ran = subprocess.run([bridge, package], capture_output=True, text=True)
    if ran.returncode == 0:
        env = os.environ | {"LIBRARY_PATH": str(package / "rust/lib")}
        ran = subprocess.run([proverb, "run", package], capture_output=True, text=True, env=env)
    text = ran.stdout + ran.stderr
    right = ran.returncode == 0 if says is None else ran.returncode != 0 and says in text
    said = [l for l in text.splitlines() if "error" in l]
    return right, f"{'right' if right else 'WRONG'} {name} {ran.returncode} {' // '.join(said[:3 if not right else 1])}"


with ThreadPoolExecutor(4) as pool:
    done = list(pool.map(run, CASES.items()))
# Proverb's compiler has no `Suspend` yet, so this only looks at the declaration
run(("suspend", ("", "use rust::nap;\n" + MAIN % "    nap();", None)))
printed = "".join(p.read_text() for p in (work / "annotations/suspend/rust/src").glob("*.prvb"))
right = "needs(&Rust, &mut Suspend)" in printed and "use std::task::Suspend;" in printed
done.append((right, f"{'right' if right else 'WRONG'} suspend, as printed"))
print("\n".join(line for _, line in done))
sys.exit(not all(right for right, _ in done))

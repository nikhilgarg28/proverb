"""Mistakes in a program that uses the crate `wordbook`. Each has to be refused
by Proverb, or has to end the program. Those with None are no mistakes.

    mistakes.py <rust-bridge> <proverb> <folder to work in>
"""
import os, pathlib, shutil, subprocess, sys

here = pathlib.Path(__file__).parent.resolve()
bridge, proverb, work = sys.argv[1], sys.argv[2], pathlib.Path(sys.argv[3]).resolve()
START = """use rust::Rust;
use rust::wordbook::{Book, Local, Shelf, Span};
use std::lifetime::{Alive, Lifetime, Ref, RefMut};
use std::ops::abort;
use std::perm::{Abort, Globals, Heap};
use std::thread::{Deadlock, Spawn};

fn unused<k: Lifetime>(b: Ref<k, Book>, s: Span) needs(&Alive<k>) { if s.start == 7 { let _ = b; } }
"""
MAIN = "fn main() -> u32 needs(Abort, Heap, Globals, Spawn, Deadlock) {\n%s\n    0\n}\n"
CASES = {
    # name: (code before main, main, what has to be said, or None if it runs)
    "nothing-wrong": ("", """    let mut b = Book::new();
    let _ = b.add("a");
    if b.must_count("a") != 1 { abort() }""", None),
    "changed-while-lent": ("", """    let mut b = Book::new();
    using b.lend() as r {
        let mut i = Book::iter(r);
        let _ = b.add("a");
        let _ = i.next();
    }""", "P0307"),
    "iterator-outlives-its-book": ("""fn escape() -> usize needs(&Rust) {
    let b = Book::new();
    let i = using b.lend() as r { Book::iter(r) };
    match i.next() { Some(_) => 1, None => 0 }
}
""", "    let _ = escape();", "error"),
    "used-after-it-was-given-away": ("", """    let mut b = Book::new();
    let c = Book::new();
    b.merge(c);
    if c.len() == 0 { abort() }""", "P0310"),
    "without-the-permission": ("fn quiet(b: &Book) -> usize { b.len() }\n", "    let b = Book::new();\n    let _ = quiet(&b);", "`Abort`"),
    "dropped-without-the-permission": ("fn quiet(b: Book) { let _ = 1u32; }\n", "    quiet(Book::new());", "drop"),
    "built-by-hand": ("fn forge(b: Book) -> Book { let Book { raw, owned: _ } = b; Book { raw, owned: true } }\n",
                      "    let _ = forge(Book::new());", "private"),
    "text-that-rust-would-keep": ("", """    let mut b = Book::new();
    b.mark("a");""", "no method `mark`"),
    "send-in-rust-is-send-here": ("fn sent<T: ?Discard>(x: T) -> T { x }\n", "    let _b = sent(Book::new());", None),
    "one-thread-in-rust-is-one-thread-here": ("fn sent<T: ?Discard>(x: T) -> T { x }\n", """    let l = Local::new();
    if l.get() != 1 { abort() }
    let _l = sent(l);""", "Send"),
    "changed-in-place": ("", """    let mut s = Shelf::new();
    using s.lend_mut() as r {
        let mut b = Shelf::first_mut(r);
        let _ = b.add("a");
    }
    using s.lend() as r {
        let b = Shelf::first(r);
        if b.len() != 1 { abort() }
    }""", None),
    "taken-out-of-a-borrow": ("""fn steal<k: Lifetime>(r: RefMut<k, Shelf>) -> Book needs(&Alive<k>, Abort, Heap, Globals, Spawn, Deadlock) {
    let mut m = Shelf::first_mut(r);
    let p = m.it_mut();
    let old = p.*;
    p.* = Book::new();
    old
}
""", """    let mut s = Shelf::new();
    let b = using s.lend_mut() as r { steal(r) };
    if b.len() != 0 { abort() }""", "it_mut"),
    "a-panic-ends-the-program": ("", """    let b = Book::new();
    let _ = b.must_count("none");""", "panicked"),
    "a-wrong-count": ("", """    let b = Book::new();
    if b.len() == 0 { abort() }""", ""),
}
package = work / "mistakes"
shutil.copytree(here / "words", package, dirs_exist_ok=True, ignore=shutil.ignore_patterns("target"))
manifest = package / "rust/Cargo.toml"
manifest.write_text(manifest.read_text().replace("../../wordbook", str(here / "wordbook")))
wrong = 0
for name, (before, main, says) in CASES.items():
    (package / "src/main.prvb").write_text(START + before + MAIN % main)
    made = subprocess.run([bridge, package], capture_output=True, text=True)
    if made.returncode:
        sys.exit(f"{name}: no bridge\n{made.stderr}")
    env = os.environ | {"LIBRARY_PATH": str(package / "rust/lib")}
    ran = subprocess.run([proverb, "run", package], capture_output=True, text=True, env=env)
    text = ran.stdout + ran.stderr
    right = ran.returncode == 0 if says is None else ran.returncode != 0 and says in text
    wrong += not right
    first = next((l for l in text.splitlines() if "error" in l or "panicked" in l), "")
    print("right" if right else "WRONG", name, ran.returncode, first)
sys.exit(wrong != 0)

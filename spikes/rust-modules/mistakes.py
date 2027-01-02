"""Each mistake has to be refused, by the right compiler and at the right file.

    mistakes.py <directory for the copies>

Run it through the environment that `run.sh` sets up: cargo has to use
`proverb-rustc`. Each entry is a crate, a file of it, a change, and what the
error has to say.
"""

import concurrent.futures
import pathlib
import shutil
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
END = object()

MISTAKES = [
    ("a word is kept after the text's `using` ends", "borrow", "words.prvb", [
        ("    let mut n = 0usize;\n    using", "    let mut n = 0usize;\n    let mut last = None;\n    using"),
        ("Some(_) => { n = n.saturating_add(1); }", "Some(word) => { last = Some(word); }"),
        ("    }\n    n\n}", "    }\n    match last { Some(w) => { n = w.*.len(); } None => {} }\n    n\n}"),
    ], "words.prvb"),
    ("a result with another lifetime than it says", "borrow", "words.prvb", [
        (END, "pub fn other<k: Lifetime, j: Lifetime>(a: Ref<k, [u8]>, b: Ref<j, [u8]>) -> Ref<k, [u8]> { b }\n"),
    ], "words.prvb"),
    ("a call that may read a dead reference", "borrow", "words.prvb", [
        ("Option<Ref<k, [u8]>> needs(&Alive<k>) {\n    let mut parser", "Option<Ref<k, [u8]>> {\n    let mut parser"),
    ], "words.prvb"),
    ("Rust keeps a result longer than the text", "borrow", "lib.rs", [
        ("let word = longest(&text).unwrap();", "let word = longest(&text.clone()).unwrap();"),
    ], "lib.rs"),
    ("a type without the bound of a Rust function", "bounds", "repeats.prvb", [
        ("T: Hash + Eq", "T: Eq"),
    ], "repeats.prvb"),
    ("a type that doesn't implement the crate's trait", "bounds", "repeats.prvb", [
        ("impl Weight for Stone {\n    fn weight(&self) -> u32 { self.grams }\n}\n", ""),
    ], "repeats.prvb"),
    ("Rust calls Proverb with a type without the bound", "bounds", "lib.rs", [
        ("Vec::<u32>::new()", "Vec::<f64>::new()"),
    ], "lib.rs"),
]


def attempt(out, n, mistake):
    what, crate, file, changes, where = mistake
    copy = out / f"{n}-{crate}"
    shutil.rmtree(copy, ignore_errors=True)
    shutil.copytree(HERE / crate, copy, ignore=shutil.ignore_patterns("target", "Cargo.lock"))
    path = copy / "src" / file
    text = path.read_text()
    for old, new in changes:
        if old is END:
            text += new
            continue
        if text.count(old) != 1:
            return what, False, f"the text to change is there {text.count(old)} times"
        text = text.replace(old, new)
    path.write_text(text)
    run = subprocess.run(
        ["cargo", "test", "--no-run", "--target-dir", copy / "target"],
        cwd=copy, capture_output=True, text=True,
    )
    lines = run.stderr.splitlines()
    first = next((i for i, l in enumerate(lines) if l.startswith("error[")), None)
    shown = "\n".join(lines[first:first + 6]) if first is not None else run.stderr
    stem = where.split(".")[0]
    at = [l for l in lines if "-->" in l]
    named = where in at[0] or (where.endswith(".prvb") and f"/{stem}/" in at[0]) if at else False
    return what, run.returncode != 0 and named, shown


def main():
    out = pathlib.Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        found = list(pool.map(lambda m: attempt(out, *m), enumerate(MISTAKES)))
    for what, right, shown in found:
        print(f"{'refused' if right else 'WRONG'}: {what}")
        print("    " + shown.replace("\n", "\n    "))
    sys.exit(not all(right for _, right, _ in found))


main()

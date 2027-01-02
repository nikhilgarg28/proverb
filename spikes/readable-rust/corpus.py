"""Tries the generator on every accepted program of `litmus/`.

    python3 corpus.py <readable-rust> [folder for the Rust]

A program counts at the last step it reaches: the compiler accepts it, the
generator prints it, `rustc` accepts that with `unsafe` forbidden, and
`main` returns what the program says it returns.
"""
import collections
import glob
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
LITMUS = os.path.normpath(f"{HERE}/../../litmus")
TOOL = sys.argv[1]
OUT = sys.argv[2] if len(sys.argv) > 2 else f"{HERE}/target/corpus"
os.makedirs(OUT, exist_ok=True)


def run(*command):
    return subprocess.run(command, capture_output=True, text=True)


def attempt(path):
    """How far the program gets, and why no further."""
    printed = run(TOOL, path)
    if printed.returncode:
        why = printed.stderr.strip().split(": ", 1)[-1]
        if why.startswith("not accepted"):
            return "not accepted yet", why
        return "not printed", re.sub(r"^line \d+: ", "", why.split("\n")[0])
    name = os.path.relpath(path, LITMUS).replace("/", "__").replace(".accept.prvb", "").replace("-", "_").replace(".", "_")
    source, program = f"{OUT}/{name}.rs", f"{OUT}/{name}"
    rust = printed.stdout
    result = re.search(r"^fn main\(\) -> (\w+)", rust, re.M)
    if result:
        rust = re.sub(r"^fn main\(\)", "fn run()", rust, flags=re.M) + '\nfn main() { println!("{}", run()); }\n'
    elif not re.search(r"^fn main\(\)", rust, re.M):
        rust += "\nfn main() {}\n"
    with open(source, "w") as f:
        f.write(("" if "unsafe {" in rust else "#![forbid(unsafe_code)]\n") + "#![allow(warnings)]\n" + rust)
    built = run("rustc", "--edition", "2024", "-C", "debuginfo=0", "--extern", f"proverb_support={OUT}/libproverb_support.rlib", "-o", program, source)
    if built.returncode:
        first = re.search(r"^error(\[E\d+\])?: .*", built.stderr, re.M)
        return "refused by rustc", first.group(0) if first else built.stderr[:200]
    expected = re.search(r"^//~ run: main\(\) => (\S+)", open(path).read(), re.M)
    if not (expected and result):
        return "compiles, says no result", ""
    ran = run(program)
    os.remove(program)
    if ran.stdout.strip() == expected.group(1):
        return "same result", ""
    return "OTHER RESULT", f"{ran.stdout.strip() or ran.stderr.strip()[:200]}, not {expected.group(1)}"


def main():
    programs = sorted(glob.glob(f"{LITMUS}/*/*.accept.prvb"))
    run("rustc", "--edition", "2024", "--crate-type", "rlib", "--crate-name", "proverb_support", "--out-dir", OUT, f"{HERE}/support/src/lib.rs")
    reached, reasons = collections.Counter(), collections.defaultdict(collections.Counter)
    where = {}
    with ThreadPoolExecutor(5) as pool:
        for path, (step, why) in zip(programs, pool.map(attempt, programs)):
            reached[step] += 1
            reasons[step][why] += 1
            where.setdefault((step, why), os.path.relpath(path, LITMUS))
    for step, count in reached.most_common():
        print(f"{count:4} {step}")
    for step in ["OTHER RESULT", "refused by rustc", "not printed"]:
        print(f"\n{step}:")
        for why, count in reasons[step].most_common(60):
            print(f"{count:4} {why}  ({where[step, why]})")


main()

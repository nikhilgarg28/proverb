"""Prints whole packages as Rust and runs them.

    python3 packages.py <readable-rust> <work folder> [<folder with `words` and `crates`>]

The last folder is `spikes/rust-crates` with its bridges generated.
"""
import os, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
TOOL, WORK = (os.path.abspath(a) for a in sys.argv[1:3])
BRIDGED = os.path.abspath(sys.argv[3]) if len(sys.argv) > 3 else None


def run(*command, cwd=None):
    return subprocess.run(command, cwd=cwd, capture_output=True, text=True)


def generate(source, name):
    out = f"{WORK}/{name}"
    shutil.rmtree(f"{out}/src", ignore_errors=True)
    made = run(TOOL, source, out)
    files = [f"{d}/{f}" for d, _, fs in os.walk(out) if "/target" not in d for f in fs if f.endswith(".rs")]
    run("rustfmt", "--edition", "2024", *files)
    return out, made.stderr.strip()


def unsafe(out):
    return sum(open(f"{d}/{f}").read().count("unsafe") for d, _, fs in os.walk(out) if "/src" in d and "/target" not in d for f in fs if f.endswith(".rs"))


def tests(source, name, expect, extra=None, binary=None):
    """`expect` is the number of tests, or the program's exit code."""
    out, said = generate(source, name)
    if said:
        return f"{name}: FAILED to print: {said}"
    if extra:
        os.makedirs(f"{out}/{extra[1]}/tests", exist_ok=True)
        shutil.copy(f"{HERE}/{extra[0]}", f"{out}/{extra[1]}/tests/")
    if binary:
        got = run("cargo", "run", "-q", cwd=out)
        ok, what = got.returncode == expect, f"exits with {got.returncode}"
    else:
        got = run("cargo", "test", "-q", cwd=out)
        passed = sum(int(n) for n in re.findall(r"ok\. (\d+) passed", got.stdout))
        ok, what = got.returncode == 0 and passed == expect, f"{passed} tests pass"
    tail = "" if ok else "\n" + "\n".join((got.stdout + got.stderr).splitlines()[-25:])
    return f"{name}: {'right' if ok else 'WRONG'}, {what}, `unsafe` {unsafe(out)} times{tail}"


def leveldb():
    """The files of spikes/leveldb-migration that call no C++."""
    copy = f"{WORK}/leveldb-source"
    shutil.copytree(f"{REPO}/spikes/leveldb-migration/leveldb", copy, dirs_exist_ok=True)
    text = open(f"{copy}/leveldb.prvb").read()
    for module in ("filter_block", "write_batch", "log_writer"):
        assert f"pub mod {module};" in text
        text = text.replace(f"    pub mod {module};\n", "")
    open(f"{copy}/leveldb.prvb", "w").write(text)
    return tests(copy, "leveldb", 5, ("tests/leveldb.rs", "leveldb"))


def floats():
    """One file: `to_bits` is not `as`."""
    rust = run(TOOL, f"{HERE}/tests/floats.prvb").stdout.replace("fn main()", "fn run()")
    open(f"{WORK}/floats.rs", "w").write(rust + "\nfn main() { std::process::exit(run() as i32) }\n")
    made = run("rustc", "-A", "warnings", "-o", f"{WORK}/floats", f"{WORK}/floats.rs")
    code = run(f"{WORK}/floats").returncode if made.returncode == 0 else made.stderr
    return f"floats: {'right' if code == 7 else 'WRONG'}, exits with {code}"


jobs = [
    floats,
    lambda: tests(f"{REPO}/examples/code-organization", "code-organization", 2),
    lambda: tests(f"{REPO}/examples/iterators", "iterators", 12),
    lambda: tests(f"{HERE}/tests/packages/app", "app", 13, binary=True),
    leveldb,
]
if BRIDGED:
    jobs += [lambda: tests(f"{BRIDGED}/words", "words", 0, binary=True), lambda: tests(f"{BRIDGED}/crates", "crates", 0, binary=True)]
os.makedirs(WORK, exist_ok=True)
with ThreadPoolExecutor(3) as pool:
    results = list(pool.map(lambda job: job(), jobs))
print("\n".join(results))
sys.exit(any(": right" not in r for r in results))

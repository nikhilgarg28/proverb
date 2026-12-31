"""Changes to `waits` that have to be noticed.

    waits.py <rust-bridge> <proverb> <folder to work in>
"""
import os, pathlib, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

here = pathlib.Path(__file__).parent.resolve()
bridge, proverb, work = sys.argv[1], sys.argv[2], pathlib.Path(sys.argv[3]).resolve()
MAIN, SHIM = "src/main.prvb", "rust/shim/src/lib.rs"
CASES = {
    # name: (file, text, what stands there instead, what has to be said, or None if it runs)
    "nothing-wrong": (MAIN, "", "", None),
    "other-sum": (MAIN, "4950", "4951", "explicit abort"),
    "no-right-to-wait": (MAIN, "fn main() -> u32", "fn quiet(c: &Client) -> bool needs(&Rust) { c.boxed(\"x\") }\n\nfn main() -> u32", "Suspend"),
}


def run(name):
    file, old, new, says = CASES[name]
    package = work / name / "waits"
    shutil.rmtree(work / name, ignore_errors=True)
    shutil.copytree(here / "waits", package, ignore=shutil.ignore_patterns("target", "shim", "lib"))
    for more in ["pages", "needs"]:
        shutil.copytree(here / more, work / name / more, ignore=shutil.ignore_patterns("target"))
    text = (package / file).read_text()
    assert old in text, name
    text = text.replace(old, new, 1)
    if "&Rust)" in new:
        text = text.replace("use rust::{", "use rust::{Rust, ", 1)
    (package / file).write_text(text)
    ran = subprocess.run([bridge, package], capture_output=True, text=True)
    if ran.returncode == 0:
        env = os.environ | {"LIBRARY_PATH": str(package / "rust/lib")}
        ran = subprocess.run([proverb, "run", package], capture_output=True, text=True, env=env, timeout=100, cwd=package)
    said = ran.stdout + ran.stderr
    (work / name / "said.txt").write_text(f"{said}\nexit {ran.returncode}")
    ok = ran.returncode == 0 if says is None else ran.returncode != 0 and says in said
    return ok, f"{'ok   ' if ok else 'WRONG'} {name}: exit {ran.returncode}"


with ThreadPoolExecutor(2) as pool:
    done = list(pool.map(run, CASES))
print("\n".join(line for _, line in done))
sys.exit(not all(ok for ok, _ in done))

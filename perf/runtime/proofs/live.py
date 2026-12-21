"""Time a real edit, an unchanged request and a fresh Proverb test session."""
import argparse
import csv
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time


def request(proc, revision):
    proc.stdin.write("run\n")
    proc.stdin.flush()
    passed = 0
    for line in proc.stdout:
        event = json.loads(line)
        if event["event"] == "summary":
            passed += event["passed"]
        if event["event"] == "revision-complete":
            if event["revision"] != revision or not event["success"] or passed != 1:
                raise RuntimeError(event)
            return event["stages"]
    raise RuntimeError("session ended before completing the revision")


def run(driver, root, verify):
    (root / "Proverb.toml").write_text('[package]\nname = "client"\n')
    src = root / "src"
    src.mkdir()
    path = src / "lib.prvb"
    cmd = [driver, "test", "--session", "--timings"]
    if verify:
        cmd.append("--verify-incremental")
    start = time.perf_counter()
    with subprocess.Popen(cmd, cwd=root, text=True, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as proc:
        for revision, (state, value) in enumerate([("first", 7), ("edit", 9), ("repeat", 9)], 1):
            path.write_text(f"""
fn read(a: &[u32; 32], i: usize) -> u32 {{
    if i < 29 {{ a[i + 3] }} else {{ {value} }}
}}
#[test] fn edge() needs(Abort) {{
    let a = [1u32; 32];
    assert(read(&a, 28) == 1);
    assert(read(&a, 29) == {value});
}}
""")
            if revision > 1:
                start = time.perf_counter()
            stages = request(proc, revision)
            wall = (time.perf_counter() - start) * 1000
            totals = [sum(s["ms"] for s in stages if s["stage"] == key)
                      for key in ["std-prefix", "std-load", "chapter13-check", "test-children"]]
            yield [state, wall, *totals]
        proc.stdin.close()
        if proc.wait():
            raise RuntimeError("session exited unsuccessfully")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--rounds", type=int, default=7)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error("need a positive round count")
    rows = csv.writer(sys.stdout, lineterminator="\n")
    rows.writerow(["round", "compiler", "request", "wall_ms", "prefix_ms", "load_ms",
                   "check_ms", "children_ms"])
    drivers = [("before", args.before.resolve()), ("after", args.after.resolve())]
    for i in range(args.rounds + 1):
        for name, driver in drivers[::-1 if i % 2 else 1]:
            with tempfile.TemporaryDirectory() as tmp:
                for record in run(driver, Path(tmp), args.verify):
                    if i:
                        rows.writerow([i, name, *record])


if __name__ == "__main__":
    main()

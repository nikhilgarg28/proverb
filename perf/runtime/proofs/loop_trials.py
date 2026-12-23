"""Reproduce the exploratory loop metadata trials outside the production driver."""
import argparse
import csv
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from broad import cases
from compare import HERE, SUITE, measure
from ranges import check
from streaming import SCREEN

CALLS = dict(edges=1500, lookup=32, peaks=680, smooth=3000)


def adapter(root):
    # Use the exact dependencies of the locked compiler, including libloading.
    artifacts = subprocess.check_output(
        ["cargo", "build", "--locked", "--release", "-p", "proverb-driver",
         "--message-format=json"], cwd=SUITE.parents[1] / "compiler", text=True)
    exe = root / "compile"
    cmd = ["rustc", "--edition=2024", HERE / "loop_trials.rs", "-o", exe]
    for item in map(json.loads, artifacts.splitlines()):
        if item["reason"] != "compiler-artifact":
            continue
        for path in map(Path, item["filenames"]):
            if path.suffix not in (".rlib", ".so", ".dylib", ".dll"):
                continue
            cmd.append(f"-Ldependency={path.parent}")
            name = item["target"]["name"]
            if name in ("libloading", "proverb_codegen", "proverb_backend_llvm"):
                cmd.extend(["--extern", f"{name}={path}"])
    subprocess.run(cmd, check=True)
    return exe


def variants(name, ir, *, unroll_only=False):
    yield "base", ir
    # Find the implementation called by the entry thunk, independent of its ID.
    entry = ir.split("define i32 @bench(", 1)[1].split("\n}", 1)[0]
    callee, = re.findall(r"call i32 (@pv_f\d+)\(", entry)
    start = ir.index(f"define internal i32 {callee}(")
    end = ir.index("\n}", start)
    body = ir[start:end]
    if name != "lookup":
        first, last = [m.end() for m in re.finditer(r"^  br label %(v\d+)$", body, re.M)
                       if f"\n{m[1]}:" in body[:m.start()]]
        if unroll_only:
            yield "unroll64", (ir[:start+first] + ", !llvm.loop !91" + ir[start+first:] +
                               '\n!91 = distinct !{!91, !92}\n!92 = !{!"llvm.loop.unroll.count", i32 64}\n')
            return
        for key, pos, flag, value in [
            ("gen4", first, "unroll.count", 4), ("gen16", first, "unroll.count", 16),
            ("gen32", first, "unroll.count", 32), ("i1", last, "interleave.count", 1),
            ("u1", last, "unroll.disable", None), ("u4", last, "unroll.count", 4),
            ("w8", last, "vectorize.width", 8),
        ]:
            arg = f", i32 {value}" if value else ""
            nodes = '\n!91 = distinct !{!91, !92}\n!92 = !{!"llvm.loop.' + flag + '"' + arg + '}\n'
            yield key, ir[:start+pos] + ", !llvm.loop !91" + ir[start+pos:] + nodes
    if name != "smooth":
        mark = ", !unpredictable !91"
        pos = list(re.finditer(r"  br i1 .+", body))[-1].end()
        yield "all", ir[:start] + re.sub(r"  br i1 .+", lambda m: m[0] + mark, body) + ir[end:] + "\n!91 = !{}\n"
        yield "cmp", ir[:start+pos] + mark + ir[start+pos:] + "\n!91 = !{}\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    parser.add_argument("--validate-only", action="store_true")
    parser.add_argument("--cpu", default="0")
    args = parser.parse_args()
    if not os.environ.get("PROVERB_LLVM_LIBRARY"):
        parser.error("select PROVERB_LLVM_LIBRARY")
    writer = csv.writer(sys.stdout, lineterminator="\n")
    if not args.validate_only:
        writer.writerow(["target_case", "n", "build", "calls", "checksum", "median_ns",
                         "ratio_to_base", "wins", *(f"r{i}_seconds" for i in range(1, 8))])
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        compile_ir = adapter(root)
        raw = root / "input.ll"
        for name, count in CALLS.items():
            src = SUITE / "broad" / (name + ".prvb")
            subprocess.run([args.driver, "build", src, "--backend=llvm", "--profile=dev",
                            "--emit=llvm-ir", "-o", raw], check=True, stdout=sys.stderr)
            checks, jobs = cases(name, SCREEN[name])
            for target in ("native", "x86-64"):
                bins = {}
                for tag, trial in variants(name, raw.read_text()):
                    obj = root / "trial.o"
                    ll = root / "trial.ll"
                    ll.write_text(trial)
                    subprocess.run([compile_ir, ll, target, obj], check=True)
                    bins[tag] = root / tag
                    subprocess.run(["cc", "-O3", SUITE / "harness.c", obj, "-o", bins[tag]], check=True)
                    check(bins[tag], checks)
                for n, answers in jobs:
                    for exe in bins.values():
                        check(exe, [(n-i, a) for i, a in enumerate(answers)])
                    if not args.validate_only:
                        measure(args.cpu, target + "-" + name, bins, n, answers, count, 7, writer)


if __name__ == "__main__":
    main()

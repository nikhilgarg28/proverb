#!/usr/bin/env python3
"""Compare two LLVM drivers at both target settings with the same shuffled harness."""
import argparse
import hashlib
import json
import os
import statistics
from pathlib import Path

from compare_backends import measure
from run import BUILD, HERE, command


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--program", action="append")
    args = parser.parse_args()
    drivers = {"before": args.before.resolve(), "after": args.after.resolve()}
    workloads = {p["id"]: p for p in json.loads((HERE / "suite.json").read_text())["programs"]}
    out = BUILD / "release-pairs"
    out.mkdir(parents=True, exist_ok=True)
    cc = os.environ.get("CC", "cc")
    command([cc, "-O3", "-c", HERE / "harness.c", "-o", out / "harness.o"])
    jobs = {}
    rustc = os.environ.get("RUSTC", "rustc")
    for name in args.program or workloads:
        workload = workloads[name]
        source = HERE / name / "optimized.prvb"
        for target in ("x86-64", "native"):
            for label, driver in {**drivers, "rust": None, "c": None}.items():
                key = f"{name}-{target}-{label}"
                exe = out / key
                obj = exe.with_suffix(".o")
                if label == "c":
                    command([cc, "-O3", "-std=c11", "-fPIC", f"-march={target}",
                             "-c", source.with_suffix(".c"), "-o", obj])
                elif label == "rust":
                    obj = exe.with_suffix(".a")
                    command([rustc, "--edition=2024", "--crate-type=staticlib", "-Copt-level=3",
                             f"-Ctarget-cpu={target}", "-Cpanic=abort", "-Ccodegen-units=1",
                             "-Crelocation-model=pic", "-Coverflow-checks=off",
                             source.with_suffix(".rs"), "-o", obj])
                else:
                    command([driver, "build", source, "--chapter13", "--profile", "release",
                             "--backend", "llvm", "--target-cpu", target,
                             "--emit=obj", "-o", obj], timeout=600)
                command([cc, out / "harness.o", obj, "-o", exe, "-lpthread", "-ldl", "-lm"])
                for n, want in workload["checks"]:
                    if int(command([exe, "--one", n]).stdout) != want:
                        raise ValueError((key, n))
                jobs[key] = {
                    "argv": ["taskset", "-c", args.cpu, str(exe), 4,
                             workload["input"], *workload["expected"]],
                    "ns": [],
                    "exe_text_bytes": int(command(["size", exe]).stdout.splitlines()[1].split()[0]),
                    "object": hashlib.sha256(obj.read_bytes()).hexdigest(),
                }
    measure(jobs)
    for name, job in jobs.items():
        print(name, round(statistics.median(job["ns"]), 2), job["exe_text_bytes"])
        del job["argv"]
    with args.output.open("x") as f:
        json.dump({"drivers": {k: hashlib.sha256(p.read_bytes()).hexdigest()
                               for k, p in drivers.items()}, "cpu": args.cpu,
                   "rustc": command([rustc, "--version"]).stdout.strip(),
                   "cc": command([cc, "--version"]).stdout.splitlines()[0], "jobs": jobs}, f, indent=2)
        f.write("\n")


if __name__ == "__main__":
    main()

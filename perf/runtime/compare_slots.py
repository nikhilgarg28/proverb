#!/usr/bin/env python3
"""Compare staged construction with the corresponding ordinary release kernels."""
import argparse
import hashlib
import json
import os
import statistics
from pathlib import Path
from compare_backends import measure
from run import BUILD, HERE, command


SOURCES = {
    "dot": [("arrays", "dot/optimized"), ("locals", "candidates/dot-tiled"),
            ("slots", "candidates/dot-slots"), ("partial", "candidates/dot-partial")],
    "matmul": [("pairs", "matmul/pairs"), ("partial", "candidates/matmul-partial"),
               ("array", "candidates/matmul-array")],
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proverb", type=Path)
    parser.add_argument("--workload", choices=SOURCES, default="dot")
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    compiler = args.proverb.resolve()
    workload = next(p for p in json.loads((HERE / "suite.json").read_text())["programs"]
                    if p["id"] == args.workload)
    out = BUILD / "slot-pairs" / args.workload
    out.mkdir(parents=True, exist_ok=True)
    cc = os.environ.get("CC", "cc")
    command([cc, "-O3", "-c", HERE / "harness.c", "-o", out / "harness.o"])
    jobs = {}
    for label, source in SOURCES[args.workload]:
        for cpu in ("native", "x86-64"):
            name = f"{label}-{cpu}"
            exe = out / name
            obj = exe.with_suffix(".o")
            command([compiler, "build", HERE / (source + ".prvb"), "--chapter13",
                     "--backend", "llvm", "--profile", "release", "--target-cpu", cpu,
                     "--emit=obj", "-o", obj], timeout=600)
            command([cc, out / "harness.o", obj, "-o", exe])
            for n, want in workload["checks"]:
                if int(command([exe, "--one", n]).stdout) != want:
                    raise ValueError((name, n))
            jobs[name] = {"argv": ["taskset", "-c", args.cpu, str(exe), 4, workload["input"],
                                   *workload["expected"]], "ns": [],
                          "sha256": hashlib.sha256(obj.read_bytes()).hexdigest(),
                          "text_bytes": int(command(["size", obj]).stdout.splitlines()[1].split()[0])}
    measure(jobs)
    for label, job in jobs.items():
        print(label, round(statistics.median(job["ns"]), 2), job["text_bytes"], job["sha256"][:12])
        del job["argv"]
    with args.output.open("x") as f:
        json.dump({"workload": args.workload, "driver": hashlib.sha256(compiler.read_bytes()).hexdigest(),
                   "cpu": args.cpu, "jobs": jobs}, f, indent=2)
        f.write("\n")


if __name__ == "__main__":
    main()

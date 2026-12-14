#!/usr/bin/env python3
"""Paired compilation and runtime check for two builds of the Chapter 13 driver."""
import argparse
import hashlib
import json
import math
import os
import random
import statistics
from pathlib import Path
from run import HERE, BUILD, command


def measure(jobs):
    rng = random.Random(221)
    for job in jobs.values():
        argv = job["argv"]
        while (seconds := json.loads(command(argv).stdout)["seconds"]) < .05:
            argv[4] = 4 * math.ceil(argv[4] * min(16, .05 / max(1e-9, seconds)) / 4)
    for _ in range(9):
        order = list(jobs.values())
        rng.shuffle(order)
        for job in order:
            result = json.loads(command(job["argv"]).stdout)
            job["ns"].append(result["seconds"] * 1e9 / result["calls"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    compilers = {"before": args.before.resolve(), "after": args.after.resolve()}
    suite = json.loads((HERE / "suite.json").read_text())
    programs = {p["id"]: p for p in suite["programs"]}
    out = BUILD / "paired"
    out.mkdir(parents=True, exist_ok=True)
    cc = os.environ.get("CC", "cc")
    command([cc, "-O3", "-c", HERE / "harness.c", "-o", out / "harness.o"])
    jobs = {}
    for backend, cases in {
        "cranelift": ["fibonacci/idiomatic", "ackermann/idiomatic", "collatz/idiomatic",
                      "collatz/optimized", "dot/idiomatic", "fnv1a/optimized"],
        "llvm": ["collatz/optimized", "sieve/optimized", "dot/idiomatic"],
    }.items():
        for case in cases:
            print("Building", backend, case, flush=True)
            workload = programs[case.split("/")[0]]
            # Balance order, warm file caches and exclude the first pair.
            order = list(compilers)
            for iteration in range(7 if backend == "cranelift" else 5):
                order.reverse()
                for label in order:
                    name = f"{backend}-{case.replace('/', '-')}-{label}"
                    job = jobs.setdefault(name, {"compile_ms": [], "backend_ms": [], "ns": []})
                    exe = out / name
                    obj = exe.with_suffix(".o")
                    timing = exe.with_suffix(".json")
                    command([compilers[label], "build", HERE / (case + ".prvb"), "--chapter13",
                             "--backend", backend, "--profile", "dev" if backend == "cranelift" else "release",
                             "--emit=obj", "--timings-json", timing, "-o", obj], timeout=600)
                    if iteration:
                        data = json.loads(timing.read_text())
                        job["compile_ms"].append(data["total_ms"])
                        job["backend_ms"].append(sum(s["ms"] for s in data["stages"]
                                                     if s["stage"].startswith(("codegen-", "llvm-"))))
            for label in order:
                name = f"{backend}-{case.replace('/', '-')}-{label}"
                exe = out / name
                obj = exe.with_suffix(".o")
                command([cc, out / "harness.o", obj, "-o", exe])
                for n, want in workload["checks"]:
                    if int(command([exe, "--one", n]).stdout) != want:
                        raise ValueError((name, n))
                jobs[name]["argv"] = ["taskset", "-c", args.cpu, str(exe), 4,
                                      workload["input"], *workload["expected"]]
                jobs[name]["text_bytes"] = int(command(["size", obj]).stdout.splitlines()[1].split()[0])
    measure(jobs)
    for name, job in jobs.items():
        print(name, *(round(statistics.median(job[k]), 3) for k in ("compile_ms", "backend_ms", "ns")))
    with args.output.open("x") as f:
        json.dump({"sha256": {k: hashlib.sha256(p.read_bytes()).hexdigest()
                             for k, p in compilers.items()}, "jobs": jobs}, f, indent=2)
        f.write("\n")


if __name__ == "__main__":
    main()

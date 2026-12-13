#!/usr/bin/env python3
"""Check the cost of an empty slot repeat separately from the dot kernel."""
import argparse
import hashlib
import json
import os
import statistics
from pathlib import Path

from compare_backends import measure
from run import BUILD, HERE, command


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--before", required=True, type=Path)
    parser.add_argument("--after", required=True, type=Path)
    parser.add_argument("--cpu", required=True, type=int)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    drivers = {"before": args.before.resolve(), "after": args.after.resolve()}
    out = BUILD / "slot-array"
    out.mkdir(parents=True, exist_ok=True)
    cc = os.environ.get("CC", "cc")
    command([cc, "-O3", "-Dbench=probe", "-c", HERE / "harness.c", "-o", out / "harness.o"])
    jobs = {}
    n = 123456789
    for label, driver in drivers.items():
        for backend in ("llvm", "cranelift"):
            for source in ("zero-array", "slot-array"):
                key = f"{label}-{backend}-{source}"
                exe = out / key
                obj = exe.with_suffix(".o")
                command([driver, "build", HERE / "candidates" / (source + ".prvb"),
                         "--chapter13", "--profile", "release", "--backend", backend,
                         "--emit=obj", "-o", obj], timeout=600)
                command([cc, out / "harness.o", obj, "-o", exe])
                for v in [0, 1, 2**32 - 1]:
                    if int(command([exe, "--one", v]).stdout) != v:
                        raise ValueError((key, v))
                jobs[key] = {"argv": ["taskset", "-c", args.cpu, str(exe), 4,
                                      n, n, n-1, n-2, n-3],
                             "ns": [], "sha256": digest(obj)}
    measure(jobs)
    for key, job in jobs.items():
        print(key, round(statistics.median(job["ns"]), 2), job["sha256"][:12])
        del job["argv"]
    with args.output.open("x") as f:
        json.dump({"drivers": {label: digest(path) for label, path in drivers.items()},
                   "cpu": args.cpu, "jobs": jobs}, f, indent=2)
        f.write("\n")


if __name__ == "__main__":
    main()

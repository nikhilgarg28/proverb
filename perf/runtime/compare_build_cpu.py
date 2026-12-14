#!/usr/bin/env python3
"""Balance compiler order and report CPU cost with both sysroots warm."""
import argparse
import hashlib
import json
import resource
import statistics
import subprocess
from pathlib import Path

from run import BUILD, HERE


def child_ms():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return (usage.ru_utime + usage.ru_stime) * 1000


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--before", type=Path, required=True)
    parser.add_argument("--after", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    drivers = {"before": args.before.resolve(), "after": args.after.resolve()}
    out = BUILD / "build-cpu"
    out.mkdir(parents=True, exist_ok=True)
    timing = out / "timing.json"
    jobs = {}
    for backend, profile, case in [("llvm", "release", "dot/optimized"),
                                   ("cranelift", "dev", "fibonacci/idiomatic")]:
        for i in range(5):
            for label in list(drivers)[::1 if i % 2 else -1]:
                argv = [drivers[label], "build", HERE / (case + ".prvb"),
                        "--backend", backend, "--profile", profile, "--chapter13",
                        "--emit=obj", "--timings-json", timing, "-o", out / "output.o"]
                start = child_ms()
                subprocess.run(argv, check=True, stdout=subprocess.DEVNULL, timeout=600)
                cpu = child_ms() - start
                if not i:
                    continue
                d = json.loads(timing.read_text())
                job = jobs.setdefault(f"{case}-{label}", {
                    "cpu_ms": [], "wall_ms": [], "backend_wall_ms": []})
                job["cpu_ms"].append(cpu)
                job["wall_ms"].append(d["total_ms"])
                job["backend_wall_ms"].append(sum(s["ms"] for s in d["stages"]
                    if s["stage"].startswith(("codegen-", "llvm-"))))
    for name, job in jobs.items():
        print(name, {k: round(statistics.median(v), 2) for k, v in job.items()})
    with args.output.open("x") as f:
        json.dump({"drivers": {k: hashlib.sha256(v.read_bytes()).hexdigest()
                               for k, v in drivers.items()}, "runs": jobs}, f, indent=2)
        f.write("\n")


if __name__ == "__main__":
    main()

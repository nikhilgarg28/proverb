#!/usr/bin/env python3
"""Screen alternative sources independently of the fixed language comparison."""
import argparse
import hashlib
import json
import os
import statistics
from pathlib import Path
from compare_backends import measure
from run import BUILD, HERE, command, reference


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proverb", type=Path, required=True)
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    out = BUILD / "screen"
    out.mkdir(parents=True, exist_ok=True)
    cc = os.environ.get("CC", "cc")
    command([cc, "-O3", "-c", HERE / "harness.c", "-o", out / "harness.o"])
    suite = json.loads((HERE / "suite.json").read_text())
    programs = {p["id"]: p for p in suite["programs"]}
    jobs = {}
    for algorithm, variants in {
        "fibonacci": ["fib2"],
        "ackermann": ["ack2", "ackfixed"],
        "fnv1a": ["range", "concrete", "generic", "proved"],
        "dot": ["borrowed", "owned", "guarded"],
    }.items():
        workload = programs[algorithm]
        for variant in ["idiomatic", *variants]:
            src = HERE / (algorithm if variant == "idiomatic" else "experiments") / (variant + ".prvb")
            for profile in ("release", "dev"):
                name = f"{algorithm}-{variant}-{profile}"
                print("Building", name, flush=True)
                exe = out / name
                obj = exe.with_suffix(".o")
                command([args.proverb, "build", src, "--chapter13", "--profile", profile,
                         "--backend", "llvm" if profile == "release" else "cranelift",
                         "--emit=obj", "-o", obj], timeout=120)
                command([cc, out / "harness.o", obj, "-o", exe])
                for n, want in workload["checks"]:
                    if int(command([exe, "--one", n]).stdout) != want:
                        raise ValueError((name, n))
                sizes = [workload["input"]]
                if algorithm == "fnv1a":
                    sizes.extend([256, 4096])
                for n in sizes:
                    expected = [reference(algorithm, n - i) for i in range(4)]
                    jobs[f"{name}-{n}"] = {
                        "argv": ["taskset", "-c", args.cpu, str(exe), 4, n, *expected],
                        "text_bytes": int(command(["size", obj]).stdout.splitlines()[1].split()[0]),
                        "sha256": hashlib.sha256(obj.read_bytes()).hexdigest(),
                        "ns": [],
                    }
    measure(jobs)
    with args.output.open("x") as f:
        json.dump(jobs, f, indent=2)
        f.write("\n")
    for name, job in jobs.items():
        print(name, job["text_bytes"], round(statistics.median(job["ns"]), 2))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Recheck address sensitivity and alternative sieve and search kernels."""
import argparse
import json
import os
import statistics
from pathlib import Path
from compare_backends import measure
from run import HERE, BUILD, command


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proverb", type=Path, required=True)
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--layout", action="store_true",
                        help="relink the objects from compare_backends.py instead of screening sources")
    args = parser.parse_args()
    cc = os.environ.get("CC", "cc")
    out = BUILD / "controls"
    out.mkdir(parents=True, exist_ok=True)
    command([cc, "-O3", "-c", HERE / "harness.c", "-o", out / "harness.o"])
    suite = json.loads((HERE / "suite.json").read_text())
    programs = {p["id"]: p for p in suite["programs"]}
    jobs = {}

    def link(name, algorithm, *objects):
        exe = out / name
        command([cc, out / "harness.o", *objects, "-o", exe])
        workload = programs[algorithm]
        for n, want in workload["checks"]:
            if int(command([exe, "--one", n]).stdout) != want:
                raise ValueError((name, n))
        sym = next(line.split()[0] for line in command(["nm", exe]).stdout.splitlines()
                   if line.endswith(" bench"))
        jobs[name] = {"bench": sym, "ns": [], "argv": [
            "taskset", "-c", args.cpu, str(exe), 4, workload["input"], *workload["expected"]
        ]}

    if args.layout:
        for label in ("before", "after"):
            obj = BUILD / "paired" / f"llvm-sieve-optimized-{label}.o"
            for n in range(0, 128, 16):
                pad = out / "pad.o"
                command([cc, "-c", "-x", "assembler", "-", "-o", pad],
                        input=f'.text\n.fill {n},1,0x90\n.section .note.GNU-stack,"",@progbits\n')
                link(f"{label}-{n}", "sieve", pad, obj)
    else:
        for algorithm, variants in {"binarysearch": ["select", "fixed"], "sieve": ["bytes"]}.items():
            for variant in ["optimized", *variants]:
                name = f"{algorithm}-{variant}"
                src = HERE / (algorithm if variant == "optimized" else "experiments") / (variant + ".prvb")
                obj = out / (name + ".o")
                command([args.proverb, "build", src, "--chapter13", "--profile", "release",
                         "--backend", "llvm", "--emit=obj", "-o", obj])
                link(name, algorithm, obj)
                jobs[name]["cmov"] = command(["objdump", "-d", obj]).stdout.count("cmov")
    measure(jobs)
    with args.output.open("x") as f:
        json.dump(jobs, f, indent=2)
        f.write("\n")
    for name, job in jobs.items():
        print(name, job["bench"], round(statistics.median(job["ns"]), 2))


if __name__ == "__main__":
    main()

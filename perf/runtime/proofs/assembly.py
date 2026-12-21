"""Inspect linked kernels and compare the release compiler with matched controls."""
import argparse
import csv
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from compare import HERE, SUITE, measure
from opportunities import build
from ranges import check


def oracle(name, n):
    if name == "tiling":
        if n > 40:
            return 2**32 - 1
        # Choose positions for the long pieces among all the pieces.
        return sum(math.comb(n - 2 * k, k) for k in range(n // 3 + 1))
    if name == "stride":
        return 1 + (32767 - (n >> 24)) // (1 + n % 256)
    if n > 32768:
        return 2**32 - 1
    if name == "sweep":
        return len({i for step in range(101, n + 1) for i in range(step, 32768, step)})
    if name == "sieve":
        return sum(all(i % j for j in range(2, math.isqrt(i) + 1)) for i in range(2, n + 1))
    raise ValueError(name)


def inspect(exe, dest):
    # Only the entry and the known out-of-line kernel helpers, never the
    # harness or the linked Rust standard library. Names vary with rustc.
    symbols = subprocess.check_output(["nm", "-S", "--defined-only", exe], text=True)
    code = []
    size = 0
    for line in symbols.splitlines():
        fields = line.split()
        if len(fields) != 4 or fields[2] not in ("t", "T"):
            continue
        sym = fields[3]
        if not re.fullmatch(r"bench|pv_f\d+(?:\.step)?|(?:.*(?:idiomatic|tiling|expanded)\d+)?(?:fib|ack|ways|sort)(?:\..*)?", sym):
            continue
        size += int(fields[1], 16)
        out = subprocess.check_output(["objdump", "-d", "-M", "intel", "--no-show-raw-insn",
                                       f"--disassemble={sym}", exe], text=True)
        code.append(out[out.index(f"<{sym}>:"):].split("\n\n")[0])
    text = "\n\n".join(code) + "\n"
    if "<bench>:" not in text:
        raise ValueError(f"missing entry in {exe}")
    if dest:
        dest.write_text(text)
    return (size, *(len(re.findall(r"^\s*[0-9a-f]+:\s+" + op + r"\b", text, re.M))
                    for op in ("call", "div", r"v\w*scatter\w*")))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("driver", type=Path)
    p.add_argument("--before", type=Path)
    p.add_argument("--target", choices=["native", "x86-64"], default="native")
    p.add_argument("--suite-build", type=Path, help="validated run.py directory for this driver and target")
    p.add_argument("--assembly-dir", type=Path)
    p.add_argument("--cpu", default="0")
    p.add_argument("--rounds", type=int, default=11)
    p.add_argument("--validate-only", action="store_true")
    args = p.parse_args()
    if args.rounds < 1 or not os.environ.get("PROVERB_LLVM_LIBRARY"):
        p.error("select PROVERB_LLVM_LIBRARY and a positive round count")
    dest = args.assembly_dir
    if dest:
        dest.mkdir(exist_ok=True, parents=True)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    if not args.validate_only:
        writer.writerow(["target", "symbol_bytes", "callsites", "div", "scatter", "case", "n",
                         "build", "calls", "checksum", "median_ns", "ratio_to_proverb", "wins",
                         *(f"r{i}_seconds" for i in range(1, args.rounds + 1))])

    def run(name, bins, checks, jobs):
        meta = {}
        for key, exe in bins.items():
            check(exe, checks)
            if dest or not args.validate_only:
                path = dest / f"{args.target}-{name}-{key}.s" if dest else None
                meta[key] = (args.target, *inspect(exe, path))
        for n, calls, answers in jobs:
            for exe in bins.values():
                check(exe, [(n - j, a) for j, a in enumerate(answers)])
            if not args.validate_only:
                measure(args.cpu, name, bins, n, answers, calls, args.rounds, writer, metadata=meta)
                sys.stdout.flush()
        if args.validate_only:
            print(f"Validated {name} ({len(bins)} binaries)")

    def inputs(name, jobs):
        return [(n, calls, [oracle(name, n - i) for i in range(4)]) for n, calls in jobs]

    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        def compile_case(name, src, key, driver=None):
            exe = root / f"{name}-{key}"
            build(src, exe, args.target, driver)
            return exe

        probes = {
            "tiling": [(39, 8)],
            "stride": [(3, 2000), (15, 4000), (255, 8000)],
            "sweep": [(120, 2400), (500, 400), (4096, 200), (32768, 100)],
        }
        for name, jobs in probes.items():
            src = HERE / f"{name}.prvb"
            bins = {"proverb": compile_case(name, src, "proverb", args.driver),
                    "rust": compile_case(name, src.with_suffix(".rs"), "rust"),
                    "c": compile_case(name, src.with_suffix(".c"), "c")}
            if args.before:
                bins["before"] = compile_case(name, src, "before", args.before)
            bounds = [0, 1, 2, 3, 4, 5, 6, 10, 40, 41, 100, 101, 102, 256, 32769, 2**32 - 1]
            run(name, bins, [(i, oracle(name, i)) for i in bounds], inputs(name, jobs))

        calls = dict(fibonacci=4, ackermann=8, collatz=4, sieve=400, matmul=400,
                     dot=20000, quicksort=4000, binarysearch=1000, fnv1a=400, histogram=4000)
        variants = {"ackermann": ["basecase"], "collatz": ["guard", "pairsteps"],
                    "binarysearch": ["interval"], "sieve": ["advance"]}
        for row in json.loads((SUITE / "suite.json").read_text())["programs"]:
            name = row["id"]
            bins = {}
            if args.suite_build:
                bins = {k: args.suite_build / f"{name}-idiomatic-{suffix}"
                        for k, suffix in [("proverb", "proverb-release"), ("rust", "rust"), ("c", "c")]}
                if args.before and name in ("fibonacci", "sieve"):
                    bins["before"] = compile_case(name, SUITE / name / "idiomatic.prvb", "before", args.before)
            for variant in variants.get(name, []):
                bins[variant] = compile_case(name, HERE / f"{variant}.prvb", variant, args.driver)
                if name == "ackermann":
                    check(bins[variant], [*row["optimized_checks"], (13, 2**32 - 1)])
                if name == "collatz":
                    check(bins[variant], [(100001, 2**32 - 1), (2**32 - 1, 2**32 - 1)])
            if bins:
                jobs = [(row["input"], calls[name], row["expected"])]
                if name == "sieve":
                    jobs.extend(inputs(name, [(1024, 7000), (4096, 2400), (16384, 800)]))
                run(name, bins, row["checks"], jobs)


if __name__ == "__main__":
    main()

"""Compare two drivers on the same input files and explicitly selected LLVM."""
import argparse
import csv
import json
import os
from pathlib import Path
import random
import statistics
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SUITE = HERE.parent


def reference(case, seed):
    total = cursor = 0
    for _ in range(60000 if case == "cursor" else 32768):
        seed = (1664525 * seed + 1013904223) % 2**32
        if case == "cursor":
            total += cursor
            cursor += seed < 2**31
        else:
            num = (seed + 32768) % 65536 - 32768
            den = ((seed >> 16) + 128) % 256 - 128
            if den:
                quotient = abs(num) // abs(den)
                total += -quotient if (num < 0) != (den < 0) else quotient
    return total % 2**32


def build(driver, source, exe, dev):
    options = (["--profile=dev", "--backend=cranelift"] if dev else
               ["--profile=release", "--backend=llvm", "--target-cpu=native"])
    obj = exe.with_suffix(".o")
    subprocess.run([driver, "build", source, *options, "--emit=obj", "-o", obj],
                   check=True, stdout=sys.stderr)
    subprocess.run(["cc", "-O3", SUITE / "harness.c", obj, "-o", exe], check=True)


def measure(cpu, name, bins, n, expected, calls, rounds, writer, *, metadata=None):
    rng = random.Random(328)
    samples = {key: [] for key in bins}
    # A transformed recursion can be orders of magnitude faster. Allow
    # different whole four-input batches, comparing elapsed time per call.
    counts = calls if isinstance(calls, dict) else dict.fromkeys(bins, calls)
    first = next(iter(bins))
    for i in range(rounds + 1):
        for key in rng.sample(list(bins), len(bins)):
            cmd = ["taskset", "-c", cpu, bins[key], str(counts[key]), str(n), *map(str, expected)]
            result = json.loads(subprocess.check_output(cmd))
            if i:
                samples[key].append(result["seconds"])
    for key, times in samples.items():
        count = counts[key]
        ratios = [(x / count) / (y / counts[first]) for x, y in zip(times, samples[first])]
        prefix = metadata[key] if metadata else ()
        writer.writerow([*prefix, name, n, key, count, sum(expected) * (count // 4),
                         round(statistics.median(times) * 1e9 / count, 2),
                         round(statistics.median(ratios), 4), sum(r < 1 for r in ratios), *times])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("before", type=Path)
    p.add_argument("after", type=Path)
    p.add_argument("--cpu", default="0")
    p.add_argument("--rounds", type=int, default=15)
    p.add_argument("--suite", action="store_true", help="also measure dev and validated native sieve binaries")
    args = p.parse_args()
    if not os.environ.get("PROVERB_LLVM_LIBRARY"):
        p.error("set PROVERB_LLVM_LIBRARY for both drivers")
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["case", "n", "build", "calls", "checksum", "median_ns", "ratio", "wins",
                     *(f"r{i}_seconds" for i in range(1, args.rounds + 1))])
    programs = {p["id"]: p for p in json.loads((SUITE / "suite.json").read_text())["programs"]}
    cases = {"cursor": 1200, "div": 1000}
    if args.suite:
        cases.update(matmul=200, dot=4000, fnv1a=100, histogram=600)
    with tempfile.TemporaryDirectory() as tmp:
        for case, calls in cases.items():
            dev = case in programs
            if dev:
                row = programs[case]
                n, expected = row["input"], row["expected"]
                source = SUITE / case / "optimized.prvb"
            else:
                n = 123456789
                expected = [reference(case, n - j) for j in range(4)]
                source = HERE / f"{case}.prvb"
            bins = {}
            for key, driver in [("before", args.before), ("after", args.after)]:
                bins[key] = Path(tmp) / key
                build(driver.resolve(), source, bins[key], dev)
            measure(args.cpu, case, bins, n, expected, calls, args.rounds, writer)
    if args.suite:
        bins = {f"{v}-{c}": SUITE / "build" / f"sieve-{v}-{c}"
                for v in ["odd", "usize"] for c in ["proverb-release", "rust", "c"]}
        for n in [8192, 16384, 32768]:
            expected = [sum(all(i % d for d in range(2, int(i**0.5) + 1))
                            for i in range(2, n - j + 1)) for j in range(4)]
            measure(args.cpu, "sieve", bins, n, expected, 4000 * (32768 // n), args.rounds, writer)


if __name__ == "__main__":
    main()

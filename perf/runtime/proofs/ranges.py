"""Check the range probes, optionally timing them against fresh controls."""
import argparse
import csv
import ctypes
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from compare import HERE, SUITE, build, measure


def reference(case, seed):
    # Flatten the sum over all bins. No narrowing, array or precondition.
    slot = total = 0
    for _ in range(256):
        seed = (1664525 * seed + 1013904223) % 2**32
        total += slot
        if case == "bins":
            total += seed
        slot += seed < 2**31
    return total % 2**32


def check(exe, pairs):
    for n, expected in pairs:
        value = int(subprocess.check_output([exe, "--one", str(n)], timeout=15))
        if value != expected:
            raise ValueError((exe, n, expected, value))


def exhaustive(case, exe, limit):
    """Check every supported prefix against a direct, unbounded calculation."""
    lib = exe.with_suffix(".so")
    subprocess.run(["cc", "-shared", exe.with_suffix(".o"), "-o", lib], check=True)
    bench = ctypes.CDLL(str(lib)).bench
    bench.argtypes = [ctypes.c_uint32]
    bench.restype = ctypes.c_uint32
    total = 0
    for n in range(limit + 1):
        if case == "mark":
            total += n >= 2 and all(n % k for k in range(2, math.isqrt(n) + 1))
        else:
            x = n
            while x > 1:
                x = 3 * x + 1 if x % 2 else x // 2
                total += 1
        actual = bench(n)
        if actual != total:
            raise ValueError((case, n, total, actual))
    print(f"Checked all {limit + 1} inputs for {case}", file=sys.stderr)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("driver", type=Path)
    p.add_argument("--before", type=Path, help="also time the two drivers on identical source")
    p.add_argument("--exhaustive", action="store_true", help="also check all sieve and Collatz prefixes")
    p.add_argument("--cpu", default="0")
    p.add_argument("--rounds", type=int, default=15)
    args = p.parse_args()
    if args.before and not os.environ.get("PROVERB_LLVM_LIBRARY"):
        p.error("select the same PROVERB_LLVM_LIBRARY for both drivers")
    if args.rounds < 1:
        p.error("at least one round is required")
    programs = {row["id"]: row for row in json.loads((SUITE / "suite.json").read_text())["programs"]}
    writer = csv.writer(sys.stdout, lineterminator="\n")
    if args.before:
        writer.writerow(["case", "n", "build", "calls", "checksum", "median_ns", "ratio", "wins",
                         *(f"r{i}_seconds" for i in range(1, args.rounds + 1))])
    with tempfile.TemporaryDirectory() as tmp:
        for case, calls in [("bins", 240000), ("option", 240000), ("mark", 8000), ("prefix", 140)]:
            source = HERE / f"{case}.prvb"
            after = args.driver.resolve()
            if case in ("bins", "option"):
                n = 123456789
                expected = [reference(case, n - i) for i in range(4)]
                checks = [(i, reference(case, i)) for i in [0, 1, 255, 256, 65535, 2**31, 2**32 - 1]]
                controls = {}
                if args.before:
                    controls["before"] = (args.before.resolve(), source)
            else:
                name = "sieve" if case == "mark" else "collatz"
                row = programs[name]
                n, expected = row["input"], row["expected"]
                checks = row["checks"] + row["optimized_checks"] + [(n + 1, 2**32 - 1), (2**32 - 1, 2**32 - 1)]
                variants = ["odd", "usize"] if case == "mark" else ["optimized"]
                controls = {v: (after, SUITE / name / f"{v}.prvb") for v in variants} if args.before else {}
            controls[case] = (after, source)
            bins = {}
            for key, (driver, src) in controls.items():
                exe = Path(tmp) / key
                build(driver, src, exe, False)
                check(exe, [*checks, *((n - i, value) for i, value in enumerate(expected))])
                bins[key] = exe
            if args.exhaustive and case in ("mark", "prefix"):
                exhaustive(case, bins[case], n)
            if args.before:
                measure(args.cpu, case, bins, n, expected, calls, args.rounds, writer)
            else:
                print(f"Validated {case} on {len(checks) + 4} inputs")


if __name__ == "__main__":
    main()

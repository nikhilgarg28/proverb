"""Pair idiomatic Proverb with C and Rust using the runtime suite's built controls."""
import argparse
import csv
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from compare import HERE, SUITE, measure
from ranges import check, reference


def oracle(name, seed):
    if name == "option":
        return reference(name, seed)
    if name == "fill":
        bins = [seed % 256] * 4096
        for _ in range(1024):
            seed = (seed * 1664525 + 1013904223) % 2**32
            bins[seed // 2**20] += 1
        return sum(x % 256 for x in bins)
    slot = total = 0
    n = seed
    for _ in range(60000 if name == "nonnegative" else n % 1024):
        if name == "nonnegative":
            total += slot // 3
        else:
            # slot <= iteration, so taking it modulo the window length is redundant.
            total += (slot * n) ^ slot
        seed = (seed * 1664525 + 1013904223) % 2**32
        slot += seed < 2**31
    return total % 2**32


def build(src, exe, target, driver=None):
    obj = exe.with_suffix(".o")
    if src.suffix == ".prvb":
        cmd = [driver, "build", src, "--profile=release", "--backend=llvm",
               "--target-cpu", target, "--emit=obj"]
    elif src.suffix == ".rs":
        obj = exe.with_suffix(".a")
        cmd = ["rustc", "--edition=2024", "--crate-type=staticlib", "-Copt-level=3",
               f"-Ctarget-cpu={target}", "-Cpanic=abort", "-Ccodegen-units=1",
               "-Crelocation-model=pic", "-Coverflow-checks=off", src]
    else:
        cmd = ["cc", "-std=c11", "-O3", f"-march={target}", "-fPIC", "-Wall",
               "-Wextra", "-Werror", "-c", src]
    subprocess.run([*cmd, "-o", obj], check=True, stdout=sys.stderr)
    subprocess.run(["cc", "-O3", SUITE / "harness.c", obj, "-ldl", "-lpthread",
                    "-lm", "-o", exe], check=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("driver", type=Path)
    p.add_argument("--before", type=Path)
    p.add_argument("--wide-only", type=Path, help="optional driver emitting only the 64-bit slice bound")
    p.add_argument("--target", choices=["native", "x86-64"], default="native")
    p.add_argument("--suite-build", type=Path, help="validated run.py build directory for this driver and target")
    p.add_argument("--cpu", default="0")
    p.add_argument("--rounds", type=int, default=11)
    p.add_argument("--validate-only", action="store_true")
    args = p.parse_args()
    if args.rounds < 1 or not os.environ.get("PROVERB_LLVM_LIBRARY"):
        p.error("select PROVERB_LLVM_LIBRARY and a positive round count")
    writer = csv.writer(sys.stdout, lineterminator="\n")
    if not args.validate_only:
        writer.writerow(["target", "case", "n", "build", "calls", "checksum", "median_ns",
                         "ratio_to_proverb", "wins", *(f"r{i}_seconds" for i in range(1, args.rounds + 1))])

    def run(name, bins, n, answers, checks, calls):
        for exe in bins.values():
            check(exe, [*checks, *((n - i, answer) for i, answer in enumerate(answers))])
        if args.validate_only:
            print(f"Validated {name} on {len(checks) + 4} inputs across {len(bins)} builds")
        else:
            measure(args.cpu, name, bins, n, answers, calls, args.rounds, writer,
                    metadata={k: (args.target,) for k in bins})
            sys.stdout.flush()

    suite = json.loads((SUITE / "suite.json").read_text())
    jobs = {p["id"]: p for p in suite["programs"]}
    boundaries = [0, 1, 2, 3, 4, 5, 255, 256, 1023, 1024, 1025, 2**31, 2**32 - 1]
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for name, calls in [("option", 120000), ("nonnegative", 400),
                            ("window", 16000), ("fill", 20000)]:
            n = 123456511 if name == "window" else 123456789
            answers = [oracle(name, n - i) for i in range(4)]
            checks = [(i, oracle(name, i)) for i in boundaries]
            bins = {}
            for key, ext, driver in [("proverb", "prvb", args.driver), ("c", "c", None),
                                     ("rust", "rs", None), ("before", "prvb", args.before)]:
                if key == "before" and not driver:
                    continue
                bins[key] = root / f"{name}-{key}"
                build(HERE / f"{name}.{ext}", bins[key], args.target, driver)
            if name == "window" and args.wide_only:
                bins["wide_only"] = root / "window-wide-only"
                build(HERE / "window.prvb", bins["wide_only"], args.target, args.wide_only)
            run(name, bins, n, answers, checks, calls)

        fnv = jobs["fnv1a"]
        grouped = root / "multiple"
        build(HERE / "multiple.prvb", grouped, args.target, args.driver)
        controls = {"grouped": grouped}
        if args.suite_build:
            controls = {"proverb": args.suite_build / "fnv1a-idiomatic-proverb-release", **controls}
        run("multiple", controls, fnv["input"], fnv["expected"],
            fnv["checks"] + fnv["optimized_checks"] + [(5, 3122569199)], 400)

    if args.suite_build:
        calls = dict(fibonacci=4, ackermann=8, collatz=4, sieve=800, matmul=400,
                     dot=20000, quicksort=4000, binarysearch=1000, fnv1a=400, histogram=4000)
        for name, row in jobs.items():
            bins = {k: args.suite_build / f"{name}-idiomatic-{suffix}"
                    for k, suffix in [("proverb", "proverb-release"), ("c", "c"), ("rust", "rust")]}
            run(name, bins, row["input"], row["expected"], row["checks"], calls[name])


if __name__ == "__main__":
    main()

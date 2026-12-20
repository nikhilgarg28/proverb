"""Native assembly peers for the rest of the original and broad suites."""
import argparse
import csv
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

import broad
import streaming
from compare import SUITE, measure
from hand import CASES as PREVIOUS, HAND
from opportunities import build
from ranges import check

INPUTS = {k: [v["input"]] for k, v in broad.BASE.items()}
INPUTS.update(broad.SCREEN, **broad.HOLDOUT, **streaming.CASES)
NAMES = {k: inputs for k, inputs in INPUTS.items() if k not in PREVIOUS}
GROUPS = dict(
    recurrence="ackermann fibonacci charges coupons paths layers collatz runs halves",
    search="binarysearch lookup ceiling periods sieve",
    serial="fnv1a histogram gcd queue grid decimal segments",
    arrays="matmul quicksort partition deviations",
)
SOURCES = {name: HAND / f"{group}.S" for group, names in GROUPS.items() for name in names.split()}


def label(name, n):
    return name if len(NAMES[name]) == 1 else f"{name}-{n}"


CASES = [label(k, n) for k, inputs in NAMES.items() for n in inputs]


def tests(name):
    checks, jobs = broad.cases(name, NAMES[name])
    pairs = dict(checks)
    for n, answers in jobs:
        for i, expected in enumerate(answers):
            pairs[n-i] = expected
    if name == "fibonacci":
        a, b = 0, 1
        for n in range(47):
            pairs[n] = a
            a, b = b, a+b
        pairs[47] = pairs[broad.MAX] = broad.MAX
    elif name == "ackermann":
        for n in range(13):
            pairs[n] = (8 << n) - 3
        pairs[13] = pairs[broad.MAX] = broad.MAX
    elif name not in broad.BASE:
        limit = broad.LIMIT.get(name, broad.MAX)
        rng = random.Random(328)
        for n in (range(limit+1) if limit <= 200 else [rng.randint(0, limit) for _ in range(16)]):
            pairs[n] = broad.answer(name, n)
    return list(pairs.items()), jobs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    parser.add_argument("--before", type=Path, help="pair an earlier driver on the same inputs")
    parser.add_argument("--only", nargs="+", choices=NAMES, default=list(NAMES))
    parser.add_argument("--cpu", default=str(min(os.sched_getaffinity(0))))
    parser.add_argument("--rounds", type=int, default=21, help="zero for correctness only")
    parser.add_argument("--assembly-dir", type=Path)
    args = parser.parse_args()
    if args.rounds < 0 or not {"avx512f", "avx512bw", "bmi1", "bmi2", "popcnt"} <= set(
            Path("/proc/cpuinfo").read_text().split()):
        parser.error("need nonnegative rounds and AVX-512F/BW, BMI1/2, POPCNT")
    if args.assembly_dir:
        args.assembly_dir.mkdir(parents=True, exist_ok=True)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["case", "n", "build", "calls", "checksum", "median_ns", "ratio", "wins",
                     *(f"r{i}_seconds" for i in range(1, args.rounds+1))])
    for name in args.only:
        checks, jobs = tests(name)
        src = SUITE / (f"{name}/idiomatic.prvb" if name in broad.BASE else f"broad/{name}.prvb")
        with tempfile.TemporaryDirectory() as tmp:
            bins = {k: Path(tmp) / k for k in ("proverb", "hand")}
            subprocess.run(["cc", "-O3", SUITE / "harness.c", f"-DK_{name}", SOURCES[name],
                            "-o", bins["hand"]], check=True)
            check(bins["hand"], checks)
            build(src, bins["proverb"], "native", args.driver)
            check(bins["proverb"], checks)
            if args.before:
                bins["before"] = Path(tmp) / "before"
                build(src, bins["before"], "native", args.before)
                check(bins["before"], checks)
            print(f"Checked {name} on {len(checks)} inputs for {len(bins)} binaries", file=sys.stderr)
            if args.assembly_dir:
                for key, exe in bins.items():
                    dest = args.assembly_dir / f"{name}-{key}.s"
                    dest.write_bytes(subprocess.check_output(["objdump", "-d", "-Mintel", exe]))
            if args.rounds:
                for n, answers in jobs:
                    counts = {k: broad.batches(args.cpu, exe, n, answers) for k, exe in bins.items()}
                    measure(args.cpu, label(name, n), bins, n, answers, counts, args.rounds, writer)
                    sys.stdout.flush()


if __name__ == "__main__":
    main()

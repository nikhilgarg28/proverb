"""Matched release runtime suite, including independent holdouts and optional controls."""
import argparse
import csv
import functools
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import streaming
from adaptive import version
from assembly import oracle
from compare import HERE, SUITE, measure
from opportunities import build
from ranges import check

BASE = {r["id"]: r for r in json.loads((SUITE / "suite.json").read_text())["programs"]}
SCREEN = dict(charges=[39], paths=[185], runs=[100000], halves=[100000],
              periods=[3, 60, 200, 1024, 8192],
              blur=[87654321], gcd=[87654321])
HOLDOUT = dict(coupons=[46], layers=[16], decimal=[734561], queue=[734561], grid=[734561])
LIMIT = dict(charges=40, coupons=48, paths=200, layers=16, runs=100000, halves=100000,
             periods=16384, sweep=32768)
MAX = 2**32 - 1


def stream(seed, count):
    for _ in range(count):
        seed = (seed * 1664525 + 1013904223) & MAX
        yield seed


def length(x):
    steps = 0
    while x > 1:
        x = x // 2 if x % 2 == 0 else 3 * x + 1
        if x > MAX:
            return MAX
        steps += 1
    return steps


@functools.cache
def prefixes():
    totals = [0]
    for n in range(1, LIMIT["runs"] + 1):
        totals.append(min(MAX, totals[-1] + length(n)))
    return totals


def answer(name, n):
    if name in streaming.CASES:
        return streaming.answer(name, n)
    if n > LIMIT.get(name, MAX):
        return MAX
    if name in ("runs", "halves"):
        return prefixes()[n]
    if name == "charges":
        return (n + 7) * sum(math.comb(n - 2*k, k) for k in range(n//3 + 1))
    if name == "coupons":
        values = [0, 1, 2, 3]
        for i in range(4, n + 1):
            values.append(values[-1] + values[-4])
        return values[n] * (n + 1) & MAX
    if name == "paths":
        return math.comb(n + 3, 3)
    if name == "layers":
        return (2 << n) - 1
    if name == "periods":
        return len({i for k in range(n + 1, n + 65) for i in range(k, 16384, k)})
    if name == "sweep":
        return oracle(name, n)
    if name == "gcd":
        words = [v >> 16 for v in [n, *stream(n, 1024)]]
        return sum(map(math.gcd, words, words[1:]))
    if name == "decimal":
        text = bytes(44 + (v >> 28) for v in stream(n, 8192))
        return sum(map(int, re.findall(rb"[0-9]+", text))) & MAX
    if name == "queue":
        tokens, sent = 256, 0
        for seed in stream(n, 8192):
            size = seed >> 24
            if size <= tokens:
                sent += size
                tokens -= size
            tokens = min(512, tokens + 97)
        return sent
    if name == "blur":
        pixels = [v >> 24 for v in stream(n, 8192)]
        return sum((a + 4*b + 6*c + 4*d + e) // 16 for a, b, c, d, e in
                   zip(*(pixels[i:] for i in range(5))))
    if name == "grid":
        cells = iter(stream(n, 128**2))
        cost = [[MAX] * 129 for _ in range(129)]
        cost[0][1] = 0
        for y in range(1, 129):
            for x in range(1, 129):
                cost[y][x] = min(cost[y-1][x], cost[y][x-1]) + (next(cells) >> 24)
        return cost[-1][-1]
    raise ValueError(name)


def cases(name, inputs):
    if name in BASE:
        row = BASE[name]
        return row["checks"], [(row["input"], row["expected"])]
    bounds = {0, 1, 2, 3, 4, 7, 15, 16, 17, 127, 256, 511, 2**31, MAX}
    if name in LIMIT:
        bounds.update([LIMIT[name], LIMIT[name] + 1])
    checks = [(i, answer(name, i)) for i in sorted(bounds)]
    return checks, [(n, [answer(name, n - j) for j in range(4)]) for n in inputs]


def batches(cpu, exe, n, answers):
    # Discard calibration. Bound the amount of work for a fast closed form.
    calls = 4
    while True:
        cmd = ["taskset", "-c", cpu, exe, str(calls), str(n), *map(str, answers)]
        elapsed = json.loads(subprocess.check_output(cmd))["seconds"]
        if elapsed >= .002 or calls >= 4_000_000:
            return min(4_000_000, max(4, 4 * round(.015 / elapsed * calls / 4)))
        calls *= 8


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("driver", type=Path)
    p.add_argument("--before", type=Path)
    p.add_argument("--target", choices=["native", "x86-64"], default="native")
    p.add_argument("--rounds", type=int, default=11)
    p.add_argument("--cpu", default="0")
    p.add_argument("--only", nargs="+", choices=[*BASE, *SCREEN, *HOLDOUT, *streaming.CASES, "sweep"])
    p.add_argument("--streaming", action="store_true", help="run just the new nonrecursive cases")
    p.add_argument("--experiments", action="store_true")
    p.add_argument("--validate-only", action="store_true")
    p.add_argument("--assembly-dir", type=Path)
    args = p.parse_args()
    if args.rounds < 1 or not os.environ.get("PROVERB_LLVM_LIBRARY"):
        p.error("select PROVERB_LLVM_LIBRARY and a positive round count")
    writer = csv.writer(sys.stdout, lineterminator="\n")
    if not args.validate_only:
        writer.writerow(["target", "split", "case", "n", "build", "calls", "checksum",
                         "median_ns", "ratio_to_proverb", "wins",
                         *(f"r{i}_seconds" for i in range(1, args.rounds + 1))])
    groups = {"original": BASE, "screen": SCREEN, "holdout": HOLDOUT}
    if args.streaming:
        if args.only:
            p.error("--streaming selects a group and cannot be combined with --only")
        groups = {}
    groups.update({"stream": streaming.SCREEN, "stream-holdout": streaming.HOLDOUT})
    if args.experiments and not args.streaming:
        groups["probe"] = {"sweep": [120, 500, 4096, 32768]}
    elif args.only and "sweep" in args.only:
        p.error("sweep requires --experiments")
    for split, group in groups.items():
        for name, inputs in group.items():
            if args.only and name not in args.only:
                continue
            if name in BASE:
                src = SUITE / name / "idiomatic.prvb"
            elif name == "sweep":
                src = HERE / "sweep.prvb"
            else:
                src = SUITE / "broad" / (name + ".prvb")
            checks, jobs = cases(name, inputs)
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                bins = {}

                def compile_one(key, source, driver=None):
                    exe = root / key
                    build(source, exe, args.target, driver)
                    check(exe, checks)
                    bins[key] = exe
                    if args.assembly_dir:
                        args.assembly_dir.mkdir(parents=True, exist_ok=True)
                        dest = args.assembly_dir / f"{args.target}-{name}-{key}.s"
                        with dest.open("w") as file:
                            subprocess.run(["objdump", "-d", "-M", "intel", exe],
                                           stdout=file, check=True)

                compile_one("proverb", src, args.driver)
                compile_one("rust", src.with_suffix(".rs"))
                compile_one("c", src.with_suffix(".c"))
                if args.before:
                    compile_one("before", src, args.before)
                if args.experiments and name in ("periods", "sweep"):
                    for threshold in (128, 256, 512):
                        trial = root / f"split{threshold}.prvb"
                        trial.write_text(version(src, threshold))
                        compile_one(trial.stem, trial, args.driver)
                if args.experiments and name in ("runs", "halves"):
                    for variant in ("guard", "pairsteps"):
                        compile_one(variant, HERE / f"{variant}.prvb", args.driver)
                    compile_one("original", SUITE / "collatz/idiomatic.prvb", args.driver)
                if args.experiments and name in ("lookup", "ceiling"):
                    for variant in ("fixed", "reuse", "step"):
                        trial = root / f"{variant}.prvb"
                        trial.write_text(streaming.fixed_steps(src, variant))
                        compile_one(trial.stem, trial, args.driver)
                for n, answers in jobs:
                    for exe in bins.values():
                        check(exe, [(n-i, a) for i, a in enumerate(answers)])
                    if not args.validate_only:
                        counts = {k: batches(args.cpu, exe, n, answers) for k, exe in bins.items()}
                        measure(args.cpu, name, bins, n, answers, counts, args.rounds, writer,
                                metadata=dict.fromkeys(bins, (args.target, split)))
                        sys.stdout.flush()
                if args.validate_only:
                    print(f"Validated {name} ({len(bins)} binaries)", flush=True)


if __name__ == "__main__":
    main()

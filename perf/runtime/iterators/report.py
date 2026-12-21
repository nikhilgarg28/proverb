"""Summarize compare.py outputs. Times are medians of batch means."""
from collections import defaultdict
import csv
import hashlib
from pathlib import Path
from statistics import geometric_mean, median
import sys

from compare import APPS, ARRAY, SCALAR, modes


def report(root, seed):
    samples = defaultdict(lambda: defaultdict(list))
    with (root / f"runtime-{seed}.csv").open() as f:
        for row in csv.DictReader(f):
            samples[row["case"]][row["mode"]].append(int(row["ns"]) / int(row["calls"]))
    med = {name: {mode: median(values) for mode, values in row.items()} for name, row in samples.items()}
    groups = [("Generated", SCALAR), ("External", ARRAY), ("Applications", APPS)]
    for group, names in groups:
        keys = [name for name in names if name in med]
        if not keys:
            continue
        print(f"\n### {group}\n")
        columns = ["loop-hints", "loop-full", "iter-hints", "iter-full"]
        if group == "External":
            columns += ["staged-hints", "staged-full", "hand"]
        if group != "Applications":
            columns += ["rust", "c"]
        print("| Case | " + " | ".join(columns) + " | Same object |")
        print("|---|" + "---:|" * len(columns) + "---|")
        for name in keys:
            values = med[name]
            assert set(modes(name)) <= values.keys()
            a, b = [(root / f"{name}-iter-{m}.o").read_bytes() for m in ("full", "hints")]
            cells = [f"{values[k]:,.1f}" if k in values else "—" for k in columns]
            print(f"| {name} | " + " | ".join(cells) + f" | {'yes' if a == b else 'no'} |")
        print("\nGeometric mean speedup of iter-full over " + ", ".join(
            f"{k} {geometric_mean(med[n][k]/med[n]['iter-full'] for n in keys if k in med[n]):.3f}×"
            for k in columns if k != "iter-full" and any(k in med[n] for n in keys)) + ".")


def fingerprints(root):
    with (root / "objects.csv").open("w") as f:
        write = csv.writer(f, lineterminator="\n").writerow
        write(["case", "mode", "sha256"])
        for name in [*SCALAR, *ARRAY, *APPS]:
            for mode in modes(name):
                path = root / f"{name}-{mode}.o"
                if path.exists():
                    write([name, mode, hashlib.sha256(path.read_bytes()).hexdigest()])


if __name__ == "__main__":
    fingerprints(Path(sys.argv[1]))
    report(Path(sys.argv[1]), int(sys.argv[2]) if len(sys.argv) > 2 else 328)

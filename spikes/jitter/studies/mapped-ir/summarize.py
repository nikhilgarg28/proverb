"""Summarize batch means in nanoseconds per operation."""

import csv
import math
import statistics
import sys
from collections import defaultdict

metric = sys.argv[2] if len(sys.argv) > 2 else "elapsed_ns"
runs = defaultdict(dict)
with open(sys.argv[1] if len(sys.argv) > 1 else "samples.csv", newline="") as f:
    for row in csv.DictReader(f):
        phase = row["phase"]
        name = row["fixture"]
        sample = int(row["sample"])
        group = runs[phase, name]
        if sample in group:
            raise ValueError(f"duplicate {phase} {name} {sample}")
        group[sample] = int(row[metric]) / int(row["repetitions"])

names = ["flat", "normalmix", "full750"]
print(f"{metric} per operation (median / p95)")
print("phase".ljust(18), *[name.rjust(23) for name in names])
expected = set(range(len(runs["open", "flat"])))
for phase in sorted({key[0] for key in runs}):
    print(phase.ljust(18), end="")
    for name in names:
        if not expected or runs[phase, name].keys() != expected:
            raise ValueError(f"missing samples for {phase} {name}")
        values = sorted(runs[phase, name].values())
        p95 = values[math.ceil(0.95 * len(values)) - 1]
        print(f" {statistics.median(values):10.1f} / {p95:10.1f}", end="")
    print()

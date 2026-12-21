"""Summarize shuffled rounds from lanes.py and lanes_replay.py."""
import collections
import csv
from pathlib import Path
import statistics
import sys


def summarize(rows, fields):
    times = collections.defaultdict(lambda: collections.defaultdict(collections.Counter))
    weight = collections.Counter()
    for row in rows:
        key, peer, trial = row["kernel"], row["peer"], row["round"]
        if fields:
            value = sum(float(row[k]) for k in fields)
        else:
            value = int(row["elapsed_ns"]) / int(row["calls"])
        size = int(row.get("cases", 1))
        times[key][peer][trial] += value * size
        if peer == "new":
            weight[key, trial] += size
        if fields:
            times["total"][peer][trial] += value
            weight["total", trial] = 1
    for name, samples in times.items():
        def ratio(x, y):
            return statistics.median(v / samples[y][i] for i, v in samples[x].items())

        peers = ["old", "new"] if fields else ["old", "new", "rust", "c", "asm"]
        print(name, *(round(statistics.median(v / weight[name, i] for i, v in samples[k].items()), 2)
                      for k in peers), "speedup", round(ratio("old", "new"), 3),
              *([] if fields else ["gap", round(ratio("new", "asm"), 2)]))


if __name__ == "__main__":
    root = Path(sys.argv[1])
    for source in ("cost", "runtime", "replay"):
        path = root / (source+".csv")
        if not path.exists():
            path = root / ("lanes-"+source+".csv")
        print(source)
        with path.open() as f:
            summarize(csv.DictReader(f), ["lower_ms", "verify_ms", "optimize_ms", "object_ms"]
                      if source == "cost" else [])

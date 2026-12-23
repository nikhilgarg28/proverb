"""Summarize the checked-in samples or a fresh run directory."""
from collections import defaultdict
import csv
from pathlib import Path
from statistics import median
import sys

root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2] / "records"
prefix = "" if len(sys.argv) > 1 else "apps-"


def read(name):
    with (root / (prefix + name + ".csv")).open() as stream:
        yield from csv.DictReader(stream)


def summarize():
    costs = defaultdict(list)
    for name in ("compile", "search-compile"):
        for row in read(name):
            front = float(row["elab_ms"]) + float(row["erase_ms"])
            back = sum(float(row[k + "_ms"]) for k in ("lower", "verify", "opt", "object"))
            costs[row["app"], row["variant"]].append((front, back))
    print("app variant frontend_ms backend_ms")
    for key, samples in sorted(costs.items()):
        print(*key, *(round(median(values), 2) for values in zip(*samples)))
    for seed in ("328", "921"):
        times = defaultdict(list)
        for row in read("runtime-" + seed):
            times[row["app"], row["variant"]].append(int(row["ns"])/int(row["calls"]))
        print(seed, "app variant microseconds")
        for key, samples in sorted(times.items()):
            print(*key, round(median(samples)/1000, 2))
        pairs = defaultdict(dict)
        totals = defaultdict(float)
        for name in ("rows", "tape"):
            for row in read(name + "-" + seed):
                if row["file"] == "malformed":
                    continue
                task = row.get("task", "rows")
                ns = int(row["elapsed_ns"])/int(row["calls"])
                pairs[task, row["file"], row["round"]][row["peer"]] = ns
                totals[task, row["round"], row["peer"]] += ns
        ratios = defaultdict(list)
        for (task, label, _), p in pairs.items():
            ratios[task, label].append(p["old"]/p["new"])
        print(seed, "task input old/new")
        for key, samples in sorted(ratios.items()):
            print(*key, round(median(samples), 3))
        for task in ("structural", "decoded"):
            old, new = (median(t for (k, _, p), t in totals.items() if k == task and p == peer)
                        for peer in ("old", "new"))
            print(task, "corpus", round(old/new, 3))


if __name__ == "__main__":
    summarize()

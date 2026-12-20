"""Summarize session.py JSONL without summing overlapping timers."""
import collections
import json
import math
import statistics
import sys


def measurements(row):
    for key in ("result_ms", "complete_ms", "process_exit_ms", "outside_ms"):
        if key in row:
            yield key, row[key]
    for name, ms in row.get("startup", {}).items():
        yield "startup." + name, ms
    for stage in row["stages"]:
        if stage["stage"] == "session-startup":
            yield "startup.total", stage["ms"]
            for span in stage.get("intervals", []):
                yield "startup." + span["name"], (span["end_ns"] - span["start_ns"]) / 1e6
    for name, ns in (row.get("cache") or {}).items():
        if name.endswith("_ns"):
            yield "cache." + name[:-3], ns / 1e6
    for name, ms in row["phases_ms"].items():
        yield "request." + name, ms


def main():
    groups = collections.defaultdict(lambda: collections.defaultdict(list))
    for line in sys.stdin:
        row = json.loads(line)
        kind = "cold" if not row["sample"] else "fresh" if row["fresh"] else "warm"
        key = (row.get("version", "candidate"), row["mode"], row["functions"], kind)
        for name, value in measurements(row):
            groups[key][name].append(value)
    if not groups:
        sys.exit("expected session.py JSON lines on stdin")
    for key, metrics in sorted(groups.items()):
        print(*key)
        print(f'{"elapsed ms":32} {"n":>4} {"median":>10} {"p95":>10}')
        for name, samples in metrics.items():
            n = len(samples)
            p95 = sorted(samples)[math.ceil(.95 * n) - 1]
            print(f"{name:32} {n:4} {statistics.median(samples):10.3f} {p95:10.3f}")


if __name__ == "__main__":
    main()

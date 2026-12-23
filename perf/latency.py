"""Summarize session.py JSON lines for one workload, excluding sample zero."""
from collections import defaultdict
import json
from statistics import median
import sys


def summarize(rows):
    def middle(values):
        return round(median(values), 4)

    # Report a missing phase (e.g. a reused AOT runner) as zero cost for
    # that sample. Per-phase medians need not sum to the median total.
    phases = dict.fromkeys(name for row in rows for name in row["phases_ms"])
    for name in phases:
        phases[name] = middle(r["phases_ms"].get(name, 0) for r in rows)
    times = {name: middle(r[name] for r in rows)
             for name in ("result_ms", "driver_result_ms", "complete_ms", "outside_ms")}
    exits = [r["process_exit_ms"] for r in rows if "process_exit_ms" in r]
    if exits:
        times["process_exit_ms"] = middle(exits)
    records = [r["cache"] for r in rows]
    cache = {"backend": records[0]["backend"]}
    if cache["backend"] == "gravel":
        for field in ("reads", "hits", "puts", "batches"):
            cache[field] = middle(record[field] for record in records)
        if all("read_batches" in record for record in records):
            cache["read_batches"] = middle(record["read_batches"] for record in records)
        cache["total_errors"] = sum(record["errors"] for record in records)
        for op in ("read", "write"):
            cache[op + "_work_ms"] = middle(r[op + "_ns"]/1e6 for r in records)
    return dict(samples=len(rows), **times, phases_ms=phases, cache=cache)


def main():
    groups = defaultdict(list)
    for line in sys.stdin:
        r = json.loads(line)
        if r["sample"]:
            groups[r["functions"], r["mode"], r["fresh"], r.get("version", "candidate"),
                   r["cache"]["backend"]].append(r)
    if not groups:
        raise SystemExit("expected session.py measurements after sample zero")
    for (count, mode, fresh, version, _), rows in sorted(groups.items()):
        print(json.dumps(dict(functions=count, mode=mode, fresh=fresh, version=version,
                              **summarize(rows))))


if __name__ == "__main__":
    main()

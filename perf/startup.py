"""Summarize session.py JSONL without summing overlapping timers."""
import argparse
import collections
import json
import math
import statistics
import sys


def measurements(row):
    for key in ("result_ms", "complete_ms", "process_exit_ms", "outside_ms",
                "process_cpu_ms", "process_system_ms"):
        if key in row:
            yield key, row[key]
    for name, ms in row.get("startup", {}).items():
        yield "startup." + name, ms
    # The session fixture has two package loads. Number actual loads in
    # trace order. Optional stages can be absent from either target.
    load = 0
    prestart = prepare = 0.0
    for stage in row["stages"]:
        name = stage["stage"]
        if name == "jitter-prestart":
            prestart += stage["ms"]
        if name == "jitter-worker" and "acquire_ns" in stage:
            # Initialization runs in the worker and may largely overlap
            # the compiler. Only acquisition is on the coordinator clock.
            if stage["orc_ns"] is not None:
                yield "jitter.worker_orc", stage["orc_ns"] / 1e6
            acquire = stage["acquire_ns"] / 1e6
            yield "jitter.acquire", acquire
            yield "jitter.after_acquire", row["phases_ms"]["jitter-image"] - acquire
        if name == "jitter-materializations":
            for origin in ("lazy", "promotion", "prelink"):
                events = [e for e in stage["events"] if e["origin"] == origin]
                if events:
                    for field in ("total_ns", "object_ns", "orc_ns"):
                        yield f"jitter.{origin}.{field[:-3]}", sum(e[field] or 0 for e in events) / 1e6
                    for field in events[0]["stages"]:
                        yield f"jitter.{origin}.{field[:-3]}", sum(e["stages"][field] for e in events) / 1e6
        if name == "jitter-prepare":
            prepare += stage["ms"]
        if name == "load-modules":
            load += 1
        if load and name in ("load-modules", "resolve", "typecheck", "snapshot-index",
                            "package-interface", "chapter13-frontend", "generic-growth",
                            "source-artifacts-write"):
            yield f"load{load}.{name}", stage["ms"]
        if stage["stage"] == "session-startup":
            yield "startup.total", stage["ms"]
            for span in stage.get("intervals", []):
                yield "startup." + span["name"], (span["end_ns"] - span["start_ns"]) / 1e6
    if row["mode"] == "jitter":
        # Both run on the coordinator, on opposite sides of checking.
        # The worker's concurrent initialization is never added to them.
        yield "jitter.prestart", prestart
        yield "jitter.prepare", prepare
        yield "jitter.prepare_total", prestart + prepare
    for name, ns in (row.get("cache") or {}).items():
        if name.endswith("_ns"):
            yield "cache." + name[:-3], ns / 1e6
    for name, ms in row["phases_ms"].items():
        yield "request." + name, ms


def report_tails(rows):
    """Keep the timers from the actual slow requests together."""
    measured = [dict(measurements(row)) for row in rows]
    cutoff = sorted(x["result_ms"] for x in measured)[math.ceil(.95 * len(rows)) - 1]
    for row, sample in zip(rows, measured):
        if sample["result_ms"] < cutoff:
            continue
        print("sample", row["sample"], " ".join(
            f"{key}={sample[key]:.2f}" for key in (
                "result_ms", "process_cpu_ms", "process_system_ms",
                "startup.total", "startup.outside_session_ms",
                "startup.launch_ms", "startup.dispatch_ms", "startup.first_input_ms",
                "startup.completion_gap_ms", "request.production-load", "request.production-check",
                "request.test-load", "request.test-check", "request.aot-objects",
                "request.aot-link", "jitter.prestart", "jitter.prepare_total", "request.jitter-image",
                "jitter.worker_orc", "jitter.acquire", "jitter.after_acquire", "request.children",
                "cache.open", "cache.prepare", "cache.read", "cache.response",
                "cache.first_response", "cache.decode")
            if key in sample))
        if "major_faults" in row:
            print(" ", " ".join(f"{k}={row[k]}" for k in (
                "minor_faults", "major_faults", "voluntary_switches", "involuntary_switches")))
        for name, ms in sample.items():
            if name.startswith("load") and ms >= 2:
                print(f"  {name}={ms:.2f}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tails", action="store_true", help="show phases for the slowest 5%% of edits")
    args = parser.parse_args()
    rows = collections.defaultdict(list)
    groups = collections.defaultdict(lambda: collections.defaultdict(list))
    for line in sys.stdin:
        row = json.loads(line)
        kind = "cold" if not row["sample"] else "fresh" if row["fresh"] else "warm"
        key = (row.get("version", "candidate"), row["mode"], row["functions"], kind)
        if args.tails:
            if kind != "cold":
                rows[key].append(row)
            continue
        for name, value in measurements(row):
            groups[key][name].append(value)
    if args.tails and rows:
        for key, samples in sorted(rows.items()):
            print(*key)
            report_tails(samples)
        return
    if not groups:
        sys.exit("expected session.py JSON lines on stdin")
    for key, metrics in sorted(groups.items()):
        print(*key)
        print(f'{"time (ms)":32} {"n":>4} {"median":>10} {"p95":>10}')
        for name, samples in metrics.items():
            n = len(samples)
            p95 = sorted(samples)[math.ceil(.95 * n) - 1]
            print(f"{name:32} {n:4} {statistics.median(samples):10.3f} {p95:10.3f}")


if __name__ == "__main__":
    main()

"""Check the fixed pipeline scaling gate and print one JSON summary per run."""
import argparse
import json
import math
from pathlib import Path
import statistics
import subprocess
import sys

SAMPLES = 10


def summarize(rows):
    if [r["sample"] for r in rows] != list(range(SAMPLES + 1)):
        raise ValueError("expected one cold request and ten edits")
    for r in rows[1:]:
        for name in ("checked-body", "erased-instance"):
            counts = [s["recomputed"] for s in r["stages"] if s["stage"] == name]
            # The leaf appears once in production and once in the test target.
            if counts != [1, 1]:
                raise ValueError(f'{r["mode"]} edit {r["sample"]} {name} {counts}')
    warm = sorted(r["result_ms"] for r in rows[1:])
    return dict(mode=rows[0]["mode"], functions=rows[0]["functions"],
                cold_ms=rows[0]["result_ms"], median_ms=statistics.median(warm),
                p95_ms=warm[math.ceil(0.95 * len(warm)) - 1],
                peak_kib=max(r["driver_peak_kib"] for r in rows),
                checked_per_target=1, erased_per_target=1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    args = parser.parse_args()
    for size in (100, 1000, 10000):
        run = subprocess.run(
            [sys.executable, Path(__file__).with_name("session.py"), args.compiler,
             "--functions", str(size), "--samples", str(SAMPLES), "--jobs", "2"],
            check=True, stdout=subprocess.PIPE, text=True)
        rows = [json.loads(line) for line in run.stdout.splitlines()]
        for mode in ("aot", "jitter"):
            result = summarize([r for r in rows if r["mode"] == mode])
            print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()

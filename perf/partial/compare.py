#!/usr/bin/env python3
"""Compare Chapter 13 checking time for partially initialized records."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import statistics
import subprocess
import time

HERE = Path(__file__).resolve().parent


def cpu_seconds():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def check(driver, source):
    wall, cpu = time.monotonic(), cpu_seconds()
    subprocess.run([driver, "check", HERE / source, "--chapter13"],
                   check=True, stdout=subprocess.DEVNULL, timeout=600)
    return {"wall_s": time.monotonic() - wall, "cpu_s": cpu_seconds() - cpu}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--before", type=Path, required=True)
    parser.add_argument("--after", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    drivers = {"before": args.before.resolve(), "after": args.after.resolve()}
    if os.environ.get("PROVERB_SYSROOT") or args.before.resolve().parent == args.after.resolve().parent:
        parser.error("Use separate compiler directories and unset PROVERB_SYSROOT so both sysroots stay warm")
    if args.output.exists():
        parser.error("Choose a new output file")
    for driver in drivers.values():
        check(driver, "packet.prvb")
    results = {"drivers": {k: hashlib.sha256(v.read_bytes()).hexdigest()
                           for k, v in drivers.items()}, "runs": []}
    for source in ["packet.prvb", "combo.prvb"]:
        for label in ["after", "before", "before", "after"]:
            row = {"program": source, "driver": label, **check(drivers[label], source)}
            results["runs"].append(row)
            print(row, flush=True)
        for label in drivers:
            times = [r["cpu_s"] for r in results["runs"]
                     if r["program"] == source and r["driver"] == label]
            print(f"{source} {label} median {statistics.median(times):.3f} CPU seconds")
    with args.output.open("x") as out:
        json.dump(results, out, indent=2)
        out.write("\n")


if __name__ == "__main__":
    main()

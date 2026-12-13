#!/usr/bin/env python3
"""Compare warm Chapter 13 checks, including stage times and a tiny control."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import statistics
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
FLAGS = ["--chapter13", "--profile", "release", "--backend", "llvm"]


def cpu_seconds():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def check(driver, source):
    with tempfile.TemporaryDirectory() as directory:
        timing = Path(directory) / "timings.json"
        args = [driver, "check", HERE / source, *FLAGS, "--timings-json", timing]
        wall, cpu = time.monotonic(), cpu_seconds()
        subprocess.run(args, check=True, stdout=subprocess.DEVNULL, timeout=600)
        sample = {"wall_s": time.monotonic() - wall, "cpu_s": cpu_seconds() - cpu}
        report = json.loads(timing.read_text())
    sample["stages_ms"] = {s["stage"]: s["ms"] for s in report["stages"]}
    return sample


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--before", type=Path, required=True)
    parser.add_argument("--after", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--programs", nargs="+", metavar="FILE",
                        default=["control.prvb", "packet.prvb", "combo.prvb", "filling.prvb"],
                        help="Source files relative to perf/partial")
    parser.add_argument("--batches", type=int, default=1,
                        help="Each batch checks each input twice per compiler")
    args = parser.parse_args()
    drivers = {"before": args.before.resolve(), "after": args.after.resolve()}
    if os.environ.get("PROVERB_SYSROOT") or drivers["before"].parent == drivers["after"].parent:
        parser.error("Use separate compiler directories and unset PROVERB_SYSROOT so both sysroots stay warm")
    if args.output.exists():
        parser.error("Choose a new output file")
    if args.batches < 1:
        parser.error("Choose at least one batch")
    for driver in drivers.values():
        check(driver, "packet.prvb")
    sources = args.programs
    results = {"drivers": {k: hashlib.sha256(v.read_bytes()).hexdigest()
                           for k, v in drivers.items()},
               "inputs": {s: hashlib.sha256((HERE / s).read_bytes()).hexdigest()
                          for s in sources},
               "flags": FLAGS, "runs": []}
    for source in sources:
        for label in ["after", "before", "before", "after"] * args.batches:
            row = {"program": source, "driver": label, **check(drivers[label], source)}
            results["runs"].append(row)
            print(row, flush=True)
        for label in drivers:
            rows = [r for r in results["runs"]
                    if r["program"] == source and r["driver"] == label]
            cpu = statistics.median(r["cpu_s"] for r in rows)
            wall = statistics.median(r["wall_s"] for r in rows)
            ch13 = statistics.median(r["stages_ms"]["chapter13-check"] for r in rows)
            print(f"{source} {label} medians: {cpu:.3f} CPU s, {wall:.3f} elapsed s, "
                  f"{ch13:.1f} ms in chapter13-check", flush=True)
    with args.output.open("x") as out:
        json.dump(results, out, indent=2)
        out.write("\n")


if __name__ == "__main__":
    main()

"""Compare fresh process tails with unrelated fixed work on another Linux CPU."""
import argparse
import json
from pathlib import Path
import statistics
import subprocess
import sys
import time
import zlib


def record(path, command):
    block = bytes(512 * 1024)
    samples = []
    with path.open("x") as out, subprocess.Popen(command) as child:
        while child.poll() is None:
            start = time.monotonic_ns()
            cpu = time.thread_time_ns()
            zlib.crc32(block)
            samples.append((start, time.monotonic_ns() - start, time.thread_time_ns() - cpu))
            time.sleep(0.010)
        # Keep probe file writes out of the timed process.
        for sample in samples:
            print(*sample, file=out)
        return child.returncode


def report(path, rows):
    with path.open() as f:
        samples = [tuple(map(int, line.split())) for line in f]
    if not samples:
        sys.exit("empty probe recording")
    typical = statistics.median(cpu for _, _, cpu in samples)
    print("runner version sample result_ms probes peak_cpu_x")
    pos = 0
    previous = 0
    for row in rows:
        if not row["fresh"]:
            sys.exit("expected --fresh session rows")
        if not row["sample"]:
            continue
        stage = next(s for s in row["stages"] if s["stage"] == "session-startup")
        start = stage["main_ns"] - round(row["startup"]["launch_ms"] * 1e6)
        end = start + round(row["result_ms"] * 1e6)
        if start < previous:
            sys.exit("expected chronological session rows")
        previous = start
        # A slow probe can straddle a process boundary.
        while pos < len(samples) and sum(samples[pos][:2]) <= start:
            pos += 1
        i = pos
        while i < len(samples) and samples[i][0] < end:
            i += 1
        peak = max((cpu for _, _, cpu in samples[pos:i]), default=None)
        print(row["mode"], row.get("version", "candidate"), row["sample"],
              f'{row["result_ms"]:.3f}', i - pos,
              f"{peak / typical:.2f}" if peak is not None else "-")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path, help="probe file from the same run")
    parser.add_argument("command", nargs=argparse.REMAINDER,
                        help="command to record, omit to join against session rows on stdin")
    args = parser.parse_args()
    if args.command:
        return record(args.path, args.command)
    report(args.path, map(json.loads, sys.stdin))


if __name__ == "__main__":
    sys.exit(main())

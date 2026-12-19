"""Compare warm-library, fresh-process checks, alternating the drivers per pair."""
import argparse
import csv
import json
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
import time

BROAD = Path(__file__).resolve().parents[1] / "broad"


def cpu_ms():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return (usage.ru_utime + usage.ru_stime) * 1000


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--rounds", type=int, default=7)
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error("need a positive round count")
    rows = csv.writer(sys.stdout, lineterminator="\n")
    rows.writerow(["round", "case", "threads", "compiler", "wall_ms", "cpu_ms", "total_ms",
                   "prefix_ms", "load_ms", "preload_work_ms", "check_ms"])
    drivers = [("before", args.before.resolve()), ("after", args.after.resolve())]
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        small = root / "identity.prvb"
        small.write_text("pub extern fn bench(n: u32) -> u32 { n }")
        report = root / "times.json"
        files = [small] + [BROAD / f"{n}.prvb" for n in
                           ("lookup", "segments", "smooth", "blur", "wide")]
        for i in range(args.rounds + 1):
            for src in files:
                for threads in (1, 2):
                    for name, driver in drivers[::-1 if i % 2 else 1]:
                        cpu = cpu_ms()
                        start = time.perf_counter()
                        subprocess.run([driver, "check", src, f"--threads={threads}",
                                        "--timings-json", report], cwd=root,
                                       stdout=subprocess.DEVNULL, check=True)
                        wall = (time.perf_counter() - start) * 1000
                        work = cpu_ms() - cpu
                        data = json.loads(report.read_text())
                        stages = {r["stage"]: r for r in data["stages"]}
                        if i:
                            rows.writerow([i, src.stem, threads, name, wall, work, data["total_ms"],
                                           stages["std-prefix"]["ms"], stages["std-load"]["ms"],
                                           stages.get("std-preload", {}).get("work_ms", 0),
                                           stages["chapter13-check"]["ms"]])
                            sys.stdout.flush()


if __name__ == "__main__":
    main()

"""Measure the compile time and code size of selected release objects."""
import argparse
import csv
import json
import os
import resource
from pathlib import Path
import subprocess
import sys
import tempfile

from compare import SUITE


def child_ms():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return (usage.ru_utime + usage.ru_stime) * 1000


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("before", type=Path)
    p.add_argument("after", type=Path)
    p.add_argument("--rounds", type=int, default=7)
    cases = ("ackermann", "paths", "charges", "coupons", "layers", "grid", "decimal")
    p.add_argument("--only", nargs="+", choices=(*cases, "buckets", "crossings", "dot", "deviations", "edges"))
    p.add_argument("--cpu-time", action="store_true")
    args = p.parse_args()
    if args.rounds < 1 or not os.environ.get("PROVERB_LLVM_LIBRARY"):
        p.error("select PROVERB_LLVM_LIBRARY and a positive round count")
    rows = csv.writer(sys.stdout, lineterminator="\n")
    rows.writerow(["round", "case", "driver", "total_ms", "lower_ms", "verify_ms",
                   "opt_ms", "object_ms", "text_bytes", "rodata_bytes",
                   *(["process_ms"] if args.cpu_time else [])])
    drivers = [("before", args.before), ("after", args.after)]
    with tempfile.TemporaryDirectory() as tmp:
        obj = Path(tmp) / "kernel.o"
        times = obj.with_suffix(".json")
        for case in args.only or cases:
            src = (SUITE / case / "idiomatic.prvb" if case in ("ackermann", "dot")
                   else SUITE / "broad" / (case + ".prvb"))
            for i in range(args.rounds + 1):
                for key, driver in drivers[::(-1 if i % 2 else 1)]:
                    start = child_ms()
                    subprocess.run([driver, "build", src, "--profile=release", "--backend=llvm",
                                    "--target-cpu=native", "--timings-json", times, "--emit=obj",
                                    "-o", obj], check=True, stdout=sys.stderr)
                    cpu = child_ms() - start
                    sections = subprocess.check_output(["size", "-A", obj], text=True).splitlines()
                    report = json.loads(times.read_text())
                    stages = {s["stage"]: s["ms"] for s in report["stages"]}
                    if i:
                        rows.writerow([i, case, key, report["total_ms"], stages["codegen-llvm"],
                                       stages["llvm-verify"], stages["llvm-optimize"],
                                       stages["llvm-object"],
                                       *(sum(int(s.split()[1]) for s in sections if s.startswith(k))
                                         for k in (".text", ".rodata")),
                                       *([cpu] if args.cpu_time else [])])


if __name__ == "__main__":
    main()

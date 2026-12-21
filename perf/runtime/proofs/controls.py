"""Check the assembly hypotheses by changing only a competitor's build."""
import argparse
import csv
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from assembly import inspect
from compare import HERE, SUITE, measure
from ranges import check


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("suite_build", type=Path, help="validated native run.py build directory")
    p.add_argument("--cpu", default="0")
    p.add_argument("--rounds", type=int, default=11)
    p.add_argument("--assembly-dir", type=Path)
    args = p.parse_args()
    if args.rounds <= 0:
        p.error("select a positive round count")
    if args.assembly_dir:
        args.assembly_dir.mkdir(parents=True, exist_ok=True)
    jobs = {r["id"]: r for r in json.loads((SUITE / "suite.json").read_text())["programs"]}
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["symbol_bytes", "callsites", "div", "scatter", "case", "n", "build",
                     "calls", "checksum", "median_ns", "ratio_to_stock", "wins",
                     *(f"r{i}_seconds" for i in range(1, args.rounds + 1))])
    for name, lang, change, calls in [("fibonacci", "c", "no-inline", 4),
                                       ("ackermann", "c", "no-inline", 8),
                                       ("fibonacci", "rust", "expanded", 4),
                                       ("sieve", "rust", "scalar", 400)]:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            exe = root / change
            src = SUITE / name
            if lang == "c":
                obj = root / "kernel.o"
                cmd = ["cc", "-std=c11", "-O3", "-march=native", "-fPIC", "-fno-inline",
                       "-c", src / "idiomatic.c"]
            else:
                obj = root / "kernel.a"
                cmd = ["rustc", "--edition=2024", "--crate-type=staticlib", "-Copt-level=3",
                       "-Cpanic=abort", "-Ccodegen-units=1", "-Crelocation-model=pic",
                       "-Ctarget-cpu=native", "-Coverflow-checks=off"]
                if change == "scalar":
                    cmd.extend(["-Cno-vectorize-loops", src / "idiomatic.rs"])
                else:
                    cmd.append(HERE / "expanded.rs")
            subprocess.run([*cmd, "-o", obj], check=True)
            subprocess.run(["cc", "-O3", SUITE / "harness.c", obj, "-ldl", "-lpthread",
                            "-lm", "-o", exe], check=True)
            bins = {lang: args.suite_build / f"{name}-idiomatic-{lang}", change: exe}
            row = jobs[name]
            for program in bins.values():
                check(program, row["checks"])
            meta = {k: inspect(f, args.assembly_dir / f"{name}-{lang}-{k}.s"
                               if args.assembly_dir else None) for k, f in bins.items()}
            measure(args.cpu, name, bins, row["input"], row["expected"], calls, args.rounds,
                    writer, metadata=meta)
            sys.stdout.flush()


if __name__ == "__main__":
    main()

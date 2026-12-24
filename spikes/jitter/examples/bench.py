"""Isolated test trials. Pass --warm to prepopulate the disk cache outside the timed region."""
import argparse
import itertools
import json
import platform
import re
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("binary", nargs="?", default="target/release/jitter")
parser.add_argument("--warm", action="store_true")
options = parser.parse_args()
binary = Path(options.binary).resolve()
modes = {"lazy": ["--no-promote"], "promote": [], "prelink": ["--prelink-all", "--no-promote"]}
cases, jobs = 300, 4
inputs = range(1, cases + 1)
common = """main = ifzero zero work
work = call twice | call inc | call inc
twice = mul 2
inc = add 1
zero = add 7
unused = add 999
"""
workloads = {
    "hot": (common, 4, False),
    "sparse": (common + "".join(f"unused{i} = add {i}\n" for i in inputs), 4, False),
    "distinct": ("".join(f"test{i} = mul 2 | add 2\n" for i in inputs), cases, True),
}
report = {
    "cases": cases, "slots": jobs, "kernel": platform.release(),
    "cache": "populated disk" if options.warm else "empty memory",
    "method": "All six orderings, new CLI process per trial. Wall time includes startup, compilation on misses, linking, promotion drain, output and teardown. Timing probes disabled.",
    "workloads": {},
}
with tempfile.TemporaryDirectory() as root:
    path = Path(root) / "suite.jit"
    for workload, (source, reached, distinct) in workloads.items():
        path.write_text(source)
        base = [str(binary), "--program", str(path)]
        if options.warm:
            base.extend(["--cache", str(Path(root) / workload)])
            subprocess.run([*base, "--warm-only"], check=True, stdout=subprocess.DEVNULL, timeout=90)
        declared = len(source.splitlines())
        if distinct:
            args = [s for i in inputs for s in ("--test", f"test{i}={i}")]
        else:
            args = list(map(str, inputs))
        trials = {name: [] for name in modes}
        for order in itertools.permutations(modes):
            for mode in order:
                cmd = [*base, "--jobs", str(jobs), *modes[mode], *args]
                start = time.perf_counter()
                text = subprocess.check_output(cmd, text=True, timeout=90)
                elapsed = (time.perf_counter() - start) * 1000
                rows = re.findall(r"^(\w+)\((\d+)\) = (\d+)   private (.*)$", text, re.M)
                answers = [(name, int(x), int(y)) for name, x, y, _ in rows]
                assert answers == [(f"test{i}" if distinct else "main", i, 2*i+2) for i in inputs]
                private = sum(len(json.loads(row[-1])) for row in rows)
                emits = int(re.search(r"emits: (\d+)", text)[1])
                assert emits == (0 if options.warm else declared if mode == "prelink" else reached)
                linked = int(re.search(r"shared bodies (\d+)", text)[1])
                assert linked == (declared if mode == "prelink" else 0)
                promoted = 0
                if mode == "promote":
                    faults, promoted = map(int, re.search(r"faults (\d+)   promoted (\d+)", text).groups())
                    assert faults == private and promoted == reached
                elif mode == "lazy":
                    assert private == cases * (1 if distinct else 4)
                else:
                    assert private == 0
                trials[mode].append({"wall_ms": round(elapsed, 2), "private_links": private,
                                     "parent_links": linked + promoted, "emissions": emits})
        summary = {m: {k: round(statistics.median(t[k] for t in ts), 2) for k in ts[0]}
                   for m, ts in trials.items()}
        report["workloads"][workload] = {"declared": declared, "reached": reached,
                                         "medians": summary, "trials": trials}
        print(workload, summary, file=sys.stderr, flush=True)
print(json.dumps(report, indent=2))

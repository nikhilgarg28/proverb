"""Measure the repository's Proverb test workloads through the public CLI."""
import argparse
import json
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]


def sample(proverb, manifest):
    start = time.perf_counter_ns()
    run = subprocess.run([proverb, "test", "--lib", "--dev-linker", "auto", "--timings",
                          "--manifest-path", manifest], check=True, text=True, capture_output=True)
    stages = {"wall_ms": (time.perf_counter_ns() - start) / 1e6}
    for name in ("test-link", "test-children", "test-startup-work"):
        match = re.search(rf"^\s*{name}\s+([\d.]+) ms", run.stderr, re.M)
        if match:
            stages[name] = float(match.group(1))
    return stages


def run(args):
    cases = [(ROOT / "linker", "    fn region_edges() {"),
             (ROOT / "examples/code-organization", "    fn new_is_zero() {")]
    for package, marker in cases:
        measurements = {"cold": [], "no_edit": [], "test_edit": []}
        for i in range(args.samples):
            with tempfile.TemporaryDirectory() as d:
                dest = Path(d)
                shutil.copytree(package / "src", dest / "src")
                manifest = dest / "Proverb.toml"
                shutil.copy(package / "Proverb.toml", manifest)
                measurements["cold"].append(sample(args.proverb, manifest))
                measurements["no_edit"].append(sample(args.proverb, manifest))
                lib = dest / "src/lib.prvb"
                source = lib.read_text()
                assert source.count(marker) == 1
                lib.write_text(source.replace(marker, marker + f"\n        assert({i}u32 == {i}u32);"))
                measurements["test_edit"].append(sample(args.proverb, manifest))
        print(json.dumps({"package": package.name, "runs": args.samples,
              "median_ms": {mode: {key: statistics.median(row[key] for row in rows if key in row)
                                   for key in sorted(set().union(*rows))}
                            for mode, rows in measurements.items()}}, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proverb")
    parser.add_argument("--samples", type=int, default=9)
    run(parser.parse_args())

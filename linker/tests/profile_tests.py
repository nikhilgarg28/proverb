"""Measure the repository's Proverb test workloads through the public CLI."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]


def sample(proverb, manifest, selection=()):
    start = time.perf_counter_ns()
    run = subprocess.run([proverb, "test", "--lib", "--dev-linker", "auto", "--timings",
                          "--manifest-path", manifest, *selection], check=True, text=True, capture_output=True)
    if selection:
        assert len(run.stdout.splitlines()) == 1 and run.stdout.rstrip().endswith(" ... ok"), run.stdout
    stages = {"wall_ms": (time.perf_counter_ns() - start) / 1e6}
    for name in ("test-link", "test-native-link", "test-children", "test-startup-work"):
        match = re.search(rf"^\s*{name}\s+([\d.]+) ms", run.stderr, re.M)
        if match:
            stages[name] = float(match.group(1))
    fallback = re.search(r"^dev linker fallback: (.*)$", run.stderr, re.M)
    if fallback:
        outcome = "system fallback: " + fallback[1]
    elif re.search(r"^\s*test-executable\s+1 reused", run.stderr, re.M):
        outcome = "cached runner"
    elif re.search(r"^\s*test-native-link\s+[\d.]+ ms", run.stderr, re.M):
        outcome = "native"
    else:
        outcome = "system path"
    cache = manifest.parent / "target/proverb-cache/v1"
    storage = {
        "linker_images": sum(path.stat().st_size for path in cache.glob("*/linked-modules/generation-*")),
        "driver_test_artifacts": sum(path.stat().st_size for path in cache.glob("*/test-artifacts/*")),
    }
    return stages, outcome, storage


def run(args):
    cases = [(ROOT / "linker", "region_edges"),
             (ROOT / "examples/code-organization", "new_is_zero")]
    for package, test_name in cases:
        marker = f"    fn {test_name}() {{"
        measurements = {"cold": [], "no_edit": [], "test_edit": [], "focused": []}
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
                measurements["focused"].append(sample(args.proverb, manifest, [test_name]))
        medians = {}
        outcomes = {}
        storage = {}
        for mode, samples in measurements.items():
            rows = [times for times, _, _ in samples]
            medians[mode] = {key: statistics.median(row[key] for row in rows if key in row)
                             for key in sorted(set().union(*rows))}
            outcomes[mode] = Counter(outcome for _, outcome, _ in samples)
            storage[mode] = {
                key: statistics.median(sizes[key] for _, _, sizes in samples)
                for key in samples[0][2]
            }
        print(json.dumps({"package": package.name, "runs": args.samples,
                          "link_outcomes": outcomes, "median_ms": medians,
                          "median_cache_bytes": storage}, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proverb")
    parser.add_argument("--samples", type=int, default=9)
    run(parser.parse_args())

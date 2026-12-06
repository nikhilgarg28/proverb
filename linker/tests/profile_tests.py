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


def sample(proverb, manifest, policy, selection=(), backend=None):
    start = time.perf_counter_ns()
    options = ["--backend", backend] if backend else []
    run = subprocess.run([proverb, "test", "--lib", "--dev-linker", policy, "--timings",
                          "--manifest-path", manifest, *options, *selection], text=True, capture_output=True)
    assert run.returncode == 0, run.stdout + run.stderr
    elapsed_ms = (time.perf_counter_ns() - start) / 1e6
    if selection:
        succeeded = [line.removeprefix("test ").removesuffix(" ... ok").rsplit("::", 1)[-1]
                     for line in run.stdout.splitlines() if line.endswith(" ... ok")]
        assert succeeded == list(selection), run.stdout
    stages = {"wall_ms": elapsed_ms}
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
    cache = manifest.parent / "target/proverb-cache"
    storage = {
        "linker_images": sum(path.stat().st_size for path in cache.glob("linked-v1/*/generation-*")),
        "driver_test_artifacts": sum(path.stat().st_size for path in cache.glob("v1/*/test-artifacts/*")),
    }
    return stages, outcome, storage


def run(args):
    cases = [
        (ROOT / "linker", "region_edges", "assert(fits_region(8u64, 4u64, 4u64));",
         lambda i: f"assert(fits_region(9u64, {i % 4 + 1}u64, 1u64));"),
        (ROOT / "examples/code-organization", "new_is_zero", "assert(counter.value() == 0u32);",
         lambda i: f"assert(counter.value() < {i + 1}u32);"),
    ]
    policies = ("auto", "system") if args.compare_system else ("auto",)
    reports = []
    for package, test_name, marker, edited in cases:
        results = {policy: {mode: [] for mode in ("cold", "no_edit", "test_edit", "focused")}
                   for policy in policies}
        for i in range(args.samples):
            order = policies if i % 2 == 0 else reversed(policies)
            for policy in order:
                measurements = results[policy]
                with tempfile.TemporaryDirectory() as d:
                    dest = Path(d)
                    shutil.copytree(package / "src", dest / "src")
                    manifest = dest / "Proverb.toml"
                    shutil.copy(package / "Proverb.toml", manifest)
                    measurements["cold"].append(sample(args.proverb, manifest, policy, backend=args.backend))
                    measurements["no_edit"].append(sample(args.proverb, manifest, policy, backend=args.backend))
                    lib = dest / "src/lib.prvb"
                    source = lib.read_text()
                    assert source.count(marker) == 1
                    lib.write_text(source.replace(marker, edited(i)))
                    measurements["test_edit"].append(sample(args.proverb, manifest, policy, backend=args.backend))
                    measurements["focused"].append(sample(args.proverb, manifest, policy, [test_name], args.backend))
        for policy, measurements in results.items():
            reports.append(report(package, policy, measurements, args.samples))
    print(json.dumps(reports, indent=2))


def report(package, policy, measurements, count):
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
    fallback = sum(n for counts in outcomes.values() for label, n in counts.items()
                   if label.startswith("system fallback:"))
    attempted = fallback + sum(counts["native"] for counts in outcomes.values())
    return {"package": package.name, "linker_policy": policy, "runs": count,
            "native_attempts": attempted, "system_fallbacks": fallback,
            "fallback_rate": fallback / attempted if attempted else None,
            "link_outcomes": outcomes, "median_ms": medians, "median_cache_bytes": storage}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proverb")
    parser.add_argument("--samples", type=int, default=9)
    parser.add_argument("--backend", choices=["c", "cranelift"])
    parser.add_argument("--compare-system", action="store_true",
                        help="interleave the same package and edits with the default system linker")
    run(parser.parse_args())

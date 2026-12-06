"""Measure an edit sequence and check every warm executable against a clean build."""
import argparse
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import tempfile
import time
import re

from gen import edit, generate


def build(tool, root, env, features, verify=False):
    timings = root / "times.json"
    image = root / "image"
    subprocess.run([tool, "build", *(["--verify-incremental"] if verify else []), "--backend", "cranelift", *features, "--timings-json", timings,
                    "-o", image], cwd=root, env=env, check=True, stdout=subprocess.DEVNULL)
    return json.loads(timings.read_text()), image


def run(args, directory):
    warm = directory / "warm"
    generate(warm, args.modules, args.functions)
    with (warm / "Proverb.toml").open("a") as manifest:
        manifest.write("\n[features]\nalternate = []\n")
    entry = warm / "src/main.prvb"
    source = entry.read_text().replace("fn main()", '#[cfg(not(feature = "alternate"))]\nfn main()')
    entry.write_text(source + '#[cfg(feature = "alternate")]\nfn main() -> u32 { 8u32 }\n')
    rng = random.Random(args.seed)
    scenarios = ["body", "helper", "struct", "signature", "shift", "reset"]
    sequence = ["cold", "noop", *scenarios, "cfg", "environment"]
    sequence.extend(rng.choices(scenarios, k=args.random_edits))
    results = []
    for scenario in sequence:
        env = os.environ.copy()
        if scenario == "environment":
            env["PROVERB_UNUSED_BENCHMARK_INPUT"] = "changed"
        if scenario in scenarios:
            edit(warm, scenario)
        features = ["--features", "alternate"] if scenario == "cfg" else []
        report, image = build(args.proverb, warm, env, features, args.verify_incremental)
        with tempfile.TemporaryDirectory(dir=directory) as fresh:
            clean = Path(fresh)
            shutil.copytree(warm / "src", clean / "src")
            shutil.copy(warm / "Proverb.toml", clean)
            _, reference = build(args.proverb, clean, env, features)
            if image.read_bytes() != reference.read_bytes():
                raise RuntimeError(f"warm/cold executable disagreement after {scenario}")
            actual = subprocess.run([image], capture_output=True)
            expected = subprocess.run([reference], capture_output=True)
            if (actual.returncode, actual.stdout, actual.stderr) != (
                    expected.returncode, expected.stdout, expected.stderr):
                raise RuntimeError(f"warm/cold execution disagreement after {scenario}")
        results.append({"edit": scenario, "total_ms": report["total_ms"], "stages": report["stages"]})
    tests = warm / "src/lib.prvb"
    tests.write_text("#[test] fn check_value() { assert(3u32 == 3u32); }\n")
    for label in ("test-cold", "test-noop", "test-environment"):
        env = os.environ.copy()
        if label == "test-environment":
            env["PROVERB_UNUSED_BENCHMARK_INPUT"] = "changed"
        start = time.perf_counter()
        proc = subprocess.run([args.proverb, "test", "--lib", "--timings"], cwd=warm, env=env,
                              check=True, text=True, capture_output=True)
        counters = re.findall(r"^\s*([\w-]+)\s+(\d+) reused, (\d+) recomputed", proc.stderr, re.M)
        results.append({"edit": label, "total_ms": 1000 * (time.perf_counter() - start),
                        "reuse": {s: [int(h), int(m)] for s, h, m in counters}})
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proverb", default="proverb")
    parser.add_argument("--modules", type=int, default=8)
    parser.add_argument("--functions", type=int, default=12)
    parser.add_argument("--random-edits", type=int, default=8)
    parser.add_argument("--verify-incremental", action="store_true")
    parser.add_argument("--seed", type=int, default=42)
    args = parser.parse_args()
    if args.modules < 6 or args.functions < 2:
        parser.error("edit scenarios require at least six modules and two functions")
    with tempfile.TemporaryDirectory() as tmp:
        run(args, Path(tmp))

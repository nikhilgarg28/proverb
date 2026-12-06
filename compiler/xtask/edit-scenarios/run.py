"""Measure an edit sequence and check every warm executable against a clean build."""
import argparse
import json
import hashlib
import os
import platform
from pathlib import Path
import random
import shutil
import subprocess
import tempfile
import time
import re

from gen import EDIT_MODULE, edit, generate

REJECTIONS = {
    "missing-name": ("P0100", "fn rejected() -> u32 { missing() }"),
    "wrong-type": ("P0200", "fn rejected() -> u32 { true }"),
    "false-contract": ("P0312", "fn rejected(x: u32) -> (r: u32) gives(@(r === x)) { 0u32 }"),
}


def rejection(tool, root, code, verify):
    image = root / "image"
    previous = image.read_bytes() if image.exists() else None
    flags = ["--verify-incremental"] if verify else []
    result = subprocess.run([tool, "build", "--json", *flags, "--backend", "cranelift", "-o", image],
                            cwd=root, text=True, capture_output=True)
    if result.returncode != 1:
        raise RuntimeError(f"expected compiler rejection, got {result.returncode}: {result.stderr}")
    diagnostics = [json.loads(line.replace(str(root) + os.sep, "")) for line in result.stdout.splitlines()]
    if code not in [d.get("code") for d in diagnostics]:
        raise RuntimeError(f"expected {code}, got {diagnostics}")
    if previous != (image.read_bytes() if image.exists() else None):
        raise RuntimeError("rejected build published an executable")
    return diagnostics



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
    for invalid in REJECTIONS:
        sequence.extend([invalid, "reset"])
    sequence.extend(rng.choices([*scenarios, *REJECTIONS], k=args.random_edits))
    sequence.append("reset")
    results = []
    for scenario in sequence:
        env = os.environ.copy()
        if scenario == "environment":
            env["PROVERB_UNUSED_BENCHMARK_INPUT"] = "changed"
        if scenario in scenarios:
            edit(warm, scenario)
        features = ["--features", "alternate"] if scenario == "cfg" else []
        if scenario in REJECTIONS:
            edit(warm, "reset")
            with (warm / f"src/m{EDIT_MODULE}.prvb").open("a") as module:
                module.write(REJECTIONS[scenario][1] + "\n")
        with tempfile.TemporaryDirectory(dir=directory) as fresh:
            clean = Path(fresh)
            shutil.copytree(warm / "src", clean / "src")
            shutil.copy(warm / "Proverb.toml", clean)
            if scenario in REJECTIONS:
                code, _ = REJECTIONS[scenario]
                warm_errors = rejection(args.proverb, warm, code, args.verify_incremental)
                cold_errors = rejection(args.proverb, clean, code, False)
                if warm_errors != cold_errors:
                    raise RuntimeError(f"diagnostics differ after {scenario}: {warm_errors} vs {cold_errors}")
                results.append({"edit": scenario, "diagnostics": warm_errors})
                continue
            report, image = build(args.proverb, warm, env, features, args.verify_incremental)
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
    if args.record:
        history = []
        for result in results:
            row = {k: v for k, v in result.items() if k not in ("stages", "diagnostics")}
            row["recomputed"] = {}
            row["hit_work_ms"] = {}
            for stage in result.get("stages", []):
                name = stage["stage"]
                if "recomputed" in stage:
                    row["recomputed"][name] = row["recomputed"].get(name, 0) + stage["recomputed"]
                if "hit_work_ms" in stage:
                    row["hit_work_ms"][name] = row["hit_work_ms"].get(name, 0) + stage["hit_work_ms"]
            if "diagnostics" in result:
                row["codes"] = [d["code"] for d in result["diagnostics"]]
            history.append(row)
        revision = subprocess.check_output(["git", "-C", Path(__file__).resolve().parent,
                                            "rev-parse", "HEAD"], text=True).strip()
        tool = shutil.which(args.proverb)
        with open(tool, "rb") as binary:
            compiler_hash = hashlib.file_digest(binary, "sha256").hexdigest()
        record = {"version": 1, "compiler_sha256": compiler_hash, "revision": revision, "platform": platform.platform(),
                  "modules": args.modules, "functions": args.functions, "seed": args.seed,
                  "verify_incremental": args.verify_incremental, "scenarios": history}
        with args.record.open("a") as output:
            output.write(json.dumps(record, separators=(",", ":")) + "\n")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proverb", default="proverb")
    parser.add_argument("--modules", type=int, default=8)
    parser.add_argument("--functions", type=int, default=12)
    parser.add_argument("--random-edits", type=int, default=8)
    parser.add_argument("--verify-incremental", action="store_true")
    parser.add_argument("--record", type=Path, help="append a versioned JSONL history record")
    parser.add_argument("--seed", type=int, default=42)
    args = parser.parse_args()
    if args.modules < 6 or args.functions < 2:
        parser.error("edit scenarios require at least six modules and two functions")
    with tempfile.TemporaryDirectory() as tmp:
        run(args, Path(tmp))

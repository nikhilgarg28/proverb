"""Check one example package and measure fresh compilations and native execution."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
from statistics import median
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def run(*cmd, env=None):
    subprocess.run(cmd, cwd=ROOT, check=True, stdout=sys.stderr, env=env)


def compile_sample(driver, source, mode, work, *, sysroot=None):
    report = work / "timings.json"
    exe = work / mode
    command = ["check"] if mode == "check" else ["build", "--profile", mode, "-o", exe]
    run(
        driver, *command, "--manifest-path", source / "Proverb.toml",
        "--bin", source.name, "--threads", "1", "--timings-json", report,
        env=None if sysroot is None else {**os.environ, "PROVERB_SYSROOT": str(sysroot)},
    )
    if mode != "check":
        run(exe)
    return json.loads(report.read_text())


def measure(driver, package, samples, work):
    case = json.loads((package / "bench.json").read_text())
    if len(case["expected"]) != 4 or case["input"] < 3:
        raise ValueError("the harness needs four answers for descending unsigned inputs")
    if case["calls"] <= 0 or case["calls"] % 4:
        raise ValueError("the call count must be a positive multiple of four")
    run(driver, "test", "--manifest-path", package / "Proverb.toml", "--", "--require-match")

    # A fresh process can still reuse checked bodies in target/. Copy sources
    # outside the timer, including sibling packages for path dependencies.
    builds = {mode: [] for mode in ("check", "dev", "rebuild", "release")}
    for _ in range(samples):
        for mode in ("check", "dev", "release"):
            with tempfile.TemporaryDirectory(dir=work) as tmp:
                shutil.copytree(
                    HERE, tmp, dirs_exist_ok=True,
                    ignore=shutil.ignore_patterns("target", "__pycache__"),
                )
                source = Path(tmp) / package.name
                builds[mode].append(compile_sample(driver, source, mode, work))
                if mode == "dev":
                    builds["rebuild"].append(compile_sample(driver, source, mode, work))

    # Link the same program without its launcher to the existing runtime harness.
    # This build and the harness link are outside both sets of measurements.
    obj = work / "bench.o"
    harness = work / "harness"
    run(
        driver, "build", package, "--bin", package.name, "--profile", "release",
        "--emit", "obj", "-o", obj,
    )
    run(os.environ.get("CC", "cc"), "-O3", ROOT / "perf/runtime/harness.c", obj, "-o", harness)
    args = [case["calls"], case["input"], *case["expected"]]
    runtime = [
        json.loads(subprocess.check_output([harness, *map(str, args)]))
        for _ in range(samples)
    ]
    cpu = platform.machine()
    for line in Path("/proc/cpuinfo").read_text().splitlines():
        if line.startswith("model name"):
            cpu = line.partition(":")[2].strip()
            break
    return {
        "package": package.name,
        "workload": case,
        "revision": subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True
        ).strip(),
        "driver_sha256": hashlib.sha256(driver.read_bytes()).hexdigest(),
        "host": platform.platform(),
        "cpu": cpu,
        "compile": builds,
        "runtime": runtime,
        "median_ms": {k: median(r["total_ms"] for r in v) for k, v in builds.items()},
        "median_ns_per_call": median(r["seconds"] * 1e9 / r["calls"] for r in runtime),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", choices=sorted(p.parent.name for p in HERE.glob("*/bench.json")))
    parser.add_argument("--proverb", type=Path, default=ROOT / "compiler/target/release/proverb")
    parser.add_argument("--samples", type=int, default=5)
    parser.add_argument("--json", action="store_true", help="include all stage and runtime samples")
    args = parser.parse_args()
    if args.samples < 1:
        parser.error("use a positive sample count")
    with tempfile.TemporaryDirectory() as tmp:
        result = measure(args.proverb.resolve(), HERE / args.package, args.samples, Path(tmp))
    if args.json:
        print(json.dumps(result, indent=2))
    else:
        print(f"{args.package} — {result['workload']['workload']} ({args.samples} samples, median)")
        for mode, ms in result["median_ms"].items():
            print(f"{mode:>10} {ms:9.2f} ms")
        print(f"   runtime {result['median_ns_per_call']:9.1f} ns/call (release)")


if __name__ == "__main__":
    main()

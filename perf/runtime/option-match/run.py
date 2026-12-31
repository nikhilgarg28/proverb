#!/usr/bin/env python3
"""Build both profiles and time their three Option matches on the host."""

import argparse
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PAYLOADS = ("ptr", "u32", "bool")
PROFILES = ("dev", "release")
LAYOUTS = (
    "Option<bool>", "Color", "Option<u8>", "Option<char>",
    "Option<NonZero<u32>>", "Option<NonZero<u64>>",
    "Event", "Result<u32, Never>", "Padded", "Option<Ptr<u8>>", "Option<u32>",
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proverb", type=Path, help="use an explicitly built compiler")
    parser.add_argument("--backend", default="cranelift", choices=("c", "cranelift", "llvm"))
    args = parser.parse_args()
    driver = [args.proverb.resolve()] if args.proverb else [
        Path.home() / ".local/bin/qcargo", "run", "--release", "--quiet",
        "-p", "proverb-driver", "--",
    ]
    cc = [os.environ.get("CC", "cc"), "-O3"]
    if sys.platform == "darwin":
        cc.append("-D_DARWIN_C_SOURCE")
    scratch = ROOT / "target"
    scratch.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch, prefix="option-match-") as tmp:
        work = Path(tmp)
        env = {**os.environ, "JOB_LOCAL": "1", "PROVERB_DAEMON_IDLE": "0",
               "PROVERB_CACHE_DIR": str(work / "cache")}

        def build(source, profile, index):
            obj = work / f"{source}-{profile}-{index}.o"
            timings = obj.with_suffix(".json")
            subprocess.run(driver + [
                "build", HERE / f"{source}.prvb", "--profile", profile, "--backend",
                args.backend, "--no-cache", "--emit=obj", "--timings-json", timings, "-o", obj,
            ], cwd=ROOT / "compiler", env=env, check=True, stdout=subprocess.DEVNULL)
            return obj, json.loads(timings.read_text())["total_ms"]

        report = {"backend": args.backend, "layouts": {}, "builds": {}, "runtime": {}}
        # Query both profiles before timing the builds, including standard-library setup.
        for profile in PROFILES:
            obj, _ = build("layout", profile, 0)
            exe = work / "layout"
            subprocess.run(cc + [
                "-DOPTION_LAYOUT", HERE / "entry.c", HERE.parent / "harness.c",
                obj, "-o", exe,
            ], check=True)
            report["layouts"][profile] = {
                name: [int(subprocess.check_output([exe, "--one", str(2 * j + k)]))
                       for k in range(2)]
                for j, name in enumerate(LAYOUTS)
            }

        for index in range(5):
            for profile in PROFILES:
                obj, total_ms = build("options", profile, index)
                text_size = int(subprocess.check_output(["size", obj]).splitlines()[-1].split()[0])
                report["builds"].setdefault(profile, []).append({
                    "total_ms": total_ms, "object_bytes": obj.stat().st_size, "text_segment_bytes": text_size,
                })

        executables = {}
        for profile in PROFILES:
            for payload in PAYLOADS:
                label = f"{profile}-{payload}"
                exe = work / label
                subprocess.run(cc + [
                    f"-DOPTION_ENTRY=bench_{payload}", HERE / "entry.c",
                    HERE.parent / "harness.c", work / f"options-{profile}-4.o", "-o", exe,
                ], check=True)
                executables[label] = exe
                report["runtime"][label] = []

        def time(exe, calls):
            return json.loads(subprocess.check_output([
                exe, str(calls), "7", "1", "0", "1", "0",
            ]))

        for exe in executables.values():
            time(exe, 2_000_000)
        rng = random.Random(212)
        labels = list(executables)
        for _ in range(9):
            rng.shuffle(labels)
            for label in labels:
                report["runtime"][label].append(time(executables[label], 50_000_000))

        print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()

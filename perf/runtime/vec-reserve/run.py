"""Run inside a queued Linux job with cargo, LLVM and rustc available.

A fresh process runs 32 batches to amortize startup. Each batch includes
allocation, a million pushes, length, endpoint and checksum checks, and release.
"""
from pathlib import Path
import random
import statistics
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
COMPILER = HERE.parents[2] / "compiler"


def run(*args):
    subprocess.run(args, cwd=COMPILER, check=True)


def main():
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        work = Path(tmp)
        source = (HERE / "push.prvb").read_text()
        reserve = "    v.reserve(1000000).or_abort();\n"
        assert source.count(reserve) == 1
        control = work / "plain.prvb"
        control.write_text(source.replace(reserve, ""))
        for name, path in [("plain", control), ("reserve", HERE / "push.prvb")]:
            run("cargo", "run", "-q", "-p", "proverb-driver", "--bin", "proverb",
                "--", "build", path, "--profile", "release", "--backend", "llvm",
                "-o", work / name)
        run("cc", "-O3", "-c", HERE / "alloc.c", "-o", work / "alloc.o")
        run("rustc", "-O", HERE / "push.rs", "-C", f"link-arg={work / 'alloc.o'}",
            "-C", "link-arg=-Wl,--wrap=malloc", "-o", work / "rust")
        samples = {name: [] for name in ("plain", "reserve", "rust")}
        for name in samples:
            run(work / name)
        rng = random.Random(216)
        for _ in range(9):
            for name in rng.sample(list(samples), len(samples)):
                start = time.perf_counter_ns()
                run(work / name)
                samples[name].append((time.perf_counter_ns() - start) / 32e6)
        for name, times in samples.items():
            print(name, "median ms per million", statistics.median(times), times)


if __name__ == "__main__":
    main()

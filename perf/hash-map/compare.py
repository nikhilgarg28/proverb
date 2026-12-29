"""Compare complete processes, including construction and destruction, with Rust std."""

import argparse
from pathlib import Path
import re
from statistics import median
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter

HERE = Path(__file__).resolve().parent
STD = HERE.parents[1] / "std"


def render(extension, n, passes, rounds, misses, mixed):
    source = (HERE / ("bench." + extension)).read_text()
    one_pass = n if misses else n * (n - 1) // 2
    if mixed:
        # Even indices contribute their value and odd indices contribute one.
        evens = (n + 1) // 2
        one_pass = evens * (evens - 1) + n // 2
    expected = ((n + passes * one_pass) * rounds) % (1 << 64)
    for name, value in (("n", n), ("passes", passes), ("rounds", rounds)):
        source, count = re.subn(rf"\b{name} = \d+u64", f"{name} = {value}u64", source)
        if count != 1:
            raise ValueError(f"missing or duplicate parameter {name}")
    if source.count("passes, false, false") != 1 or source.count("137436921856u64") != 1:
        raise ValueError("benchmark template changed")
    source = source.replace("passes, false, false", f"passes, {misses}, {mixed}".lower())
    return source.replace("137436921856u64", f"{expected}u64")


def build(directory, args, passes, rounds, misses, mixed):
    for ext in ("rs", "prvb"):
        (directory / ("bench." + ext)).write_text(
            render(ext, args.size, passes, rounds, misses, mixed)
        )
    rust = directory / "rust"
    subprocess.run(
        ["rustc", "--edition=2021", "-O", directory / "bench.rs", "-o", rust],
        check=True,
    )
    result = subprocess.run(
        [args.proverb, "build", directory / "bench.prvb", "--std", STD,
         "--backend", "llvm", "--profile", "release"],
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    built = re.search(r"^Built (.+) \(llvm / release\)$", result.stdout, re.MULTILINE)
    if result.returncode or not built:
        raise RuntimeError(result.stdout)
    return Path(built[1]), rust


def time_pair(pair, samples):
    times = ([], [])
    for i in range(samples + 1):
        for j in (i % 2, 1 - i % 2):
            start = perf_counter()
            subprocess.run([pair[j]], check=True)
            if i:
                times[j].append((perf_counter() - start) * 1000)
    return tuple(map(median, times))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proverb", default="proverb")
    parser.add_argument("--size", type=int, default=65536)
    parser.add_argument("--samples", type=int, default=7)
    args = parser.parse_args()
    n = args.size
    if n <= 0 or n & (n - 1) or args.samples <= 0:
        parser.error("size must be a power of two and samples must be positive")
    print(f"{n} keys, {args.samples} samples, median milliseconds")
    print("workload      rounds  passes   Proverb      Rust   ratio")
    for name, passes, rounds, misses, mixed in (
        ("growth", 0, max(1, 2**21 // n), False, False),
        ("hits", max(1, 2**22 // n), 1, False, False),
        ("misses", max(1, 2**22 // n), 1, True, False),
        ("mixed", max(1, 2**22 // n), 1, False, True),
    ):
        with TemporaryDirectory() as tmp:
            pair = build(Path(tmp), args, passes, rounds, misses, mixed)
            p, r = time_pair(pair, args.samples)
            print(f"{name:12} {rounds:7} {passes:7} {p:9.2f} {r:9.2f} {p / r:6.2f}",
                  flush=True)


if __name__ == "__main__":
    main()

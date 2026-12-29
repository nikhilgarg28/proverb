"""Compare complete processes, including construction and destruction, with Rust std."""

import argparse
from pathlib import Path
import re
import secrets
from statistics import median
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter

HERE = Path(__file__).resolve().parent
STD = HERE.parents[1] / "std"


def render(extension, n, passes, rounds, misses, mixed, kind="scalar", keys=None):
    source = (HERE / ("bench." + extension)).read_text()

    def replace(old, new):
        nonlocal source
        if source.count(old) != 1:
            raise ValueError(f"benchmark template changed at {old}")
        source = source.replace(old, new)

    if keys is not None and extension == "prvb":
        replace("HashMap::new()", f"HashMap::with_keys({keys[0]}u64, {keys[1]}u64)")
    if kind == "pair":
        replace("fn key(i: u64) -> u64", "fn key(i: u64) -> (u64, u64)")

        suffix = "u64" if extension == "prvb" else ""
        value = f"i.wrapping_mul(11400714819323198485{suffix})"
        replace(value, f"(i >> 8, {value})")
        if extension == "prvb":
            replace("HashMap<u64, u64, Malloc>", "HashMap<(u64, u64), u64, Malloc>")
            replace("i >> 8,", "i >> 8u32,")
    if kind == "loaded":
        # n is three times a power of two. The stride is coprime to n.
        replace("40503", "40501")
        replace("& n.wrapping_sub(1)", "% n")
    if kind == "churn":
        if extension == "prvb":
            replace(
                "checksum = checksum.wrapping_add(m.get(&q).unwrap_or(1u64));",
                """let old = match m.remove(&q) { Some(x) => x, None => std::ops::abort() };
            let fresh = m.try_insert(q, old).or_abort();
            if fresh.is_some() {
                m.deinit();
                return 0;
            }
            checksum = checksum.wrapping_add(old);""")
        else:
            replace(
                "checksum = checksum.wrapping_add(m.get(&q).copied().unwrap_or(1));",
                """let old = m.remove(&q).unwrap();
            assert!(m.insert(q, old).is_none());
            checksum = checksum.wrapping_add(old);""")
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


def build(directory, args, size, passes, rounds, misses, mixed, kind):
    for ext in ("rs", "prvb"):
        (directory / ("bench." + ext)).write_text(
            render(ext, size, passes, rounds, misses, mixed, kind, args.keys)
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
    parser.add_argument("--keyed", action="store_true",
                        help="supply a fresh 128-bit benchmark key to Proverb at build time")
    parser.add_argument("--extended", action="store_true",
                        help="also test pair keys, 75 percent load and removal/reinsertion")
    parser.add_argument("--only", choices=["growth", "hits", "misses", "mixed", "pair", "loaded", "churn"])
    args = parser.parse_args()
    args.keys = (secrets.randbits(64), secrets.randbits(64)) if args.keyed else None
    n = args.size
    if n <= 0 or n & (n - 1) or args.samples <= 0:
        parser.error("size must be a power of two and samples must be positive")
    if args.extended or args.only in ("loaded", "pair", "churn"):
        if n < 2:
            parser.error("extended workloads need at least two keys")
    print("Proverb:", "SipHash-1-3 with a build-time test key" if args.keyed else "deterministic")
    print(f"{args.samples} samples, median milliseconds")
    print("workload        keys  rounds  passes   Proverb      Rust   ratio")
    cases = [
        ("growth", 0, max(1, 2**21 // n), False, False),
        ("hits", max(1, 2**22 // n), 1, False, False),
        ("misses", max(1, 2**22 // n), 1, True, False),
        ("mixed", max(1, 2**22 // n), 1, False, True),
    ]
    if args.extended or args.only:
        cases.extend([
            ("pair", max(1, 2**22 // n), 1, False, True),
            ("loaded", max(1, 2**22 // (3 * n // 2)), 1, False, True),
            ("churn", max(1, 2**20 // n), 1, False, False),
        ])
    for name, passes, rounds, misses, mixed in cases:
        if args.only and name != args.only:
            continue
        size = 3 * n // 2 if name == "loaded" else n
        with TemporaryDirectory() as tmp:
            pair = build(Path(tmp), args, size, passes, rounds, misses, mixed, name)
            p, r = time_pair(pair, args.samples)
            print(f"{name:12} {size:7} {rounds:7} {passes:7} {p:9.2f} {r:9.2f} {p / r:6.2f}",
                  flush=True)


if __name__ == "__main__":
    main()

"""Check whether removing per-iteration bounds tests helps other applications."""
import argparse
import ctypes as ct
import os
from pathlib import Path
import random
import tempfile
import zlib

import bench
from bench import CAP, HERE, command, load
from json_match import compile_trials

BASE = "60832a6a9d25407a70ba66acc92e5b752231e6e9"
CASES = {"map": "boundmap", "inflate": "ordered", "deflate": "indexed"}


def controls(root, driver, repeats):
    peers = bench.peers(root)
    probe = root / "probe/adapter"
    # dlopen may reuse an already loaded library for the same absolute path.
    # Keep the trial objects separate from the normal suite checked above.
    trial = root / "trials"
    trial.mkdir()
    for key in CASES:
        (trial / f"{key}.prvb").write_bytes((root / f"{key}.prvb").read_bytes())
    # Use the same frontend, ABI adapter and LLVM for both sides.
    (trial / "indexed.prvb").write_text((trial / "deflate.prvb").read_text())
    before = "\n".join(command("git", "show", f"{BASE}:perf/runtime/streams/{key}.prvb",
                               cwd=HERE) for key in ("word", "adler", "prefix", "deflate"))
    (trial / "deflate.prvb").write_text(before)
    for key in ("map", "inflate"):
        (trial / f"{CASES[key]}.prvb").write_text((trial / f"{key}.prvb").read_text())
    command("patch", "-p0", "--batch", "--fuzz=0", "-i", HERE / "bounds.patch", cwd=trial)
    compile_trials(trial, driver, probe, [*CASES, *CASES.values()], repeats, 461)
    for key, name in CASES.items():
        old = peers[key]
        peers[key] = {"baseline": (load(trial / f"{key}.so"), 0),
                      "proverb": (load(trial / f"{name}.so"), 0)}
        if key == "map":
            peers[key].update({k: old[k] for k in ("rust", "gcc")})
    return peers


def identical(encoders, files):
    x, y = ct.create_string_buffer(CAP), ct.create_string_buffer(CAP)
    rng = random.Random(461)
    extra = [rng.randbytes(n) for n in (0, 1, 257, 65535, 65536, 900001, 1048576)]
    for data in [*files.values(), *extra]:
        x[:len(data)] = data
        for mode in (0, 1):
            results = []
            for fn, _ in encoders.values():
                size = fn(x, y, len(data), CAP, mode)
                assert size <= CAP
                results.append(y[:size])
            assert results[0] == results[1]
            assert zlib.decompress(results[0], 15 if mode else -15) == data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--driver", type=Path, required=True)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--rounds", type=int, default=21)
    parser.add_argument("--repeat-rounds", type=int, default=31)
    parser.add_argument("--compile-rounds", type=int, default=5)
    parser.add_argument("--trials", type=int, default=250)
    args = parser.parse_args()
    if not __debug__ or min(args.rounds, args.repeat_rounds, args.compile_rounds, args.trials) < 1:
        parser.error("enable assertions and use positive counts")
    files, docs, maps = bench.corpus(args.cache)
    args.out.mkdir(parents=True)
    with tempfile.TemporaryDirectory(dir=args.out) as temp:
        root = Path(temp).resolve()
        driver = args.driver.resolve()
        bench.build(root, driver)
        # Check the normal suite and both source paths before swapping controls.
        normal = bench.peers(root)
        bench.check(normal)
        bench.check({k: {"proverb": v["scalar"]} if "scalar" in v else v for k, v in normal.items()})
        peers = controls(root, driver, args.compile_rounds)
        (root / "trials/compile.csv").replace(args.out / "compile.csv")
        bench.check(peers)
        bench.differential(peers, args.trials)
        identical(peers["deflate"], files)
        os.sched_setaffinity(0, {args.cpu})
        with (args.out / "runtime.csv").open("w") as stream:
            bench.measure({k: peers[k] for k in CASES}, files, docs, maps, args.rounds, stream)
        with (args.out / "repeat.csv").open("w") as stream:
            variants = {k: {n: peers[k][n] for n in ("baseline", "proverb")} for k in reversed(CASES)}
            bench.measure(variants, dict(reversed(list(files.items()))), docs, maps,
                          args.repeat_rounds, stream)


if __name__ == "__main__":
    main()

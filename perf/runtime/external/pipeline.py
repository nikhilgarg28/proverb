"""Private u32 slice benchmarks for the shared pipeline, with independent assembly."""
import argparse
import csv
import ctypes
import json
import os
from pathlib import Path
import sys
import tempfile

import run
import portable
from run import HERE, command

# Length, number of fused stages, promoted aggregates, hoisted instructions.
CASES = dict(chain=(4093, 2, 0, 0), fields=(4081, 1, 1, 0), small=(4013, 1, 1, 0),
             bias=(4079, 1, 0, 2), filled=(4096, 1, 0, 0), layers=(6144, 3, 0, 0),
             combination=(4096, 2, 1, 2), weighted=(6011, 1, 0, 0),
             lookup=(8192, 1, 0, 0), table=(2048, 1, 0, 0), sparse=(3072, 1, 0, 0))
MASK = 2**32 - 1


def reference(name, x):
    if name in portable.HOLDOUTS:
        return portable.reference(name, x)
    if name == "weighted":
        return (109 + sum((a & 65535) * 65537 for a in x)) & MASK
    if name == "sparse":
        return (x[2] + sum(x[a & 4095] * 127 for a in x if (a & 4095) < len(x))) & MASK
    if name == "table":
        return (x[0] + sum(x[a & 2047] >> 11 for a in x)) & MASK
    if name == "lookup":
        return sum(x[a >> 19] >> 11 for a in x) & MASK
    if name == "chain":
        return sum((a >> 16) * 13 for a in x) & MASK
    if name == "fields":
        return sum((a >> 16) ^ (a & 65535) for a in x) & MASK
    if name == "small":
        return sum((a >> 23) * (a & 511) for a in x) & MASK
    if name == "bias":
        return sum(a ^ ((x[0] >> 16) * 13) for a in x) & MASK
    if name == "filled":
        return sum(x[a & 4095] * 13 for a in x) & MASK
    if name == "layers":
        return (17 + sum(((a >> 15) * 37) ^ (a >> 15) for a in x)) & MASK
    if name == "combination":
        return sum(((a >> 16) + (a & 65535)) ^ x[5] ^ x[17] for a in x) & MASK
    raise ValueError(name)


def build(root, compiler, args, name):
    holdout = name in portable.HOLDOUTS
    n = portable.HOLDOUTS[name] if holdout else CASES[name][0]
    core, ir = root / "core.json", root / "ir.json"
    core.write_text(command(args.driver, "elab", HERE / f"{name}.prvb", "--core"))
    ir.write_text(json.dumps(json.loads(command(args.driver, "erase", core), object_hook=run.integers)))
    bins = {}
    builds = ["before", "proverb", "hand"]
    if args.address_control and name in ("filled", "lookup", "table", "sparse"):
        builds.append("byte_offsets")
    for key in builds:
        obj = root / f"{key}.o"
        if key in ("hand", "byte_offsets"):
            peer = "holdouts.S" if holdout else "pipeline.S"
            flags = ["-DBYTE_OFFSETS"] if key == "byte_offsets" else []
            command("cc", "-c", HERE / peer, "-o", obj, f"-D{name}", f"-DN={n}", *flags)
        else:
            # Holdouts include intentional rejections (see portable.py).
            mode = key if holdout and key == "proverb" else f"pipeline-{key}"
            stats = [] if holdout else [str(k) for k in CASES[name][1:]]
            command(compiler, ir, obj, "32", "1", "native", str(n), mode, *stats)
        if args.assembly_dir:
            assembly = command("objdump", "-Mintel", "-d", "--no-show-raw-insn", obj)
            (args.assembly_dir / f"{name}-{key}.s").write_text(assembly)
        so = root / f"{key}.so"
        command("cc", "-O3", "-shared", "-fPIC", "-Wl,-Bsymbolic", "-DSINGLE", HERE / "repeat.c",
                obj, "-o", so)
        fn = ctypes.CDLL(str(so)).repeat
        fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint]
        fn.restype = ctypes.c_uint64
        bins[key] = fn
    return bins


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--only", nargs="+", choices=[*CASES, *portable.HOLDOUTS])
    group.add_argument("--holdouts", action="store_true")
    parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    parser.add_argument("--rounds", type=int, default=25)
    parser.add_argument("--assembly-dir", type=Path)
    parser.add_argument("--address-control", action="store_true",
                        help="compare explicit byte offsets with scaled gather addressing")
    args = parser.parse_args()
    args.only = args.only or list(portable.HOLDOUTS if args.holdouts else CASES)
    if args.rounds < 0 or not {"avx512f", "avx512bw"} <= set(Path("/proc/cpuinfo").read_text().split()):
        parser.error("need AVX-512F/BW and nonnegative rounds")
    if args.assembly_dir:
        args.assembly_dir.mkdir(parents=True, exist_ok=True)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["name", "build", "calls", "answer", "median_ns",
                     *(f"r{i+1}_ns" for i in range(args.rounds))])
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        compiler = run.adapter(root / "probe", portable=True)
        jobs = {}
        for name in args.only:
            case = root / name
            case.mkdir()
            jobs[name] = build(case, compiler, args, name)
        os.sched_setaffinity(0, {args.cpu})
        for name, bins in jobs.items():
            n = portable.HOLDOUTS[name] if name in portable.HOLDOUTS else CASES[name][0]
            array = ctypes.c_uint32 * n
            for i, (x, _) in enumerate(run.cases("crest", n)):
                data = array(*x)
                expected = reference(name, x)
                for key, fn in bins.items():
                    if fn(data, None, 1) != expected or list(data) != x:
                        raise ValueError(f"{name} {key} failed on input {i}")
            print(f"Checked {name} on {i+1} arrays for {len(bins)} binaries", file=sys.stderr)
            if args.rounds:
                run.time_calls(name, bins, args.rounds, writer, data, None, expected)


if __name__ == "__main__":
    main()

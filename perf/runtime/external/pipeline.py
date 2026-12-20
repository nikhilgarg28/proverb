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
from run import HERE, command

# Length, number of fused stages, promoted aggregates, hoisted instructions.
CASES = dict(chain=(4093, 2, 0, 0), fields=(4081, 1, 1, 0), small=(4013, 1, 1, 0),
             bias=(4079, 1, 0, 2), filled=(4096, 1, 0, 0), layers=(6144, 3, 0, 0),
             combination=(4096, 2, 1, 2), weighted=(6011, 1, 0, 0),
             lookup=(8192, 1, 0, 0), table=(2048, 0, 0, 0))
MASK = 2**32 - 1


def reference(name, x):
    if name == "weighted":
        return (109 + sum((a & 65535) * 65537 for a in x)) & MASK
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
    n, stages, promoted, hoisted = CASES[name]
    core, ir = root / "core.json", root / "ir.json"
    core.write_text(command(args.driver, "elab", HERE / f"{name}.prvb", "--core"))
    ir.write_text(json.dumps(json.loads(command(args.driver, "erase", core), object_hook=run.integers)))
    bins = {}
    for key in ("before", "proverb", "hand"):
        obj = root / f"{key}.o"
        if key == "hand":
            command("cc", "-c", HERE / "pipeline.S", "-o", obj, f"-D{name}", f"-DN={n}")
        else:
            command(compiler, ir, obj, "32", "1", "native", str(n), f"pipeline-{key}",
                    str(stages), str(promoted), str(hoisted))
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
    parser.add_argument("--only", nargs="+", choices=CASES, default=list(CASES))
    parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    parser.add_argument("--rounds", type=int, default=25)
    parser.add_argument("--assembly-dir", type=Path)
    args = parser.parse_args()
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
            n = CASES[name][0]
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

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
# An empty plan tuple leaves the ordinary release policy in control.
WORKLOADS = dict(moments=(4096, 1, 0, 0), framing=(4097, 1, 0, 0),
                 words=(8192, 1, 0, 0), drawdown=(4093, 1, 0, 0),
                 routes=(16384,), frequency=(4096,))
CASES.update(WORKLOADS)
MASK = 2**32 - 1


def reference(name, x):
    if name in portable.HOLDOUTS:
        return portable.reference(name, x)
    if name == "moments":
        values = [v & 4095 for v in x]
        return (sum(v*v for v in values) + (sum(values) >> 3)) & MASK
    if name == "framing":
        return next((i for i, v in enumerate(x) if v >= 0xffff0000), len(x))
    if name == "words":
        occupied = [v % 256 > 32 for v in x]
        return sum(b and not a for a, b in zip([False] + occupied, occupied))
    if name == "drawdown":
        from itertools import accumulate
        prices = [v // 256 for v in x]
        return max(a-b for a, b in zip(accumulate(prices, max), prices))
    if name == "routes":
        node = 0
        for _ in x:
            node = x[node % len(x)]
        return node
    if name == "frequency":
        from collections import Counter
        return sum(n*n for n in Counter(v >> 26 for v in x).values())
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


def stress(name, n):
    if name == "framing":
        for i in (0, n//2, n-1):
            row = [0] * n
            row[i] = MASK
            yield f"hit{i}", row
        yield "absent", [0] * n
    elif name == "routes":
        yield "sequential", [(i+1) % n for i in range(n)]
    else:
        yield "constant", [MASK] * n
        yield "alternating", [MASK if i%2 else 0 for i in range(n)]


def inputs(name, n):
    if name == "framing":
        for i in (0, 1, 15, 16, n//2, n-2, n-1):
            row = [0xfffeffff] * n
            row[i] = 0xffff0000
            yield row
    if name == "words":
        yield [32, 33] * (n//2)
        yield [33, 32] * (n//2)
    if name == "routes":
        yield [(i+1) % n for i in range(n)]
    for x, _ in run.cases("crest", n):
        yield x


def build(root, compiler, args, name):
    holdout = name in portable.HOLDOUTS
    n = portable.HOLDOUTS[name] if holdout else CASES[name][0]
    core, ir = root / "core.json", root / "ir.json"
    core.write_text(command(args.driver, "elab", HERE / f"{name}.prvb", "--core"))
    ir.write_text(json.dumps(json.loads(command(args.driver, "erase", "--plan", "facts", core), object_hook=run.integers)))
    bins = {}
    direct = HERE / "direct" / f"{name}.prvb"
    builds = ["before", "proverb", "hand"]
    if args.read_control and not holdout and len(CASES[name]) > 1:
        builds.append("omit-readable")
    if args.languages:
        builds.extend(["c", "rust"])
    if args.address_control and name in ("filled", "lookup", "table", "sparse"):
        builds.append("byte_offsets")
    if args.single_pass and direct.exists():
        builds.append("single-pass")
    for key in builds:
        obj = root / f"{key}.o"
        if key == "single-pass":
            other = root / "direct.json"
            core.write_text(command(args.driver, "elab", direct, "--core"))
            other.write_text(json.dumps(json.loads(command(args.driver, "erase", "--plan", "facts", core),
                                                  object_hook=run.integers)))
            for cpu in ["native", "x86-64", "x86-64-v3"]:
                candidate = obj if cpu == "native" else root / f"direct-{cpu}.o"
                staged = root / "proverb.o" if cpu == "native" else root / f"staged-{cpu}.o"
                if cpu != "native":
                    command(compiler, ir, staged, "32", "1", cpu, str(n), "proverb")
                command(compiler, other, candidate, "32", "1", cpu, str(n), "proverb")
                print(f"{name} {cpu} identical objects: {staged.read_bytes() == candidate.read_bytes()}",
                      file=sys.stderr)
        elif key == "c":
            command("cc", "-c", "-O3", "-fPIC", "-march=native", f"-D{name}", f"-DN={n}",
                    HERE / "pipeline.c", "-o", obj)
        elif key == "rust":
            command("rustc", HERE / "pipeline.rs", "--cfg", name, "--edition=2024",
                    "--crate-type=lib", "-Copt-level=3", "-Ctarget-cpu=native", "-Cpanic=abort",
                    "-Ccodegen-units=1", "-Coverflow-checks=off", "--emit=obj", "-o", obj)
        elif key in ("hand", "byte_offsets"):
            peer = "holdouts.S" if holdout else "pipeline.S"
            if name in WORKLOADS:
                peer = "workloads.S"
            flags = ["-DBYTE_OFFSETS"] if key == "byte_offsets" else []
            command("cc", "-c", HERE / peer, "-o", obj, f"-D{name}", f"-DN={n}", *flags)
        else:
            # Holdouts include intentional rejections (see portable.py).
            stats = [] if holdout else [str(k) for k in CASES[name][1:]]
            mode = f"pipeline-{key}"
            if key == "omit-readable" or (not stats and key == "proverb"):
                mode = key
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
    parser.add_argument("--languages", action="store_true", help="also check and time direct C and Rust")
    parser.add_argument("--single-pass", action="store_true",
                        help="compare hand-fused Proverb for energy, correlation and contrast")
    parser.add_argument("--distributions", action="store_true", help="also time stress inputs for new workloads")
    parser.add_argument("--read-control", action="store_true",
                        help="also time selected pipeline bodies without the readable-prefix hint")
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
            for i, x in enumerate(inputs(name, n)):
                data = array(*x)
                expected = reference(name, x)
                for key, fn in bins.items():
                    if fn(data, None, 1) != expected or list(data) != x:
                        raise ValueError(f"{name} {key} failed on input {i}")
            print(f"Checked {name} on {i+1} arrays for {len(bins)} binaries", file=sys.stderr)
            if args.rounds:
                run.time_calls(name, bins, args.rounds, writer, data, None, expected)
                if args.distributions and name in WORKLOADS:
                    for label, row in stress(name, n):
                        data = array(*row)
                        run.time_calls(f"{name}-{label}", bins, args.rounds, writer,
                                       data, None, reference(name, row))
                        if list(data) != row:
                            raise ValueError("input modified")


if __name__ == "__main__":
    main()

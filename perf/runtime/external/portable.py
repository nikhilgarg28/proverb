"""Compare scalar map fusion with identical backend settings on each side."""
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

HOLDOUTS = dict(energy=4051, lag=3067, feedback=2039, contrast=6011, correlation=5093, gate=1009,
                scale=4079, slope=2039, delta=4093, echo=1531, calibration=3001)
CASES = ["ridge", "mix", "triad", "crest", "taps", "adjacent", *HOLDOUTS]
MASK = (1 << 32) - 1


def reference(name, x):
    if name == "delta":
        v = [(a >> 20) * 37 for a in x]
        return (9 + sum(a ^ b for a, b in zip(v, v[1:]))) & MASK
    if name == "echo":
        v = [((a * 73) & MASK) >> 7 for a in x]
        total = 17
        for a, b in zip(v[:1500], v[2:]):
            total = ((total * 31) ^ (a * b)) & MASK
        return total
    if name == "calibration":
        v = [1000000 - (a >> 16) * 13 for a in x]
        return sum(a for a in v if a < 550000) & MASK
    if name == "scale":
        v = [(a >> 8) * 17 + 29 for a in x]
        return (7 + sum(a ^ b for a, b in zip(v, v[2:]))) & MASK
    if name == "slope":
        total = 1
        for a, b in zip(x, x[1:]):
            total = ((total * 33) ^ ((a >> 16) - (b >> 16))) & MASK
        return total
    if name == "correlation":
        return (31 + sum((a & 4095) * (b & 4095) for a, b in zip(x, x[7:]))) & MASK
    if name == "gate":
        values = [((a ^ (a >> 13)) * 31) & MASK for a in x]
        return sum(v for v in values if v > 2600000000) & MASK
    if name == "energy":
        return sum((v & 1023)**2 for v in x) & MASK
    if name == "lag":
        return (17 + sum((a ^ b) >> 19 for a, b in zip(x, x[29:]))) & MASK
    if name == "feedback":
        total = 1
        for v in x:
            total = ((total * 33) & MASK) ^ (((v * 37) & MASK) >> 11)
        return total
    if name == "contrast":
        v = [(((a ^ (a >> 15)) * 71) & MASK) >> 17 for a in x]
        return sum((a ^ b) | c for a, b, c in zip(v, v[2:], v[5:])) & MASK
    return run.reference(name, x, [])


def build(root, probe, args, name):
    n = HOLDOUTS.get(name, run.LENGTHS.get(name, 8192))
    bits = run.CASES.get(name, 32)
    ir = root / "ir.json"
    if name in HOLDOUTS:
        core = root / "core.json"
        core.write_text(command(args.driver, "elab", HERE / f"{name}.prvb", "--core"))
        ir.write_text(json.dumps(json.loads(command(args.driver, "erase", "--plan", "facts", core), object_hook=run.integers)))
        bins = {}
    else:
        flags = set(Path("/proc/cpuinfo").read_text().split())
        bins = run.build(root, args.driver, {"proverb": probe}, name, args.assembly_dir, False, flags)
    command(probe, ir, root, str(bits), "1", "native", str(n), "portable")
    selected = (root / "selected").read_text() == "true"
    rolling = int((root / "distance").read_text())
    distances = dict(scale=2, slope=1, echo=2, delta=1, mix=3, taps=3, triad=2, contrast=5)
    if rolling != distances.get(name, 0):
        raise ValueError(f"unexpected history length for {name}: {rolling}")
    if selected != (name not in {"ridge", "crest", "triad", "taps", "mix", "contrast"}):
        raise ValueError(f"unexpected selection for {name}")
    symbol = (root / "symbol").read_text()
    for suffix in ["before", "after"]:
        cl = root / f"cl-{suffix}.o"
        command("objcopy", "--globalize-symbol", symbol, cl)
        command("objcopy", "--redefine-sym", f"{symbol}=bench", cl)
        for backend in ["c", "novec", "cl", "x86-64", "native"]:
            key = f"{backend}-{suffix}"
            obj = root / f"{key}.o"
            if backend in ("c", "novec"):
                command("cc", "-c", "-fPIC", "-O2", "-march=x86-64",
                        *(["-fno-tree-vectorize"] if backend == "novec" else []),
                        root / f"c-{suffix}.c", "-o", obj)
            if args.assembly_dir:
                # GCC can leave bench as a tail jump to a private definition.
                scope = "-d" if backend in ("c", "novec") else "--disassemble=bench"
                text = command("objdump", "-Mintel", "--no-show-raw-insn", scope, obj)
                (args.assembly_dir / f"{name}-{key}.s").write_text(text)
            so = root / f"{key}.so"
            command("cc", "-shared", "-fPIC", "-O3", "-Wl,-Bsymbolic", "-DSINGLE",
                    HERE / "repeat.c", obj, "-o", so)
            fn = ctypes.CDLL(str(so)).repeat
            fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint]
            fn.restype = ctypes.c_uint64
            bins[key] = fn
    for cpu in ("x86-64", "native"):
        if "alloca [" in (root / f"{cpu}-after.ll").read_text():
            raise ValueError(f"{cpu} retained the array for {name}")
    return n, bits, bins


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    parser.add_argument("--only", nargs="+", choices=CASES, default=CASES)
    parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    parser.add_argument("--rounds", type=int, default=21)
    parser.add_argument("--assembly-dir", type=Path)
    parser.add_argument("--distributions", action="store_true")
    args = parser.parse_args()
    if args.rounds < 0:
        parser.error("use zero rounds to validate only")
    if args.assembly_dir:
        args.assembly_dir.mkdir(parents=True, exist_ok=True)
    flags = set(Path("/proc/cpuinfo").read_text().split())
    if set(args.only) - HOLDOUTS.keys() and not {"avx512f", "avx512bw", "avx512dq", "bmi1", "popcnt"} <= flags:
        parser.error("assembly peers require AVX-512, or select only the holdouts")
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["name", "build", "calls", "answer", "median_ns",
                     *(f"r{i+1}_ns" for i in range(args.rounds))])
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        probe = run.adapter(root / "probe", portable=True)
        jobs = {}
        for name in args.only:
            case = root / name
            case.mkdir()
            jobs[name] = build(case, probe, args, name)
        os.sched_setaffinity(0, {args.cpu})
        for name, (n, bits, bins) in jobs.items():
            array = (ctypes.c_uint8 if bits == 8 else ctypes.c_uint32) * n
            for i, (x, _) in enumerate(run.cases(name if name in run.CASES else "crest", n)):
                expected = reference(name, x)
                data = array(*x)
                for key, fn in bins.items():
                    if fn(data, None, 1) != expected or list(data) != x:
                        raise ValueError(f"{name} {key} failed on input {i}")
            print(f"Checked {name} on {i+1} arrays for {len(bins)} binaries", file=sys.stderr)
            if args.rounds:
                run.time_calls(name, bins, args.rounds, writer, data, None, expected)
                if args.distributions:
                    for label, values in [
                        ("constant", [0] * n),
                        ("alternating", [((1 << bits) - 1) * (i % 2) for i in range(n)]),
                        ("sparse", [v if i % 64 == 0 else 0 for i, v in enumerate(x)]),
                    ]:
                        data = array(*values)
                        run.time_calls(f"{name}-{label}", bins, args.rounds, writer, data,
                                       None, reference(name, values))
                        if list(data) != values:
                            raise ValueError("input was modified")


if __name__ == "__main__":
    main()

"""Compare handwritten x86 kernels and LLVM experiments to the same source triples."""
import argparse
import csv
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

from assembly import inspect
from broad import answer, batches
from compare import SUITE, measure
from loop_trials import adapter, variants
from opportunities import build
from ranges import check
from streaming import MASK, words

FILTERS = {"blur", "smooth", "wide"}
HAND = SUITE / "hand"
CASES = dict(diffusion=734561, peaks=87654321, smooth=87654321, blur=87654321, wide=734561,
             edges=87654321, buckets=87654321, crossings=734561, dot=123456789)


def reference(name, seed):
    if name == "dot":
        stream = words(seed, 2048)
        return sum((a >> 16) * (b >> 16) for a, b in zip(stream, stream)) & MASK
    return answer(name, seed)


def inputs(name, n):
    rng = random.Random(328)
    seeds = [0, 1, 2, 3, 127, 128, 255, 256, 65535, 65536, 1 << 24, 1 << 30,
             1 << 31, MASK - 1, MASK, *(rng.getrandbits(32) for _ in range(64))]
    expected = [reference(name, n-i) for i in range(4)]
    return [(x, reference(name, x)) for x in seeds] + [(n-i, v) for i, v in enumerate(expected)], expected


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("driver", type=Path)
    p.add_argument("--before", type=Path)
    p.add_argument("--unroll-fused", action="store_true",
                   help="repeat O3 with different unroll counts on an already fused loop")
    p.add_argument("--window-widths", action="store_true",
                   help="compare wide lanes, late narrowing and packed assembly")
    p.add_argument("--experiments", action="store_true",
                   help="compare IR unrolling alone and fused Proverb alternatives")
    p.add_argument("--only", nargs="+", choices=CASES, default=list(CASES))
    p.add_argument("--rounds", type=int, default=17)
    p.add_argument("--cpu", default="0")
    p.add_argument("--assembly-dir", type=Path)
    p.add_argument("--validate-only", action="store_true")
    p.add_argument("--assemble-only", action="store_true", help="check assembly syntax without running it")
    args = p.parse_args()
    if args.unroll_fused and (args.experiments or not set(args.only) <= ({"buckets", "crossings", "dot", "peaks"} | FILTERS)):
        p.error("--unroll-fused requires --only buckets, crossings, dot, peaks or a filter without --experiments")
    if not args.assemble_only:
        if args.rounds < 1 or not os.environ.get("PROVERB_LLVM_LIBRARY"):
            p.error("select PROVERB_LLVM_LIBRARY and positive rounds")
        flags = set(Path("/proc/cpuinfo").read_text().split())
        need = {"avx2", "avx512f", "avx512bw", "avx512dq", "popcnt", "bmi1"}
        if need - flags:
            p.error(f"missing CPU features {sorted(need - flags)}")
    if args.assembly_dir:
        args.assembly_dir.mkdir(parents=True, exist_ok=True)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    if not args.validate_only and not args.assemble_only:
        writer.writerow(["target", "symbol_bytes", "case", "n", "build", "calls", "checksum",
                         "median_ns", "ratio_to_proverb", "wins",
                         *(f"r{i}_seconds" for i in range(1, args.rounds+1))])
    with tempfile.TemporaryDirectory() as tools:
        compile_ir = adapter(Path(tools)) if (args.experiments or args.unroll_fused) and not args.assemble_only else None
        probe = None
        if args.window_widths and FILTERS.intersection(args.only) and not args.assemble_only:
            from window_width import width_adapter
            probe = width_adapter(Path(tools))
        run(args, writer, compile_ir, probe)


def run(args, writer, compile_ir, probe):
    for name in args.only:
        n = CASES[name]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            asm = root / "hand"
            subprocess.run(["cc", "-O3", SUITE / "harness.c", HAND / f"{name}.S",
                            "-o", asm], check=True)
            packed = root / "packed"
            if name in FILTERS and args.window_widths:
                subprocess.run(["cc", "-DPACKED", "-O3", SUITE / "harness.c", HAND / f"{name}.S",
                                "-o", packed], check=True)
            if args.assemble_only:
                continue
            checks, expected = inputs(name, n)
            src = SUITE / ("dot/idiomatic.prvb" if name == "dot" else f"broad/{name}.prvb")
            bins = {"proverb": root / "proverb", "rust": root / "rust", "c": root / "c", "hand": asm}
            build(src, bins["proverb"], "native", args.driver)
            build(src.with_suffix(".rs"), bins["rust"], "native")
            build(src.with_suffix(".c"), bins["c"], "native")
            if args.before:
                bins["before"] = root / "before"
                build(src, bins["before"], "native", args.before)
            if probe and name in FILTERS:
                from window_width import build_controls
                bins["packed"] = packed
                build_controls(probe, args.driver, src, root, bins)
            if compile_ir and args.unroll_fused:
                ll = root / "trial.ll"
                subprocess.run([args.driver, "build", src, "--backend=llvm", "--profile=release",
                                "--target-cpu=native", "--emit=llvm-ir", "-o", ll],
                               check=True, stdout=sys.stderr)
                ir = ll.read_text()
                disable = '!"llvm.loop.unroll.disable"'
                if ir.count(disable) != 1 or ir.count("!llvm.loop ") != 1:
                    raise ValueError(f"{name} expected exactly one closed vector loop")
                # Repeat O3 on every variant including the original control.
                for factor in (1, 2, 4, 8):
                    trial = "repeat" if factor == 1 else f"unroll{factor}"
                    if factor != 1:
                        ll.write_text(ir.replace(disable, f'!"llvm.loop.unroll.count", i32 {factor}'))
                    obj = root / "trial.o"
                    subprocess.run([compile_ir, ll, "native", obj], check=True)
                    bins[trial] = root / trial
                    subprocess.run(["cc", "-O3", SUITE / "harness.c", obj, "-o", bins[trial]], check=True)
            elif compile_ir and name not in FILTERS and name not in {"peaks", "diffusion"}:
                if name == "edges":
                    for trial in ("adjacent", "fused", "bytes"):
                        bins[trial] = root / trial
                        build(HAND / f"{trial}.prvb", bins[trial], "native", args.driver)
                # Compare identical O0 input with and without unrolling. The
                # release-only recurrence transformation cannot run here.
                ll = root / "trial.ll"
                subprocess.run([args.driver, "build", src, "--backend=llvm", "--profile=dev",
                                "--emit=llvm-ir", "-o", ll], check=True, stdout=sys.stderr)
                controls = dict(variants(name, ll.read_text(), unroll_only=True))
                if name == "edges":
                    controls["sad"] = (HAND / "edges.ll").read_text()
                for trial, ir in controls.items():
                    ll.write_text(ir)
                    obj = root / "trial.o"
                    subprocess.run([compile_ir, ll, "native", obj], check=True)
                    bins[trial] = root / trial
                    subprocess.run(["cc", "-O3", SUITE / "harness.c", obj, "-o", bins[trial]], check=True)
            meta = {}
            for key, exe in bins.items():
                check(exe, checks)
                dest = args.assembly_dir / f"{name}-{key}.s" if args.assembly_dir else None
                meta[key] = ("native", inspect(exe, dest)[0])
            print(f"Checked {name} on {len(checks)} inputs for {len(bins)} binaries", file=sys.stderr)
            if not args.validate_only:
                counts = {k: batches(args.cpu, exe, n, expected) for k, exe in bins.items()}
                measure(args.cpu, name, bins, n, expected, counts, args.rounds, writer, metadata=meta)
                sys.stdout.flush()


if __name__ == "__main__":
    main()

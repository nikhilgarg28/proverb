"""External arrays in the private LLVM ABI. The public C ABI stays unchanged."""
import argparse
import csv
import ctypes
import json
import os
from pathlib import Path
import random
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BACKEND = Path("compiler/crates/backend_llvm/src")
CASES = {"distance": 8, "product": 8, "high": 32, "low": 32, "adjacent": 32, "wide": 32,
         "changes": 32, "classify": 32, "crest": 32, "taps": 32}
LENGTHS = {"ridge": 8193, "mix": 8195, "triad": 4114, "spread": 4099, "drift": 3077}
CASES.update(dict.fromkeys(LENGTHS, 8))
SINGLE = set(LENGTHS) | {"adjacent", "changes", "classify", "crest", "taps"}


def command(*args, **options):
    return subprocess.check_output(args, text=True, **options)


def adapter(dest, before=None, debug=False, trials=False, portable=False, harness=HERE / "adapter.rs"):
    # Reuse the locked dependencies of the current workspace. For A/B
    # measurements only the backend source changes. No edits to the checkout.
    if before:
        dest.mkdir()
        paths = command("git", "ls-tree", "-r", "--name-only", before, "--", BACKEND,
                        cwd=ROOT).splitlines()
        for path in paths:
            file = dest / Path(path).relative_to(BACKEND)
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text(command("git", "show", f"{before}:{path}", cwd=ROOT))
    else:
        shutil.copytree(ROOT / BACKEND, dest)
    if trials:
        from stencil_trials import install
        install(dest)
    src = dest / "lib.rs"
    original = src.read_text()
    anchor = "let out = llvm::compile(&ir,"
    if original.count(anchor) != 1 or original.count(".chain(entry)") != 1:
        raise ValueError("expected a single pre-LLVM boundary")
    original = original.replace(".chain(entry)", ".chain(entry).chain([kernel(p).0])")
    src.write_text(original.replace(anchor, "expose(&mut ir, p);\n    " + anchor)
                   + "\n" + harness.read_text())
    extra = set()
    if portable:
        code = src.read_text()
        # Compare the ordinary LLVM pipeline at both CPU levels with its
        # target-specific Proverb strategies suppressed in both arms.
        anchor = "let strategy = tuning::select("
        if code.count(anchor) != 1 or code.count("let opt = NativeOptions {") != 1:
            raise ValueError("unexpected LLVM selection boundary")
        code = code.replace(anchor, 'let loops = if std::env::args().nth(7).as_deref() == Some("portable") '
                            '{lower::LoopPolicy::Default} else {loops};\n' + anchor)
        code = code.replace("let opt = NativeOptions {",
                            'if args[7] == "portable" {return portable(prepared, id, &args); }\n'
                            'let prepared = if args[7].starts_with("pipeline-") { pipeline(prepared,id,&args) } '
                            'else {prepared.with_scalar_fusion(true)};\nlet opt = NativeOptions {')
        src.write_text(code + (HERE / "portable.rs").read_text())
        extra = {"proverb_backend_c", "proverb_backend_cranelift"}
    elif not before:
        # Match the release driver. A historical backend remains the
        # LLVM-only control, with shared rewrites disabled.
        code = src.read_text()
        anchor = "let opt = NativeOptions {"
        if code.count(anchor) != 1:
            raise ValueError("unexpected entry point")
        src.write_text(code.replace(anchor, "let prepared = prepared.with_scalar_fusion(true);\n    " + anchor))
    return compile_probe(src, dest / "adapter", debug, extra)


def compile_probe(src, exe, debug=False, extra=()):
    artifacts = command("cargo", "build", "--locked", *([] if debug else ["--release"]), "-p", "proverb-driver",
                        "--message-format=json", cwd=ROOT / "compiler")
    cmd = ["rustc", "--edition=2024", src, "-o", exe]
    if not debug:
        cmd.append("-O")
    deps = {"libloading", "proverb_codegen", "proverb_target", "proverb_erase", "serde_json"}
    deps.update(extra)
    for item in map(json.loads, artifacts.splitlines()):
        if item["reason"] != "compiler-artifact":
            continue
        name = item["target"]["name"]
        for path in map(Path, item["filenames"]):
            if path.suffix in (".rlib", ".so", ".dylib", ".dll"):
                cmd.append(f"-Ldependency={path.parent}")
            if path.suffix == ".rlib" and name in deps:
                cmd.extend(["--extern", f"{name}={path}"])
    command(*cmd)
    return exe


def integers(obj):
    # erase prints human-readable integer values, while the deserializer
    # expects the explicit enum variant, even for JSON.
    if "bits" in obj and "signed" in obj and isinstance(obj.get("value"), int):
        obj["value"] = {"Signed" if obj["signed"] else "Unsigned": obj["value"]}
    return obj


def cases(name, n=None):
    rng = random.Random(328)
    bits = CASES[name]
    n = n or LENGTHS.get(name, 8192)
    mask = (1 << bits) - 1
    zero, top = [0] * n, [mask] * n
    alt = [mask * (i % 2) for i in range(n)]
    yield zero, top
    yield top, zero
    yield top, top
    yield alt, alt[::-1]
    for pos in (0, 1, 15, 16, 63, 64, n//2 - 1, n//2, n - 2, n - 1):
        row = zero.copy()
        row[pos] = mask
        yield row, zero
    if name in ("classify", "changes"):
        for cut in (536870912, 1700000000, 2147483648, 3758096384):
            yield [cut - 1, cut] * (n // 2), zero
            for split in (1, 15, 16, 63, 64, 65, n - 1):
                yield [cut] * split + [cut - 1] * (n - split), zero
    if name in ("crest", "taps") or name in LENGTHS:
        for start in (0, 1, 14, 15, 16, 30, 31, 32, 62, 63, 64, 127, n-3, n-2):
            row = zero.copy()
            row[start:start+2] = [mask, mask]
            yield row, zero
        yield [(i % 256) << (bits-8) for i in range(n)], zero
        yield [((255 - i) % 256) << (bits-8) for i in range(n)], zero
    for _ in range(64):
        yield [rng.getrandbits(bits) for _ in range(n)], [rng.getrandbits(bits) for _ in range(n)]


def reference(name, x, y):
    if name in ("spread", "drift"):
        row = [0, *x[1:-1], 0]
        for _ in range(6 if name == "spread" else 4):
            windows = zip(row, row[1:], row[2:])
            row = [0, *((a + b + c + (b if name == "spread" else c)) // 4
                        for a, b, c in windows), 0]
        return sum(row)
    if name == "triad":
        return sum((2*a + 3*b + 5*c) // 16 for a, b, c in zip(x, x[1:], x[2:]))
    if name in ("crest", "taps", "ridge", "mix"):
        v = x if name in LENGTHS else [a >> 24 for a in x]
        if name in ("crest", "ridge"):
            return sum(a < b >= c for a, b, c in zip(v, v[1:], v[2:]))
        return sum((a + 2*b + 3*c + 2*d) // 8 for a, b, c, d in zip(v, v[1:], v[2:], v[3:]))
    if name == "changes":
        return sum((a < 1700000000) != (b < 1700000000) for a, b in zip(x, x[1:]))
    if name == "classify":
        return sum(17 if v < 536870912 else -5 if v < 2147483648 else
                   53 if v < 3758096384 else 9 for v in x) & 0xffffffff
    if name == "product":
        return sum(a*b for a,b in zip(x,y))
    if name == "adjacent":
        return sum(abs((a >> 24) - (b >> 24)) for a, b in zip(x, x[1:]))
    if name in ("low", "distance"):
        return sum(abs((a & 255) - (b & 255)) for a, b in zip(x, y))
    shift = 23 if name == "wide" else 24
    return sum(abs((a >> shift) - (b >> shift)) for a, b in zip(x, y))


def build(root, driver, adapters, name, assembly, compile_only, flags, cpu="native"):
    flag = "-D" + name
    obj = root / "hand.o"
    peer = "stencil" if name in LENGTHS else "peer"
    arch = ["-DAVX2"] if cpu == "x86-64-v3" else []
    command("cc", "-c", flag, *arch, HERE / f"{peer}.S", "-o", obj)
    hand = ["hand"]
    if name == "taps":
        command("cc", "-c", flag, "-DPACKED", HERE / "peer.S", "-o", root / "packed.o")
        hand.append("packed")
    if name == "product" and (compile_only or "avx512_vnni" in flags):
        command("cc", "-c", flag, "-DBYTE_VNNI", HERE / "peer.S", "-o", root / "vnni.o")
        hand.append("vnni")
    core = root / "core.json"
    core.write_text(command(driver, "elab", HERE / f"{name}.prvb", "--core"))
    program = json.loads(command(driver, "erase", "--plan", "facts", core), object_hook=integers)
    ir = root / "ir.json"
    ir.write_text(json.dumps(program))
    adapters = dict(adapters)
    if "trial" in adapters:
        from stencil_trials import controls
        trial = adapters.pop("trial")
        adapters.update(dict.fromkeys(controls(name), trial))
    if name == "product" and not compile_only and "vnni" in hand and {"avx512vl", "avx512cd"} <= flags:
        adapters["v4"] = adapters["proverb"]
    for key, compiler in adapters.items():
        target = "x86-64-v4" if (compile_only and cpu == "native") or key == "v4" else cpu
        command(compiler, ir, root / f"{key}.o", str(CASES[name]), "1" if name in SINGLE else "2", target,
                str(LENGTHS.get(name, 8192)), key)
    optimized = (root / "proverb.o.ll").read_text()
    sad = "call <8 x i64> @llvm.x86.avx512.psad.bw.512" in optimized
    if name in ("mix", "triad", "spread", "drift") and "call i32 @llvm.vector.reduce.add.v64i32" not in optimized:
        raise ValueError(f"{name} missed vector reduction")
    if name in ("crest", "taps", "ridge", "mix", "triad") and "alloca [" in optimized:
        raise ValueError("window temporary survived fusion")
    if name in ("crest", "changes", "ridge") and "@llvm.ctpop.i64(i64 %" not in optimized:
        raise ValueError("adjacent predicates did not use a population count")
    if name == "classify" and "@llvm.x86.avx512.permvar.si.512" not in optimized:
        raise ValueError("thresholds did not use a register table")
    if sad != (name in ("distance", "high", "low", "adjacent")):
        raise ValueError(f"{name} unexpected byte reduction selection")
    intrinsic = "vpdpbusd" if "vnni" in hand and not compile_only else "pmaddw.d"
    if name == "product" and f"call <16 x i32> @llvm.x86.avx512.{intrinsic}.512" not in optimized:
        raise ValueError("byte product did not narrow")
    if compile_only:
        return
    command("rustc", HERE / f"{peer}.rs", "--cfg", name, "--edition=2024", "--crate-type=lib",
            "-Copt-level=3", f"-Ctarget-cpu={cpu}", "-Cpanic=abort", "-Ccodegen-units=1",
            "-Coverflow-checks=off", "--emit=obj", "-o", root / "rust.o")
    command("cc", "-c", "-O3", "-fPIC", f"-march={cpu}", flag, HERE / f"{peer}.c", "-o", root / "c.o")
    bins = {}
    for key in [*adapters, "rust", "c", *hand]:
        so = root / f"{key}.so"
        obj = root / f"{key}.o"
        command("cc", "-shared", "-fPIC", "-O3", "-Wl,-Bsymbolic", flag,
                *(["-DSINGLE"] if name in SINGLE else []), HERE / "repeat.c", obj, "-o", so)
        if assembly:
            data = command("objdump", "-Mintel", "--no-show-raw-insn", "--disassemble=bench", obj)
            (assembly / f"{name}-{key}.s").write_text(data)
        fn = ctypes.CDLL(str(so)).repeat
        fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint]
        fn.restype = ctypes.c_uint64
        bins[key] = fn
    return bins


def measure(name, bins, rounds, writer, distributions):
    item = ctypes.c_uint8 if CASES[name] == 8 else ctypes.c_uint32
    n = LENGTHS.get(name, 8192)
    array = item * n
    for index, (x, y) in enumerate(cases(name)):
        expected = reference(name, x, y)
        a, b = array(*x), array(*y)
        for key, fn in bins.items():
            if fn(a, b, 1) != expected:
                raise ValueError(f"{name} {key} failed on input {index}, expected {expected}")
        if list(a) != x or list(b) != y:
            raise ValueError("input was modified")
    print(f"Checked {name} on {index+1} inputs for {len(bins)} binaries", file=sys.stderr)
    if not rounds:
        return

    # Retain the final random pair, allocated and filled outside timing.
    time_calls(name, bins, rounds, writer, a, b, expected)
    if distributions and (name in LENGTHS or name in ("classify", "changes", "crest", "taps")):
        for label, values in [
            ("constant", [0] * n),
            ("alternating", [((1 << CASES[name])-1) * (i % 2) for i in range(n)]),
            ("skewed", [v if i % 64 == 0 else 0 for i, v in enumerate(x)]),
        ]:
            a = array(*values)
            expected = reference(name, values, y)
            time_calls(f"{name}-{label}", bins, rounds, writer, a, b, expected)
            if list(a) != values:
                raise ValueError("input was modified")


def time_calls(name, bins, rounds, writer, a, b, expected):
    def run(key, count):
        start = time.perf_counter_ns()
        result = bins[key](a, b, count)
        elapsed = time.perf_counter_ns() - start
        if result != count * expected:
            raise ValueError(f"{key} checksum mismatch")
        return elapsed / count

    counts = {k: max(500, int(10_000_000 / run(k, 2000))) for k in bins}
    samples = {k: [] for k in bins}
    rng = random.Random(328)
    order = list(bins)
    for _ in range(rounds):
        rng.shuffle(order)
        for k in order:
            samples[k].append(run(k, counts[k]))
    for key, values in samples.items():
        writer.writerow([name, key, counts[key], expected, round(statistics.median(values), 3),
                         *(round(v, 3) for v in values)])
    sys.stdout.flush()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("driver", type=Path)
    p.add_argument("--require-identical", action="store_true",
                   help="require identical LLVM object bytes with --before (same LLVM and CPU)")
    p.add_argument("--before", help="git revision with a compatible backend")
    p.add_argument("--window-controls", action="store_true",
                   help="compare the original mask, loading and coefficient choices")
    p.add_argument("--target-cpu", choices=["native", "x86-64-v3"], default="native")
    p.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    p.add_argument("--rounds", type=int, default=21)
    p.add_argument("--assembly-dir", type=Path)
    p.add_argument("--only", nargs="+", choices=CASES, default=list(CASES))
    p.add_argument("--distributions", action="store_true",
                   help="also time constant, alternating and skewed threshold and window inputs")
    p.add_argument("--compile-only", action="store_true")
    p.add_argument("--validate-only", action="store_true")
    args = p.parse_args()
    if args.require_identical and not args.before:
        p.error("--require-identical needs --before")
    if args.rounds <= 0:
        p.error("rounds must be positive")
    if args.assembly_dir:
        args.assembly_dir.mkdir(parents=True, exist_ok=True)
    rounds = 0 if args.validate_only or args.compile_only else args.rounds
    writer = csv.writer(sys.stdout, lineterminator="\n")
    if rounds:
        writer.writerow(["name", "build", "calls", "answer", "median_ns",
                         *(f"r{i+1}_ns" for i in range(rounds))])
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        flags = set(Path("/proc/cpuinfo").read_text().split())
        need = {"avx2", "bmi1", "popcnt"}
        if args.target_cpu == "native":
            need.update({"avx512f", "avx512bw", "avx512dq"})
        elif not set(args.only) <= set(LENGTHS):
            p.error("AVX2 assembly available for --only ridge mix triad spread drift")
        if not args.compile_only and need - flags:
            p.error(f"missing CPU features {sorted(need - flags)}")
        debug = args.driver.parent.name == "debug"
        adapters = {"proverb": adapter(root / "new", debug=debug)}
        if args.window_controls:
            adapters["trial"] = adapter(root / "trial", debug=debug, trials=True)
        if args.before:
            adapters["before"] = adapter(root / "old", args.before, debug=debug)
        jobs = {}
        for name in args.only:
            dest = root / name
            dest.mkdir()
            jobs[name] = build(dest, args.driver, adapters, name, args.assembly_dir, args.compile_only, flags, args.target_cpu)
            if args.before:
                same = (dest / "proverb.o").read_bytes() == (dest / "before.o").read_bytes()
                if args.require_identical and not same:
                    raise ValueError(f"{name} LLVM object changed")
                print(f"{'Identical' if same else 'Changed'} object for {name}", file=sys.stderr)
        if not args.compile_only:
            os.sched_setaffinity(0, {args.cpu})
            for name, bins in jobs.items():
                measure(name, bins, rounds, writer, args.distributions)


if __name__ == "__main__":
    main()

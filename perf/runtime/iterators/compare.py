"""Compare iterator and original sources under two release lowering policies."""
import argparse
import csv
import ctypes as ct
import json
import os
from pathlib import Path
import random
import statistics
import struct
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
sys.path.insert(0, str(BASE / "streams/apps"))
import study
import bench
import pipeline
import portable
from probe import adapter, compile_probe, edit


def build_probe(root):
    src = adapter(root)
    code = src.read_text()
    start = code.index("fn kernel(")
    end = code.index("fn expose(", start)
    src.write_text(code[:start] + """
fn kernel(p: &Program) -> (usize, &Function) {
    let mut entries = p.functions.iter().enumerate().filter(|(_, f)|
        ["::distance", "::process", "::bench"].iter().any(|s| f.name.ends_with(s)));
    let (id, f) = entries.next().unwrap();
    assert!(entries.next().is_none() && f.linkage.is_internal());
    assert_eq!(p.types[f.result.0], Type::U32);
    assert_eq!(f.params.len(), if f.name.ends_with("::process") { 5 } else { 1 });
    for (i, param) in f.params.iter().enumerate() {
        let t = &p.types[f.locals[param.local.0].ty.0];
        if f.name.ends_with("::distance") {
            assert_eq!(param.mode, Mode::Shared);
            let Type::Array(item, n) = t else { panic!() };
            assert_eq!(p.types[item.0], Type::U32);
            assert_eq!(*n as usize, std::env::var("INPUT_LEN").unwrap().parse::<usize>().unwrap());
        } else if f.params.len() == 5 && i < 2 {
            assert_eq!(param.mode, [Mode::Shared, Mode::Mutable][i]);
            let Type::Array(item, 2097152) = t else { panic!() };
            assert_eq!(p.types[item.0], Type::Integer { bits: 8, signed: false });
        } else {
            assert_eq!(param.mode, Mode::Value);
            assert_eq!(*t, Type::U32);
        }
    }
    (id, f)
}
""" + code[end:])
    edit(src, "let ids = prepared.emitted_functions()", """
    let hints = std::env::args().nth(5).as_deref() == Some("hints");
    let ids = prepared.emitted_functions()""")
    edit(src, "let policy = if windows", "let policy = if hints { Policy::Original } else if windows")
    edit(src, "let recursion = if native.optimize {", "let recursion = if native.optimize && !hints {")
    edit(src, "let strategy = tuning::select(loops, body.rewrite());",
         "let strategy = if hints { tuning::select(lower::LoopPolicy::Default, None) } else { tuning::select(loops, body.rewrite()) };")
    edit(src, "expose(&mut ir,p);", 'expose(&mut ir,p);print!("{} ", ir.matches("call void @llvm.assume").count());')
    compile_probe(src, root / "probe")


SCALAR = {name: BASE / name / "idiomatic.prvb" for name in ("fnv1a", "dot")}
SCALAR.update({name: BASE / f"broad/{name}.prvb" for name in ("buckets", "decimal", "segments", "crossings")})
ARRAY = {**portable.HOLDOUTS, **{k: v[0] for k, v in pipeline.WORKLOADS.items()}, "chain": 4093}
APPS = (*study.COPY, "aggregate", "graph", "map", "deflate")
CASES = [*SCALAR, *ARRAY, *APPS]
MODES = ["loop-hints", "loop-full", "iter-hints", "iter-full"]


def modes(name):
    if (HERE / f"staged/{name}.prvb").exists():
        return MODES + ["staged-full", "staged-hints"]
    return MODES


def source(name, variant):
    if variant == "staged":
        return (HERE / f"staged/{name}.prvb").read_text()
    path = HERE / f"{name}.prvb"
    if name in ("map", "deflate"):
        text = dict(bench.sources())[name]
        if variant == "loop":
            return text
        if name == "map":
            before = "let mut i = size as usize;\n    while i < (next as usize) {"
            after = "for i in (size as usize)..(next as usize) {"
            assert text.count(before) == text.count("        i = i + 1;\n") == 1
            return text.replace(before, after).replace("        i = i + 1;\n", "")
        start = text.index("    let mut k = 0usize;\n    while k < 256 {")
        end = text.index("    let mut recent", start)
        return text[:start] + """    for k in 0usize..256usize {
        codes[k] = fixed_code(u32::truncate(k));
        distances[k] = distance_code(u32::truncate(k));
        distances[k + 256] = distance_code(u32::truncate(k).wrapping_shl(7));
    }
    for k in 3usize..259usize {
        lengths[k] = length_code(u32::truncate(k));
    }
""" + text[end:]
    if name in APPS:
        text = study.source(name, "span")
        if variant == "iter":
            for part in (("span", name) if name in study.COPY else (name,)):
                new = HERE / f"{part}.prvb"
                if new.exists():
                    old = (study.DIR / new.name).read_text()
                    assert text.count(old) == 1
                    text = text.replace(old, new.read_text())
        return text
    if variant == "loop":
        path = SCALAR.get(name, BASE / f"external/{name}.prvb")
    return path.read_text().replace("pub extern fn bench", "fn bench")


def build(args):
    root = args.out
    build_probe(root)
    rng = random.Random(328)
    with (root / "compile.csv").open("w") as f:
        write = csv.writer(f, lineterminator="\n").writerow
        write("case mode round elab_ms erase_ms assumes lower_ms pack_ms verify_ms opt_ms object_ms".split())
        for r in range(args.builds):
            for name in args.cases:
                print(name, flush=True)
                for mode in rng.sample(modes(name), len(modes(name))):
                    variant, policy = mode.split("-")
                    path = root / "input.prvb"
                    core = root / "input.core"
                    ir = root / "input.json"
                    obj = root / f"{name}-{mode}.o"
                    path.write_text(source(name, variant))
                    start = time.monotonic_ns()
                    core.write_bytes(subprocess.check_output([args.driver, "elab", path, "--core"]))
                    mid = time.monotonic_ns()
                    plan = "full" if policy == "full" else "reference"
                    raw = subprocess.check_output([args.driver, "erase", "--plan", plan, core])
                    stop = time.monotonic_ns()
                    ir.write_text(json.dumps(json.loads(raw, object_hook=study.integers)))
                    times = subprocess.check_output([root / "probe", ir, obj, "native", "timings", policy],
                                                    env=dict(os.environ, INPUT_LEN=str(ARRAY.get(name, 0))))
                    write([name, mode, r, (mid-start)/1e6, (stop-mid)/1e6, *times.decode().split()])
                    f.flush()
                    subprocess.run(["cc", "-shared", obj, "-o", obj.with_suffix(".so")], check=True)


def kernels(root, name):
    external = BASE / "external"
    sources = {mode: root / f"{name}-{mode}.o" for mode in modes(name)}
    sources.update({k: root / f"{name}-{k}.o" for k in ("rust", "c")})
    if name in ARRAY:
        n = ARRAY[name]
        flags = [f"-D{name}", f"-DN={n}"]
        asm = "holdouts" if name in portable.HOLDOUTS else "workloads" if name in pipeline.WORKLOADS else "pipeline"
        sources["hand"] = root / f"{name}-hand.o"
        subprocess.run(["cc", "-c", external / f"{asm}.S", *flags, "-o", sources["hand"]], check=True)
        c = [external / "pipeline.c", *flags]
        rs = [external / "pipeline.rs", "--cfg", name]
        repeat = [external / "repeat.c", "-DSINGLE"]
        params = [ct.c_void_p, ct.c_void_p, ct.c_uint]
    else:
        c = [SCALAR[name].with_suffix(".c")]
        rs = [SCALAR[name].with_suffix(".rs")]
        repeat = [HERE / "repeat.c"]
        params = [ct.c_uint32, ct.c_uint]
    subprocess.run(["cc", "-c", "-O3", "-fPIC", "-march=native", *c, "-o", sources["c"]], check=True)
    subprocess.run(["rustc", *rs, "--edition=2024", "--crate-type=lib", "-Copt-level=3",
                    "-Ctarget-cpu=native", "-Cpanic=abort", "-Ccodegen-units=1",
                    "-Coverflow-checks=off", "--emit=obj", "-o", sources["rust"]], check=True)
    bins = {}
    for key, obj in sources.items():
        lib = obj.with_suffix(".so")
        subprocess.run(["cc", "-O3", "-shared", "-fPIC", "-Wl,-Bsymbolic", *repeat, obj, "-o", lib], check=True)
        fn = ct.CDLL(str(lib)).repeat
        fn.argtypes = params
        fn.restype = ct.c_uint64
        bins[key] = fn
    return bins


def checked_inputs(name, bins):
    if name in ARRAY:
        n = ARRAY[name]
        for row in pipeline.inputs(name, n):
            data = (ct.c_uint32 * n)(*row)
            expected = pipeline.reference(name, row)
            for key, fn in bins.items():
                assert fn(data, None, 1) == expected and list(data) == row, (name, key)
        return (data, None), expected
    for seed in [0, 1, 255, 65535, 65536, 65537, 2**32-1, 32768 if name == "fnv1a" else 0x6192beef]:
        expected = bins["rust"](seed, 1)
        for key, fn in bins.items():
            assert fn(seed, 1) == expected, (name, key, seed)
    return (seed,), expected


def measure(args):
    root = args.out
    rng = random.Random(args.seed)
    os.sched_setaffinity(0, {args.cpu})
    fixtures = {n: (data, expected) for n, data, expected in study.fixtures(args.seed) if n in args.cases}
    data_rng = random.Random(args.seed)
    if "map" in args.cases:
        keys = b"".join(struct.pack("<I", data_rng.randrange(50000)) for _ in range(200000))
        fixtures["map"] = keys, bench.frequencies(keys)
    if "deflate" in args.cases:
        data_rng = random.Random(args.seed)
        pieces = [data_rng.randbytes(128) for _ in range(512)]
        fixtures["deflate"] = b"".join(data_rng.choices(pieces, k=4096)), None
    with (root / f"runtime-{args.seed}.csv").open("w") as f:
        write = csv.writer(f, lineterminator="\n").writerow
        write("case mode round calls ns".split())
        for name in args.cases:
            app = name in APPS
            if app:
                data, expected = fixtures[name]
                x, y = ct.create_string_buffer(study.CAP), ct.create_string_buffer(study.CAP)
                x[:len(data)] = data
                inputs = x, y, len(data), study.CAP, 0
                bins = {k: study.load(root / f"{name}-{k}.so") for k in MODES}
                if expected is None:
                    count = bins["loop-full"](*inputs)
                    assert count <= study.CAP
                    decoded = bench.unpack(y[:count], -15) if name == "deflate" else study.lz4(y[:count], True)
                    assert decoded == data
                    expected = y[:count]
                count = len(expected)
            else:
                bins = kernels(root, name)
                inputs, count = checked_inputs(name, bins)
            batches = {}
            times = {k: [] for k in bins}
            for r in range(-1, args.rounds):
                for key in rng.sample(list(bins), len(bins)):
                    fn = bins[key]
                    if app:
                        ct.memset(y, 165, study.CAP)
                    reps = batches.get(key, 1 if app else 16)
                    start = time.thread_time_ns()
                    if app:
                        for _ in range(reps):
                            assert fn(*inputs) == count, (name, key)
                    else:
                        assert fn(*inputs, reps) == count * reps, (name, key)
                    elapsed = time.thread_time_ns() - start
                    if app:
                        assert y[:count] == expected, (name, key)
                    if r == -1:
                        batches[key] = max(1, min(100000, 3000000 * reps // max(1, elapsed)))
                    else:
                        write([name, key, r, reps, elapsed])
                        times[key].append(elapsed / reps)
            print(name, {k: round(statistics.median(t), 1) for k, t in times.items()}, flush=True)
            f.flush()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--cases", nargs="+", choices=CASES, default=CASES)
    parser.add_argument("--builds", type=int, default=1)
    parser.add_argument("--rounds", type=int, default=21)
    parser.add_argument("--seed", type=int, default=328)
    parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    args = parser.parse_args()
    if "EXTENTS" in os.environ or "LOCAL" in os.environ:
        parser.error("unset EXTENTS and LOCAL to use the normal LLVM proof exports")
    if not __debug__:
        parser.error("checks require Python assertions")
    args.out = args.out.resolve()
    args.out.mkdir(exist_ok=True, parents=True)
    if args.builds:
        build(args)
    if args.rounds:
        measure(args)

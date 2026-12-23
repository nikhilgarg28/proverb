"""Measure checked programs on external inputs, one change per comparison."""
import argparse
import base64
import csv
import ctypes as ct
import io
import json
import os
from pathlib import Path
import random
import statistics
import struct
import subprocess
import time

from probe import compile_probe, adapter
from bench import CAP, FAIL, HERE, load, integers

DIR = Path(__file__).resolve().parent
COPY = ("binary", "buffer", "csv", "merge", "lz4", "lz4_encode")
APPS = (*COPY, "aggregate", "encode", "expr", "graph", "transcode", "base64", "utf8")


def source(name, variant):
    path = HERE if name in ("base64", "utf8") else DIR
    text = (path / f"{name}.prvb").read_text()
    if name == "transcode":
        text = (HERE / "utf8.prvb").read_text().replace("fn process", "fn validate") + text
    if name in COPY:
        span = (DIR / "span.prvb").read_text()
        if variant == "guarded":
            span = (DIR / "guarded.prvb").read_text()
        elif variant == "inline":
            span = span.replace(" || dst + len >", " {\n        return 2097153;\n    }\n    if dst + len >")
            span = span[span.index("fn transfer"):].replace(
                "    append(&x, &mut y, src, dst, len)", span.split(")\n{\n")[1].split("\n}")[0])
            span = span.replace("    let mut i", "    let a: @(src + len <= 2097152) = _;\n    let b: @(dst + len <= 2097152) = _;\n    let mut i")
        elif variant in ("invariant", "local"):
            span = span.replace("    while", "    let mut bound: @(i <= len) = _;\n    while")
            span = span.replace("i = i + 1;", "i = i + 1;\n        bound = _;")
        text = span + text
    return text


def variants(name):
    return ["span", "extent"] + (["guarded", "inline", "invariant", "local"] if name in COPY else [])


def build(args):
    root = args.out
    probe = root / "probe"
    if not probe.exists():
        compile_probe(adapter(root), probe)
    rng = random.Random(921)
    with (root / "compile.csv").open("w") as file:
        writer = csv.writer(file, lineterminator="\n")
        writer.writerow("app variant round elab_ms erase_ms lower_ms pack_ms verify_ms opt_ms object_ms size memcpy".split())
        for name in APPS:
            path = root / f"{name}.prvb"
            core = path.with_suffix(".core")
            ir = path.with_suffix(".json")
            for r in range(args.builds):
                keys = variants(name)
                rng.shuffle(keys)
                for key in keys:
                    obj = root / f"{name}-{key}.o"
                    path.write_text(source(name, key))
                    env = dict(os.environ, RUST_MIN_STACK="16777216")
                    for flag in ("LOCAL", "EXTENTS"):
                        env.pop(flag, None)
                    if key in ("extent", "local"):
                        env["EXTENTS" if key == "extent" else "LOCAL"] = "1"
                    start = time.monotonic_ns()
                    core.write_bytes(subprocess.check_output([args.driver, "elab", path, "--core"], env=env))
                    middle = time.monotonic_ns()
                    raw = subprocess.check_output([args.driver, "erase", "--plan", "facts", core], env=env)
                    ir.write_text(json.dumps(json.loads(raw, object_hook=integers)))
                    stop = time.monotonic_ns()
                    times = subprocess.check_output([probe, ir, obj, "native", "timings"], env=env).split()
                    assert len(times) == 5
                    calls = Path(str(obj)+".ll").read_text().count("call void @llvm.memcpy")
                    writer.writerow([name, key, r, (middle-start)/1e6, (stop-middle)/1e6,
                                     *map(float, times), obj.stat().st_size, calls])
                    file.flush()
                    if r == 0:
                        subprocess.run(["cc", "-shared", obj, "-o", obj.with_suffix(".so")], check=True)
            print(name, flush=True)


def lz4(data, decode=False):
    lib = ct.CDLL("liblz4.so.1")
    fn = lib.LZ4_decompress_safe if decode else lib.LZ4_compress_default
    buf = ct.create_string_buffer(CAP)
    n = fn(data, buf, len(data), CAP)
    assert n > 0
    return buf[:n]


def leb(n):
    return bytes([(n & 127) | 128]) + leb(n >> 7) if n >= 128 else bytes([n])


def fixtures(seed):
    rng = random.Random(seed)
    raw = rng.randbytes(300000)
    yield "base64", base64.b64encode(raw), raw
    yield "encode", raw + b"ok", base64.b64encode(raw + b"ok")
    text = "héllo 𝄞 ☃ world " * 18000
    yield "utf8", text.encode(), len(text)
    yield "transcode", text.encode(), text.encode("utf-16le")
    rows = [[str(i), 'foo,"bar"', 'line\nbreak', 'x'*rng.randrange(120)] for i in range(8000)]
    stream = io.StringIO()
    csv.writer(stream, lineterminator="\n").writerows(rows)
    yield "csv", stream.getvalue().encode(), "".join(",".join(row)+"\n" for row in rows).encode()
    pieces = [rng.randbytes(rng.randrange(256)) for _ in range(7000)]
    frames = [bytes([len(p)]) + p for p in pieces]
    yield "buffer", b"".join(frames), b"/".join(pieces)
    records = [rng.randbytes(1) + p for p in frames]
    yield "merge", b"".join(records), b"".join(sorted(records, key=lambda r: r[0]))
    chunks = [rng.randbytes(rng.randrange(2000)) for _ in range(950)]
    yield "binary", b"".join(struct.pack("<H", len(p))+p for p in chunks), b"".join(leb(len(p))+p for p in chunks)
    data = b"".join(p + bytes(48) + p for p in pieces[:3000])
    yield "lz4", lz4(data), data
    yield "lz4_encode", data, None
    sums = [0]*256
    for key, reading in zip(raw[::2], raw[1::2]):
        if reading != 255:
            sums[key] += reading
    yield "aggregate", raw, struct.pack("<256I", *sums)
    terms = [(rng.randrange(10000), rng.randrange(999), rng.randrange(100)) for _ in range(32000)]
    yield "expr", "".join(f"{a}+ {b}*{c}\n" for a,b,c in terms).encode(), b"".join(
        struct.pack("<I", a+b*c) for a,b,c in terms)
    edges = [rng.sample(range(65536), 4) for _ in range(65536)]
    seen, queue = {0}, [0]
    for node in queue:
        for v in edges[node]:
            if v not in seen:
                seen.add(v)
                queue.append(v)
    yield "graph", b"".join(struct.pack("<4H", *e) for e in edges), struct.pack(f"<{len(queue)}H", *queue)


def measure(args):
    rng = random.Random(499)
    x, y = ct.create_string_buffer(CAP), ct.create_string_buffer(CAP)
    with (args.out / f"runtime-{args.seed}.csv").open("w") as file:
        writer = csv.writer(file, lineterminator="\n")
        writer.writerow("app variant round bytes calls ns".split())
        for name, data, expected in fixtures(args.seed):
            assert len(data) <= CAP
            x[:len(data)] = data
            inputs = x, y, len(data), CAP, 0
            keys = variants(name)
            functions = {k: load(args.out / f"{name}-{k}.so") for k in keys}
            if expected is None:
                n = functions["span"](*inputs)
                assert n <= CAP and lz4(y[:n], True) == data
                expected = y[:n]
            count = expected if isinstance(expected, int) else len(expected)
            batches = {}
            for k, fn in functions.items():
                ct.memset(y, 165, CAP)
                start = time.thread_time_ns()
                assert fn(*inputs) == count, (name, k)
                batches[k] = max(1, min(5000, 4000000 // max(1, time.thread_time_ns()-start)))
                if isinstance(expected, bytes):
                    assert y[:count] == expected, (name, k)
            times = {k: [] for k in keys}
            for r in range(args.rounds):
                rng.shuffle(keys)
                for k in keys:
                    fn, reps = functions[k], batches[k]
                    ct.memset(y, 165, CAP)
                    start = time.thread_time_ns()
                    for _ in range(reps):
                        assert fn(*inputs) == count
                    elapsed = time.thread_time_ns() - start
                    if isinstance(expected, bytes):
                        assert y[:count] == expected
                    writer.writerow([name, k, r, len(data), reps, elapsed])
                    times[k].append(elapsed/reps)
            print(name, {k: round(statistics.median(t)/1000, 1) for k,t in times.items()}, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--driver", type=Path)
    parser.add_argument("--builds", type=int, default=3)
    parser.add_argument("--rounds", type=int, default=21)
    parser.add_argument("--seed", type=int, default=328)
    args = parser.parse_args()
    args.out = args.out.resolve()
    args.out.mkdir(parents=True, exist_ok=True)
    if args.driver:
        build(args)
    measure(args)

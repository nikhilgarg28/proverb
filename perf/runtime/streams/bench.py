"""Bounded whole-buffer processing, with correctness checks outside the clock."""
import argparse
import csv
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import random
import statistics
import struct
import sys
import tarfile
import tempfile
import time
import urllib.request
import zlib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "external"))
from run import adapter, command, integers

CAP = 2097152
FAIL = 0xffffffff
DATA = {
    "cantrbry.tar.gz": ("https://corpus.canterbury.ac.nz/resources/",
                        "f140e8a5b73d3f53198555a63bfb827889394a42f20825df33c810c3d5e3f8fb"),
    "twitter.json": ("https://raw.githubusercontent.com/miloyip/nativejson-benchmark/master/data/",
                     "a08b769f32b95f426cbc3abafcec65c1a19d3eb544d4ddf320eae142c99efc5d"),
    "citm_catalog.json": ("https://raw.githubusercontent.com/miloyip/nativejson-benchmark/master/data/",
                          "a73e7a883f6ea8de113dff59702975e60119b4b58d451d518a929f31c92e2059"),
}


def corpus(cache):
    cache.mkdir(exist_ok=True, parents=True)
    for filename, (url, digest) in DATA.items():
        path = cache / filename
        if not path.exists():
            with urllib.request.urlopen(url + filename, timeout=45) as response:
                content = response.read()
            if hashlib.sha256(content).hexdigest() != digest:
                raise ValueError(filename)
            path.write_bytes(content)
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(filename)
    with tarfile.open(cache / "cantrbry.tar.gz") as archive:
        files = {e.name: archive.extractfile(e).read() for e in archive if e.isfile()}
    assert len(files) == 11
    docs = {p: (cache / p).read_bytes() for p in DATA if p.endswith(".json")}
    docs["numbers"] = json.dumps([i * -0.125 for i in range(50000)]).encode()
    docs["strings"] = json.dumps(["abcd efgh " * (i % 90) for i in range(2000)]).encode()
    docs["escaped"] = json.dumps([['𝄞', 'a\n"b', '\\', None, True, False]] * 10000).encode()
    docs["malformed"] = docs["strings"].rstrip()[:-1] + b',]'
    rng = random.Random(173)
    keys = rng.sample(range(2**32), 52000)
    maps = {}
    for label in ["uniform", "skew", "bursts"]:
        data = bytearray()
        for i in range(262144):
            if label == "uniform":
                k = rng.choice(keys)
            elif label == "skew":
                k = keys[rng.randrange(64)] if rng.random() < .9 else rng.choice(keys)
            elif i % 32 == 0:
                k = rng.choice(keys)
            data.extend(struct.pack("<I", k))
        maps[label] = bytes(data)
    return files, docs, maps


def frequencies(data):
    counts = {}
    result = bytearray()
    for (key,) in struct.iter_unpack("<I", data):
        counts[key] = counts.get(key, 0) + 1
        result.extend(struct.pack("<I", counts[key]))
    return bytes(result)


def sources():
    for name, common, helpers in [
        ("inflate", ["word"], ["adler", "copy", "symbols"]),
        ("deflate", ["word"], ["adler", "prefix"]),
        ("json", ["word"], ["plain"]),
        ("map", [], []),
    ]:
        for variant in (["", "scalar"] if helpers else [""]):
            parts = [HERE / f"{part}.prvb" for part in common]
            parts.extend(HERE / variant / f"{part}.prvb" for part in helpers)
            if name == "json":
                parts.append(HERE / "grammar.prvb")
            parts.append(HERE / f"{name}.prvb")
            src = "\n".join(part.read_text() for part in parts)
            yield name + ("_scalar" if variant else ""), src


def build(root, driver):
    probe = adapter(root / "probe", harness=HERE / "adapter.rs")
    for name, src in sources():
        compile_one(root, driver, probe, name, src)
    command("cc", "-O3", "-march=native", "-fPIC", "-shared", HERE / "peer.c",
            "-l:libdeflate.so.0", "-o", root / "c.so")
    command("cargo", "build", "--locked", "--release", "--target-dir", root / "rust",
            cwd=HERE / "rust", env=dict(os.environ, RUSTFLAGS="-Ctarget-cpu=native"))


def compile_one(root, driver, probe, name, source):
    path = root / f"{name}.prvb"
    path.write_text(source)
    core = root / "core.json"
    core.write_text(command(driver, "elab", path, "--core",
                            env=dict(os.environ, RUST_MIN_STACK="16777216")))
    program = json.loads(command(driver, "erase", "--plan", "facts", core), object_hook=integers)
    ir = root / "ir.json"
    ir.write_text(json.dumps(program))
    obj = root / f"{name}.o"
    command(probe, ir, obj, "native")
    command("cc", "-shared", obj, "-o", root / f"{name}.so")


def load(path, entry="bench"):
    fn = getattr(ct.CDLL(str(path)), entry)
    fn.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_uint32, ct.c_uint32, ct.c_uint32]
    fn.restype = ct.c_uint32
    return fn


def peers(root):
    rust = load(root / "rust/release/libstream_peers.so", "peer")
    c = load(root / "c.so", "peer")
    bins = {}
    for op, name in enumerate(("inflate", "deflate", "json")):
        bins[name] = {"proverb": (load(root / f"{name}.so"), 0)}
        bins[name]["scalar"] = load(root / f"{name}_scalar.so"), 0
        if name == "json":
            bins[name]["serde_json"] = rust, 4
        else:
            bins[name].update(miniz_oxide=(rust, op), zlib_rs=(rust, op+2), libdeflate=(c, op))
    for name, task in [("inflate", "zlib_read"), ("deflate", "zlib_write")]:
        bins[task] = {k: (fn, 1 if k in ("proverb", "scalar") else op+8)
                      for k, (fn, op) in bins[name].items()}
    bins["map"] = {"proverb": (load(root / "map.so"), 0), "rust": (rust, 5),
                   "gcc": (load(root / "c.so", "counts"), 0)}
    return bins


class Object(list):
    pass


def tape(value):
    if isinstance(value, Object):
        return b"{" + b"".join(b'"' + tape(v) for _, v in value) + b"}"
    if isinstance(value, list):
        return b"[" + b"".join(map(tape, value)) + b"]"
    if isinstance(value, str):
        return b'"'
    if value is None:
        return b'n'
    if isinstance(value, bool):
        return b't' if value else b'f'
    return b'0'


def expected(data):
    return tape(json.loads(data.decode(), object_pairs_hook=Object))


def unpack(data, wbits):
    d = zlib.decompressobj(wbits)
    out = d.decompress(data)
    assert d.eof and not d.unused_data
    return out


def check(bins):
    x, y = ct.create_string_buffer(CAP), ct.create_string_buffer(CAP)
    rng = random.Random(206)
    encode = bins["deflate"]["proverb"][0]
    decode = bins["inflate"]["proverb"][0]
    parse = bins["json"]["proverb"][0]
    assert encode(x, y, 1048577, CAP, 0) == FAIL
    assert encode(x, y, 50, 49, 0) == FAIL
    assert decode(x, y, CAP, CAP, 0) == FAIL
    assert parse(x, y, CAP+1, CAP, 0) == FAIL
    for size in [0, 1, 2, 3, 7, 9, 258, 259, 5552, 65535, 65536, 1048576]:
        for a in (b'a' * size, rng.randbytes(size), (b'hello world'*size)[:size]):
            for mode, bits in enumerate((-15, 15)):
                x[:size] = a
                n = encode(x, y, size, CAP, mode)
                assert n < CAP and unpack(y[:n], bits) == a
                assert decode(y, x, n, size, mode) == size and x[:size] == a
                if mode:
                    y[n-1] = y[n-1][0] ^ 1
                    assert decode(y, x, n, size, mode) == FAIL
                for level, strategy in [(0, 0), (6, zlib.Z_FIXED), (9, 0), (5, zlib.Z_HUFFMAN_ONLY)]:
                    obj = zlib.compressobj(level, wbits=bits, strategy=strategy)
                    mid = size//2
                    b = obj.compress(a[:mid]) + obj.flush(zlib.Z_SYNC_FLUSH)
                    b += obj.compress(a[mid:]) + obj.flush()
                    x[:len(b)] = b
                    assert decode(x, y, len(b), size, mode) == size and y[:size] == a
                    assert decode(x, y, len(b)-1, size, mode) == FAIL
                    if size:
                        assert decode(x, y, len(b), size-1, mode) == FAIL
    for b in (b'', b'\x07', b'\x01\0\0\0\0', b'\x03\x02\0', b'\x03\x00x', b'\x05\0\x92\x04'):
        x[:len(b)] = b
        assert decode(x, y, len(b), CAP, 0) == FAIL
    valid = [b'0', b'[]', b' [ -0.2E-9, {"x":null,"x":2} ] ', b'{}', b'"\\uD800\\uDC00"',
             b'['*128+b']'*128, '"𝄞ÿ€"'.encode(), b'"\\b\\f\\r\\n\\t\\/\\\\\\""']
    # Exercise all lanes of the plain-string skip, including near the tail.
    for i in range(16):
        for code in range(256):
            data = b'"' + b'a' * i + bytes([code]) + b'z' * 10 + b'"'
            x[:len(data)] = data
            good = 32 <= code < 128 and code not in (34, 92)
            want = 1 if good else FAIL
            assert parse(x, y, len(data), CAP, 0) == want, (i, code)
    for data in valid:
        x[:len(data)] = data
        ref = expected(data)
        assert parse(x, y, len(data), len(ref), 0) == len(ref) and y[:len(ref)] == ref, data
        assert parse(x, y, len(data), len(ref)-1, 0) == FAIL
    for data in [b'', b' ', b'null true', b'[,] ', b'[1,]', b'{"x":}', b'{x:3}', b'{"x":1,}',
                 b'01', b'-', b'1.', b'1e+', b'NaN', b'\x0b0', b'"\x01"', b'"\\z"', b'"\\udc00"',
                 b'"\\ud800"', b'"\\u000g"', b'"\xc0\x80"', b'"\xf4\x90\x80\x80"', b'"\xed\xa0\x80"',
                 b'['*129 + b']'*129]:
        x[:len(data)] = data
        assert parse(x, y, len(data), CAP, 0) == FAIL, data

    for keys in [[0, 0xffffffff, 0, 1] * 20000, list(range(65536)), list(range(65537))]:
        data = struct.pack(f"<{len(keys)}I", *keys)
        x[:len(data)] = data
        ref = frequencies(data)
        for fn, op in bins["map"].values():
            n = fn(x, y, len(data), CAP, op)
            if len(keys) == 65537:
                assert n == FAIL
            else:
                assert n == len(data) and y[:n] == ref


def differential(bins, trials):
    """Compare complete streams and single-bit changes with system zlib."""
    rng = random.Random(904)
    x, y = ct.create_string_buffer(CAP), ct.create_string_buffer(CAP)
    encode = bins["deflate"]["proverb"][0]
    decode = bins["inflate"]["proverb"][0]
    for k in range(trials):
        size = rng.randrange(65537)
        width = rng.randrange(1, 9)
        sample = rng.randbytes(rng.randrange(1, size+2))
        sample = sample.translate(bytes(i % (1 << width) for i in range(256)))
        data = (sample * (1 + size//len(sample)))[:size]
        x[:size] = data
        mode = k % 2
        bits = 15 if mode else -15
        n = encode(x, y, size, CAP, mode)
        assert n < CAP and unpack(y[:n], bits) == data, k
        raw = zlib.compress(data, k % 10, wbits=bits)
        x[:len(raw)] = raw
        assert decode(x, y, len(raw), size, mode) == size and y[:size] == data, k
        for _ in range(4):
            i = rng.randrange(len(raw))
            x[i] = raw[i] ^ (1 << rng.randrange(8))
            try:
                ref = unpack(x[:len(raw)], bits)
            except (zlib.error, AssertionError):
                ref = None
            n = decode(x, y, len(raw), CAP, mode)
            if ref is None or len(ref) > CAP:
                assert n == FAIL, (k, i, n)
            else:
                assert n == len(ref) and y[:n] == ref, (k, i, n)
            x[i] = raw[i]


def measure(bins, files, docs, maps, rounds, stream):
    writer = csv.writer(stream, lineterminator="\n")
    writer.writerow(["task", "file", "peer", "round", "bytes", "output", "calls", "elapsed_ns"])
    rng = random.Random(1729)
    x, y = ct.create_string_buffer(CAP), ct.create_string_buffer(CAP)
    for task, variants in bins.items():
        for name, data in {"json": docs, "map": maps}.get(task, files).items():
            bits = 15 if task.startswith("zlib") else -15
            src = zlib.compress(data, 6, wbits=bits) if task in ("inflate", "zlib_read") else data
            ref = frequencies(data) if task == "map" else data
            if task == "json":
                ref = None if name == "malformed" else expected(data)
            if len(src) > CAP:
                raise ValueError(name)
            x[:len(src)] = src
            calls, sizes = {}, {}
            times = {key: [] for key in variants}
            for key, (fn, op) in variants.items():
                args = (x, y, len(src), CAP, op)
                ct.memset(y, 165, CAP)
                n = fn(*args)
                sizes[key] = n
                if task in ("deflate", "zlib_write"):
                    assert n < CAP and unpack(y[:n], bits) == data, (name, key, n)
                elif ref is None:
                    assert n == FAIL, (name, key, n)
                else:
                    assert len(ref) == n and y[:n] == ref, (name, key, n)
                if task == "zlib_read":
                    x[len(src)-1] = src[-1] ^ 1
                    assert fn(*args) == FAIL, (task, name, key, "wrong checksum accepted")
                    x[len(src)-1] = src[-1]
                start = time.thread_time_ns()
                fn(*args)
                ns = time.thread_time_ns() - start
                calls[key] = max(1, min(4096, 4000000 // max(ns, 1)))
            keys = list(variants)
            for r in range(rounds):
                rng.shuffle(keys)
                for key in keys:
                    fn, op = variants[key]
                    args = (x, y, len(src), CAP, op)
                    count, want = calls[key], sizes[key]
                    start = time.thread_time_ns()
                    for _ in range(count):
                        if fn(*args) != want:
                            raise ValueError((name, key))
                    ns = time.thread_time_ns() - start
                    if task in ("deflate", "zlib_write"):
                        assert unpack(y[:want], bits) == data
                    elif ref is not None:
                        assert y[:want] == ref
                    times[key].append(ns/count)
                    writer.writerow([task, name, key, r, len(data), want, count, ns])
            print(task, name, *(f"{k} {len(data)*1e9/2**20/statistics.median(t):.1f}"
                                for k, t in times.items()), file=sys.stderr, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--driver", type=Path, required=True)
    parser.add_argument("--cache", type=Path, default=Path.home()/".cache"/"proverb-streams")
    parser.add_argument("--rounds", type=int, default=15)
    parser.add_argument("--trials", type=int, default=1000)
    parser.add_argument("--cpu", type=int, help="pin measurements to one Linux CPU")
    args = parser.parse_args()
    if not __debug__ or args.rounds < 1 or args.trials < 0:
        parser.error("require assertions and positive rounds")
    files, docs, maps = corpus(args.cache)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        build(root, args.driver.resolve())
        bins = peers(root)
        check(bins)
        check({name: {"proverb": v["scalar"]} if "scalar" in v else v for name, v in bins.items()})
        differential(bins, args.trials)
        if args.cpu is not None:
            os.sched_setaffinity(0, {args.cpu})
        measure(bins, files, docs, maps, args.rounds, sys.stdout)


if __name__ == "__main__":
    main()

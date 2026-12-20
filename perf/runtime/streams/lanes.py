"""Handwritten kernel comparisons on x86-64 with AVX-512BW, BMI2 and POPCNT."""
import argparse
import csv
import ctypes as ct
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import time

from bench import CAP, HERE, adapter, command, integers, load

SRC = HERE / "lanes"
NAMES = sorted(p.stem for p in SRC.glob("*.prvb"))
U = ct.c_uint32
P = ct.c_void_p
MASK = 0xffffffff


class Input(ct.Structure):
    _fields_ = [("x", P), ("y", P), ("n", U), ("capacity", U)]


def peers(root):
    command("cc", "-O3", "-march=native", "-shared", "-fPIC", SRC/"peer.c", "-o", root/"c.so")
    command("cc", "-shared", "-fPIC", SRC/"kernels.S", "-o", root/"asm.so")
    command("cc", "-O3", "-shared", "-fPIC", SRC/"batch.c", "-o", root/"batch.so")
    command("rustc", "-O", "-Ctarget-cpu=native", "--crate-type=cdylib",
            SRC/"peer.rs", "-o", root/"rust.so")


def build(root, streams, rounds):
    rng = random.Random(704)
    with (root/"cost.csv").open("w") as out:
        w = csv.writer(out, lineterminator="\n")
        w.writerow(["kernel", "round", "peer", "lower_ms", "packing_ms",
                    "verify_ms", "optimize_ms", "object_ms"])
        for name in NAMES:
            for key in ("old", "new"):
                ir = root/key/f"{name}.Full.json"
                ir.write_text(json.dumps(json.loads(ir.read_text(), object_hook=integers)))
            for r in range(rounds):
                for key in rng.sample(["old", "new"], 2):
                    ir = root/key/f"{name}.Full.json"
                    obj = ir.with_suffix(".o")
                    times = command(streams, ir, obj, "native", "timings", key).split()
                    assert len(times) == 5
                    w.writerow([name, r, key, *times])
                    if r == 0:
                        command("cc", "-shared", obj, "-o", obj.with_suffix(".so"))
                        obj.with_suffix(".asm").write_text(command("objdump", "-d", "-Mintel", obj))
            a, b = [root/k/f"{name}.Full.o" for k in ("old", "new")]
            print(name, "identical" if a.read_bytes() == b.read_bytes() else "changed", flush=True)


def inputs(name, rng, small):
    # All five entries see the same two initialized, disjoint 2 MiB arrays.
    cap = {"image": 65536, "lz": 258, "probe": 256}.get(name, CAP)
    short = name in ("lz", "probe")
    data = rng.randbytes(cap)
    if name == "decimal":
        data = bytes(48 + b % 10 for b in data)
    if name == "json":
        data = bytes(b & 127 for b in data)
    if name == "probe":
        data = bytes(b or 1 for b in data)
    other = data if name == "lz" else rng.randbytes(cap)
    x, y = ct.create_string_buffer(data, CAP), ct.create_string_buffer(other, CAP)
    checks = list(range(130)) + [cap-1, cap] + [rng.randint(0, cap) for _ in range(32)]
    timed = ([cap]*12 if short else [cap, cap-1, 32768, 32769, 8191, 1024])
    if small:
        timed = [1, 2, 3, 4, 7, 8, 12, 15, 16, 31, 32, 63]
    for measure, lengths in ((False, checks), (True, timed)):
        for idx, n in enumerate(lengths):
            if name == "decimal":
                n -= n % 8
            capacity = rng.randint(max(n, 1), CAP)
            if short:
                hit = ([0, 1, 3, 7, 15, 16, 31, 63, 64, 127, cap-1, cap][idx]
                       if measure else rng.randint(0, n))
                if small and measure:
                    hit = min(hit, n)
                if hit < n:
                    if name == "lz":
                        y[hit] = data[hit] ^ 1
                    else:
                        x[hit] = 0
                expected = hit
            else:
                s = data[:n]
                if name == "decimal":
                    expected = sum(int(s[i:i+8]) for i in range(0, n, 8))
                elif name == "dot":
                    expected = sum(a*b for a, b in zip(s, other))
                elif name in ("image", "ring"):
                    expected = sum(s)
                elif name == "ascii":
                    expected = sum(b >= 128 for b in s)
                else:
                    alphabet = {"json": b"{}[],:", "csv": b',\n"',
                                "base64": b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"}[name]
                    expected = sum(s.count(c) for c in alphabet)
            yield measure, x, y, n, capacity, expected & MASK
            if short and hit < n:
                (y if name == "lz" else x)[hit] = data[hit]


def runtime(root, rounds):
    batch = ct.CDLL(str(root/"batch.so")).batch
    batch.argtypes = [P, ct.POINTER(Input), U, U]
    batch.restype = U
    with (root/"runtime.csv").open("w") as out:
        w = csv.writer(out, lineterminator="\n")
        w.writerow(["kernel", "round", "peer", "calls", "elapsed_ns"])
        for label in [*NAMES, "lz_short", "probe_short"]:
            name = label.removesuffix("_short")
            rng = random.Random(328)
            fs = {k: load(root/k/f"{name}.Full.so") for k in ("old", "new")}
            fs.update({k: load(root/f"{k}.so", name) for k in ("asm", "c", "rust")})
            saved, cases, checksum = [], [], 0
            for timed, x, y, n, cap, want in inputs(name, rng, name != label):
                for key, f in fs.items():
                    got = f(x, y, n, cap, 0)
                    assert got == want, (name, key, n, cap, got, want)
                if timed:
                    if name in ("lz", "probe"):
                        x, y = type(x).from_buffer_copy(x), type(y).from_buffer_copy(y)
                    saved.append((x, y))
                    cases.append(Input(ct.addressof(x), ct.addressof(y), n, cap))
                    checksum += want
            buf = (Input * len(cases))(*cases)
            reps = 20000 if name in ("lz", "probe") else (250 if name == "image" else 4)
            for r in range(-1, rounds):
                for k in rng.sample(list(fs), len(fs)):
                    start = time.thread_time_ns()
                    result = batch(fs[k], buf, len(buf), reps)
                    elapsed = time.thread_time_ns() - start
                    assert result == (checksum * reps) & MASK
                    if r >= 0:
                        w.writerow([label, r, k, len(buf)*reps, elapsed])
            print(label, "checked", flush=True)
            out.flush()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("old", "new", "out"):
        parser.add_argument("--"+arg, type=Path, required=True)
    parser.add_argument("--cpu", type=int, required=True)
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions required")
    root = args.out.resolve()
    root.mkdir(parents=True)
    streams = adapter(root/"streams", harness=HERE/"adapter.rs")
    peers(root)
    os.sched_setaffinity(0, {args.cpu})
    for k in ("old", "new"):
        d = root/k
        d.mkdir()
        for p in SRC.glob("*.prvb"):
            shutil.copy(p, d)
        with (root/f"{k}.csv").open("w") as out:
            subprocess.run([getattr(args, k).resolve(), *sorted(d.glob("*.prvb"))],
                           stdout=out, check=True)
    build(root, streams, 11)
    runtime(root, 21)


if __name__ == "__main__":
    main()

"""Compare the cumulative checked-Core plans, using one elaboration per file."""
import argparse
import csv
import json
import ctypes as ct
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import time
import tempfile

import bench
import bounds
import json_match
import orders
from bench import HERE, command

LEVELS = ("Reference", "Facts", "Guards", "Semantic", "Compact", "Full")
STREAMS = ("map", "deflate", "inflate", "json")
EXTERNAL = HERE.parent / "external"


def emit(root, streams, external):
    with (root / "objects.csv").open("w") as out:
        log = csv.writer(out, lineterminator="\n")
        log.writerow(["case", "policy", "same_ir", "same_object", "bytes"])
        for src in sorted(root.glob("*.prvb")):
            name = src.stem
            signature = re.search(r"fn distance\(([^)]*)\)", src.read_text())
            for level in LEVELS:
                ir = root / f"{name}.{level}.json"
                program = json.loads(ir.read_text(), object_hook=bench.integers)
                ir.write_text(json.dumps(program))
                obj = ir.with_suffix(".o")
                if signature:
                    args = re.findall(r"\[u(\d+); (\d+)\]", signature[1])
                    bits, length = args[0]
                    command(external, ir, obj, bits, str(len(args)), "native", length)
                else:
                    command(streams, ir, obj, "native")
                    command("cc", "-shared", obj, "-o", obj.with_suffix(".so"))
                if level == "Reference":
                    before, original = ir.read_bytes(), obj.read_bytes()
                log.writerow([name, level, before == ir.read_bytes(),
                              original == obj.read_bytes(), obj.stat().st_size])
            out.flush()


def costs(root, streams):
    rng = random.Random(123)
    with (root / "backend.csv").open("w") as out:
        log = csv.writer(out, lineterminator="\n")
        log.writerow(["case", "round", "policy", "lower_ms", "packing_ms",
                      "verify_ms", "optimize_ms", "object_ms"])
        for name in (*STREAMS, "padded", "normal"):
            for i in range(15):
                for key in rng.sample(LEVELS, len(LEVELS)):
                    ir = root / f"{name}.{key}.json"
                    obj = root / "trial.o"
                    vals = command(streams, ir, obj, "native", "timings").split()
                    assert len(vals) == 5 and obj.read_bytes() == ir.with_suffix(".o").read_bytes()
                    log.writerow([name, i, key, *vals])


def libraries(root, name):
    return {level: bench.load(root / f"{name}.{level}.so") for level in LEVELS}


def applications(root, cache, rounds):
    files, _, maps = bench.corpus(cache)
    peers = {name: {k: (v, 0) for k, v in libraries(root, name).items()}
             for name in STREAMS if name != "json"}
    for key in LEVELS:
        bounds.identical({"base": peers["deflate"]["Reference"],
                          "proverb": peers["deflate"][key]}, files)
    bench.differential({k: {"proverb": peers[k]["Full"]} for k in ("deflate", "inflate")}, 250)
    buf = json_match.Buffers()
    parsers = libraries(root, "json")
    json_match.check(parsers, buf, 500)
    docs = json_match.fixtures(cache)
    with (root / "streams.csv").open("w") as out:
        bench.measure(peers, files, docs, maps, rounds, out)
    with (root / "json.csv").open("w") as out:
        json_match.measure(parsers, buf, docs, rounds, out)


def probes(root, rounds):
    rng = random.Random(328)
    data = rng.randbytes(bench.CAP)
    x, y = ct.create_string_buffer(data, bench.CAP), ct.create_string_buffer(bench.CAP)
    with (root / "probes.csv").open("w") as out:
        log = csv.writer(out, lineterminator="\n")
        log.writerow(["case", "round", "policy", "calls", "elapsed_ns"])
        for name in ("chunk", "padded", "normal", "checked_lookup", "forward"):
            variants = libraries(root, name)
            inputs = []
            for i in range(256):
                limit = 2**32 - 1 if name == "normal" else bench.CAP
                n = rng.randint(1, limit) if i > 1 else (1, limit)[i]
                offset = rng.randrange(n) if i > 1 else n - 1
                if name in ("chunk", "padded"):
                    size = [0, 1, 63, 64, 65, bench.CAP][i] if i < 6 else rng.randrange(65536)
                    args, expected = (size, rng.randint(size, bench.CAP), 0), sum(data[:size])
                elif name == "normal":
                    args, expected = (offset, n, rng.randint(n, limit)), offset
                elif name == "checked_lookup":
                    args, expected = (offset, n, 0), data[offset]
                else:
                    args, expected = (offset % 128, n, 0), n
                for fn in variants.values():
                    assert fn(x, y, *args) == expected
                inputs.append((x, y, *args))
            # Python call overhead dominates tiny probes. Use those for
            # differential and code-size checks only.
            if name in ("chunk", "padded"):
                for r in range(rounds):
                    for key in rng.sample(LEVELS, len(LEVELS)):
                        start = time.thread_time_ns()
                        for args in inputs:
                            variants[key](*args)
                        log.writerow([name, r, key, len(inputs), time.thread_time_ns()-start])


def portable(root, streams, measure, rounds):
    # Isolate the contribution of wide SIMD and compare with a direct
    # index control on the same inputs. Only change address calculation.
    direct = root / "direct"
    direct.mkdir()
    source = (root / "padded.prvb").read_text()
    assert source.count("i % capacity") == 1
    path = direct / "direct.prvb"
    path.write_text(source.replace("i % capacity", "i"))
    (direct / "erase.csv").write_text(command(measure, path))
    for cpu in ("native", "x86-64"):
        variants = {}
        for level in (*LEVELS, "Direct"):
            label = f"{cpu}-{level}"
            ir = (direct / "direct.Reference.json" if level == "Direct"
                  else root / f"padded.{level}.json")
            obj = direct / f"{label}.o"
            command(streams, ir, obj, cpu)
            command("cc", "-shared", obj, "-o", obj.with_suffix(".so"))
            variants[level] = bench.load(obj.with_suffix(".so"))
        assert (direct / f"{cpu}-Full.o").read_bytes() == (direct / f"{cpu}-Direct.o").read_bytes()
        rng = random.Random(492)
        data = rng.randbytes(bench.CAP)
        x, y = ct.create_string_buffer(data, bench.CAP), ct.create_string_buffer(bench.CAP)
        inputs = []
        for size in [0, 1, 31, 32, 33, 65535, bench.CAP] + [rng.randrange(65536) for _ in range(128)]:
            args = (x, y, size, rng.randint(size, bench.CAP), 0)
            want = sum(data[:size])
            for fn in variants.values():
                assert fn(*args) == want
            inputs.append(args)
        with (root / f"{cpu}.csv").open("w") as out:
            log = csv.writer(out, lineterminator="\n")
            log.writerow(["case", "round", "policy", "calls", "elapsed_ns"])
            for r in range(rounds):
                for key in rng.sample(list(variants), len(variants)):
                    start = time.thread_time_ns()
                    for args in inputs:
                        variants[key](*args)
                    log.writerow([cpu, r, key, len(inputs), time.thread_time_ns()-start])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("out", "cache", "measure"):
        parser.add_argument("--" + key, required=True, type=Path)
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--rounds", type=int, default=21)
    args = parser.parse_args()
    if not __debug__ or args.rounds < 1:
        parser.error("enable assertions and use positive rounds")
    root = args.out.resolve()
    root.mkdir(parents=True)
    with tempfile.TemporaryDirectory() as d:
        orders.sources(Path(d))
        for name in STREAMS:
            shutil.copy(Path(d) / f"{name}.prvb", root)
    for directory in (EXTERNAL, HERE / "planning"):
        for src in directory.glob("*.prvb"):
            shutil.copy(src, root)
    streams = bench.adapter(root / "streams", harness=HERE / "adapter.rs")
    external = bench.adapter(root / "external")
    os.sched_setaffinity(0, {args.cpu})
    with (root / "erase.csv").open("w") as out:
        subprocess.run([args.measure.resolve(), *sorted(root.glob("*.prvb"))], stdout=out, check=True)
    emit(root, streams, external)
    costs(root, streams)
    probes(root, args.rounds)
    applications(root, args.cache, args.rounds)
    portable(root, streams, args.measure.resolve(), args.rounds)


if __name__ == "__main__":
    main()

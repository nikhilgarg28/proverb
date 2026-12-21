"""Paired controls for DEFLATE speed and bitstream identity. See CODECS.md."""
import argparse
import ctypes as ct
import os
from pathlib import Path
import random
import struct
import sys
import tempfile

import bench
from bench import CAP, FAIL, HERE, command

BASE = "f85c9a3ce3ef3a934b21f678949850eb45fac6fc"
DECODERS = ("inflate", "zlib_read")
ENCODERS = ("deflate", "zlib_write")


# Rejected experiment, elaborated and checked like the main program.
# Three codes consume at most 45 of the available 57 bits. Stop at a
# match, end marker or invalid entry without consuming it.
EXTRA_LITERALS = """
                    let mut tail = reservoir >> (used as u64);
                    let mut slot = 0u32;
                    while slot < 2 {
                        let following = lookup(&literals, u32::truncate(tail), lm);
                        if following == 0 || (following >> 8) >= 256 {
                            break;
                        }
                        if out >= limit {
                            return 4294967295;
                        }
                        let k = out as usize;
                        if k < 2097152 {
                            y[k] = u8::truncate(following >> 8);
                        }
                        out = out.wrapping_add(1);
                        p = p.wrapping_add(following & 15);
                        tail = tail >> ((following & 15) as u64);
                        slot = slot + 1;
                    }
"""


def build_controls(root, driver):
    # Re-elaborate the original source with today's driver, adapter and LLVM.
    for task, helpers in [("inflate", ["copy", "symbols"]), ("deflate", ["prefix"])]:
        parts = ["word", "adler", *helpers, task]
        old = "\n".join(command("git", "show", f"{BASE}:perf/runtime/streams/{name}.prvb",
                                cwd=HERE) for name in parts)
        probe = root / "probe/adapter"
        bench.compile_one(root, driver, probe, f"before_{task}", old)
        if task == "inflate":
            src = (root / "inflate.prvb").read_text()
            guard = "if chunks("
            literal = "y[j] = u8::truncate(sym);\n                    }\n                    out = out.wrapping_add(1);"
            if src.count(guard) != 1 or src.count(literal) != 1:
                raise ValueError("unexpected decoder control points")
            byte_copy = src.replace(guard, "if false && chunks(")
            bench.compile_one(root, driver, probe, "byte_copy", byte_copy)
            bench.compile_one(root, driver, probe, "batch", src.replace(literal, literal + EXTRA_LITERALS))
    command("rustc", "--edition=2024", "-O", "-Ctarget-cpu=native", "--crate-type=cdylib",
            HERE / "matched.rs", "-o", root / "matched.so")


def variants(root, bins):
    tasks = {}
    for pair, entry in [(DECODERS, "bench"), (ENCODERS, "encode")]:
        for mode, task in enumerate(pair):
            group = {k: v for k, v in bins[task].items() if k != "scalar"}
            group["before"] = bench.load(root / f"before_{pair[0]}.so"), mode
            group["matched_rust"] = bench.load(root / "matched.so", entry), mode
            if pair == DECODERS:
                for name in ("byte_copy", "batch"):
                    group[name] = bench.load(root / f"{name}.so"), mode
            tasks[task] = group
    return tasks


def known_match(distance, length):
    # Stored block seeds the history. The last block is a fixed Huffman
    # match of exactly the requested length and distance, then end-of-block.
    seed = bytes((i*37+13) & 255 for i in range(distance))
    stream = struct.pack("<BHH", 0, distance, distance ^ 65535) + seed
    bits = [1, 1, 0]

    def push(value, width, reverse=False):
        digits = [(value >> i) & 1 for i in range(width)]
        bits.extend(reversed(digits) if reverse else digits)

    # RFC 1951 tables. Literal codes 257..279 have 7 bits, 280..285 have 8.
    bases = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35,
             43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258]
    i = max(j for j, base in enumerate(bases) if base <= length)
    push(i+1 if i < 23 else 169+i, 7 if i < 23 else 8, True)
    push(length-bases[i], 0 if length == 258 else max(0, i//4-1))
    base = 1
    for symbol in range(30):
        width = max(0, symbol//2-1)
        if distance < base + (1 << width):
            push(symbol, 5, True)
            push(distance-base, width)
            break
        base += 1 << width
    push(0, 7)
    block = sum(bit << i for i, bit in enumerate(bits))
    return stream + block.to_bytes((len(bits)+7)//8, "little"), seed


def boundaries(fn):
    x, y = ct.create_string_buffer(CAP), ct.create_string_buffer(CAP)
    # Cross the last full-size block boundary in the 2 MiB buffer.
    for level, ref in [(0, b"z" * (CAP-256)), (6, b"0123456789abcdef" * (CAP//16))]:
        raw = bench.zlib.compress(ref, level, wbits=-15)
        assert len(raw) <= CAP-7
        x[:len(raw)] = raw
        assert fn(x, y, len(raw), len(ref), 0) == len(ref) and y[:len(ref)] == ref
        assert fn(x, y, len(raw), len(ref)-1, 0) == FAIL
    for d in [1, 2, 7, 8, 15, 16, 17, 31, 32, 255, 256, 257, 32768]:
        for length in [3, 7, 15, 16, 17, 31, 32, 33, 129, 257, 258]:
            data, seed = known_match(d, length)
            ref = seed + (seed * (1 + length//d))[:length]
            assert bench.unpack(data, -15) == ref
            x[:len(data)] = data
            for slack in [-1, 0, 1, 14, 15, 16]:
                limit = len(ref) + slack
                # Poison the whole destination. Correct bytes from the preceding
                # tight-buffer fallback could mask an overlapping wide load.
                ct.memset(y, 173, limit+32)
                n = fn(x, y, len(data), limit, 0)
                assert y[limit:limit+32] == bytes([173])*32, (d, length, slack)
                if slack < 0:
                    assert n == FAIL
                else:
                    assert n == len(ref) and y[:n] == ref, (d, length, slack)
            for cut in range(d+5, len(data)):
                assert fn(x, y, cut, CAP, 0) == FAIL, (d, length, cut)


def identity(tasks, files, trials):
    rng = random.Random(191)
    x, y = ct.create_string_buffer(CAP), ct.create_string_buffer(CAP)
    for i in range(-len(files), trials):
        if i < 0:
            data = list(files.values())[i]
        else:
            size = rng.randrange(1, 32769)
            seed = rng.randbytes(rng.randrange(1, size+1))
            data = (seed * (size//len(seed)+1))[:size]
        x[:len(data)] = data
        for mode, task in enumerate(ENCODERS):
            expected = None
            for key in ("before", "matched_rust", "proverb"):
                fn, op = tasks[task][key]
                cap = len(data) + len(data)//8 + 16
                ct.memset(y, 173, cap+16)
                n = fn(x, y, len(data), cap, op)
                assert n <= cap and y[cap:cap+16] == bytes([173])*16
                if expected is None:
                    expected = y[:n]
                    assert bench.unpack(expected, 15 if mode else -15) == data
                assert y[:n] == expected, (i, task, key)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--driver", type=Path, required=True)
    parser.add_argument("--cache", type=Path, default=Path.home()/".cache"/"proverb-streams")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--canterbury-only", action="store_true",
                        help="time only Canterbury after all correctness checks")
    parser.add_argument("--rounds", type=int, default=21)
    parser.add_argument("--trials", type=int, default=1000)
    args = parser.parse_args()
    if not __debug__ or args.rounds < 1 or args.trials < 0:
        parser.error("enable assertions and use positive rounds and nonnegative trials")
    files, docs, _ = bench.corpus(args.cache)
    # Keep stress cases separate from the eleven-file aggregate.
    files.update({"extra/twitter": docs["twitter.json"],
                  "extra/catalog": docs["citm_catalog.json"][:1 << 20],
                  "extra/random": random.Random(23).randbytes(1 << 19),
                  "extra/overlap": b"abcde" * 100000,
                  "extra/periodic": bytes(range(256))*2048})
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        driver = args.driver.resolve()
        bench.build(root, driver)
        build_controls(root, driver)
        bins = bench.peers(root)
        tasks = variants(root, bins)
        for key in ("proverb", "matched_rust", "before", "batch", "byte_copy", "scalar"):
            test = bins.copy()
            for task in ("inflate", "deflate"):
                group = bins[task] if key == "scalar" else tasks[task]
                test[task] = {"proverb": group.get(key, group["proverb"])}
            bench.check(test)
            boundaries(test["inflate"]["proverb"][0])
            if key in ("proverb", "matched_rust"):
                bench.differential(test, args.trials)
            print("checked", key, file=sys.stderr, flush=True)
        identity(tasks, files, args.trials)
        if args.cpu is not None:
            os.sched_setaffinity(0, {args.cpu})
        if args.canterbury_only:
            files = {k: v for k, v in files.items() if not k.startswith("extra/")}
        bench.measure(tasks, files, {}, {}, args.rounds, sys.stdout)


if __name__ == "__main__":
    main()

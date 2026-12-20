"""Replay DEFLATE candidate comparisons and JSON byte scans on corpus data."""
import argparse
import csv
import ctypes as ct
from pathlib import Path
import random
import time

from bench import CAP, corpus, load
from lanes import Input, MASK, P, U


def candidates(data):
    # Same single-candidate table, skipped positions and 32 KiB distance
    # cutoff as deflate.prvb. The match length includes the initial prefix.
    recent = {}
    i = 0
    while i + 2 < len(data):
        word = int.from_bytes(data[i:i+3], "little")
        key = (word * 2654435761 & MASK) >> 17
        j = recent.get(key)
        recent[key] = i
        length = 0
        if j is not None and i-j <= 32768:
            n = min(len(data)-i, 258)
            while length < n and data[i+length] == data[j+length]:
                length += 1
            yield i, j, n, length
        i += length if length >= 3 else 1


def replay(root, cache):
    files, docs, _ = corpus(cache)
    batch = ct.CDLL(str(root/"batch.so")).batch
    batch.argtypes = [P, ct.POINTER(Input), U, U]
    batch.restype = U
    rng = random.Random(723)
    with (root/"replay.csv").open("w") as out:
        log = csv.writer(out, lineterminator="\n")
        log.writerow(["kernel", "file", "round", "peer", "calls", "elapsed_ns",
                      "cases", "under8", "under64"])
        for name, sources in [("lz", files), ("json", docs), ("ascii", docs)]:
            fs = {k: load(root/k/f"{name}.Full.so") for k in ("old", "new")}
            fs.update({k: load(root/f"{k}.so", name) for k in ("asm", "c", "rust")})
            for label, data in sources.items():
                assert 0 < len(data) <= CAP
                # Two copies keep every call disjoint, with a complete
                # initialized fixed array even at the largest offset.
                x = ct.create_string_buffer(data, CAP + len(data))
                y = ct.create_string_buffer(data, CAP + len(data))
                if name == "lz":
                    cases = list(candidates(data))
                else:
                    want = (sum(data.count(c) for c in b"{}[],:") if name == "json"
                            else sum(c >= 128 for c in data))
                    cases = [(0, 0, len(data), want)]
                if not cases:
                    continue
                buf = (Input * len(cases))()
                for idx, (i, j, n, want) in enumerate(cases):
                    a, b = ct.addressof(x)+i, ct.addressof(y)+j
                    for key, f in fs.items():
                        assert f(a, b, n, 0, 0) == want, (name, label, idx, key)
                    buf[idx] = Input(a, b, n, 0)
                reps = max(1, 100000//len(cases)) if name == "lz" else 8
                lengths = [c[-1] for c in cases]
                expected = sum(lengths)*reps & MASK
                stats = [sum(v < k for v in lengths) for k in (8, 64)] if name == "lz" else ["",""]
                for r in range(-1, 21):
                    for key in rng.sample(list(fs), len(fs)):
                        start = time.thread_time_ns()
                        got = batch(fs[key], buf, len(buf), reps)
                        elapsed = time.thread_time_ns()-start
                        assert got == expected
                        if r >= 0:
                            log.writerow([name, label, r, key, len(buf)*reps, elapsed, len(buf), *stats])
                out.flush()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cache", type=Path, required=True)
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions required")
    replay(args.out, args.cache)

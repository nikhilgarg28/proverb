"""Additional boundary checks, failed-proof controls and object comparisons."""
import argparse
import ctypes as ct
from pathlib import Path
import random
import subprocess

from search import programs
from study import APPS, CAP, COPY, FAIL, load, lz4, source, variants


def check(root, driver):
    x, y = ct.create_string_buffer(CAP), ct.create_string_buffer(CAP)
    calls = 0

    def verify(fn, data, expected):
        nonlocal calls
        x[:len(data)] = data
        ct.memset(y, 0xa5, min(len(data)*2+16, CAP))
        size = fn(x, y, len(data), CAP, 0)
        if expected is None:
            assert size == FAIL, (data[:32], size)
        else:
            assert size == len(expected) and y[:size] == expected, (data[:32], size)
        calls += 1

    for name in APPS:
        for key in variants(name):
            fn = load(root / f"{name}-{key}.so")
            assert fn(x, y, CAP+1, CAP, 0) == FAIL
            if name == "lz4_encode":
                continue
            bad = {"buffer": b"\x02a", "binary": b"\x01", "merge": b"\x02\x04a",
                   "lz4": b"\x00\0\0", "aggregate": b"a", "graph": b"\xff"*8,
                   "utf8": b"\xed\xa0\x80", "transcode": b"\xc0\x80",
                   "base64": b"aa?a", "expr": b"1+\n", "csv": b'"a'}
            if name in bad:
                verify(fn, bad[name], None)
    for key in ("old", "new"):
        fn = load(root / f"rows{key}.so")
        for i in range(65):
            prefix = b"a"*i
            verify(fn, prefix+b',"a""b"\n', prefix+b',a"b\n')
            verify(fn, prefix+b'"\n', None)
            verify(fn, prefix+b'\n', prefix+b'\n')
        verify(fn, b"a"*(CAP-1)+b"\n", b"a"*(CAP-1)+b"\n")
    rng = random.Random(328)
    enc = load(root / "lz4_encode-span.so")
    dec = load(root / "lz4-span.so")
    for i in [*range(1, 66), 255, 270, 4096, 65536]:
        for data in (rng.randbytes(i), bytes(i), (b"abc"*i)[:i]):
            x[:i] = data
            n = enc(x, y, i, CAP, 0)
            assert 0 < n <= CAP and lz4(y[:n], True) == data
            verify(dec, lz4(data), data)
    print(calls, "boundary and reference checks")
    rows, tape = [text for _, _, text in programs()]
    mutations = [(rows, "@(start <= r), "), (tape, ", @(r <= end)"),
                 (source("buffer", "span"), "        @(src + len <= 2097152),\n"),
                 (source("buffer", "span"), "        @(dst + len <= 2097152),\n")]
    path = root / "negative.prvb"
    for text, fact in mutations:
        assert text.count(fact) == 1
        path.write_text(text.replace(fact, ""))
        run = subprocess.run([driver, "elab", path, "--core"], capture_output=True)
        assert run.returncode > 0 and b"P0312" in run.stderr, (fact, run.stderr[:500])
    print(len(mutations), "weakened contracts rejected")
    for keys, names in [(("span", "extent"), APPS), (("span", "inline"), COPY),
                        (("invariant", "local"), COPY), (("span", "guarded"), COPY)]:
        different = [n for n in names if len({(root / f"{n}-{k}.o").read_bytes() for k in keys}) > 1]
        print(keys, len(names), "objects compared, changed", different)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--driver", required=True, type=Path)
    args = parser.parse_args()
    check(args.out.resolve(), args.driver)

"""Early-exit scans and vectorization controls, Linux x86-64."""
import argparse
import base64
import csv
import ctypes as ct
from pathlib import Path
import random
import re
import statistics
import time
import urllib.parse

from bench import CAP, FAIL, HERE, adapter, command, compile_one, corpus, load

NAMES = ("base64", "form", "packet", "utf8", "dense", "hexmap", "tagmap")
MAPS = dict(zip(NAMES[4:], NAMES[:3]))
ALPHABET = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
DIGITS = bytes(ALPHABET.find(i) & 255 for i in range(256))
WIDTH = bytearray(256)
WIDTH[:128] = bytes([1])*128
WIDTH[160:192] = bytes(range(1, 33))
WIDTH[192:212] = bytes([1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 5, 9, 2, 3, 5, 9, 2, 3, 5, 9])
WIDTH[224:] = bytes([1])*32
HEX = bytes(int(chr(b), 16) if b in b"0123456789ABCDEFabcdef" else 255 for b in range(256))
TABLES = dict(zip(MAPS, (DIGITS, HEX, WIDTH)))


def near_misses(root, driver, probe):
    # Re-elaborate valid source and verify that an unsafe fit never fires.
    base = (root / "dense.prvb").read_text()
    for key, old, new in [
        ("short", "i >= 2097152", "i >= 2097151"),
        ("wrong-index", "classify(x[i])", "classify(x[0])"),
        ("wrapping", "i = i + 1;", "i = i.wrapping_add(1);"),
        ("extra-effect", "i = i + 1;", "y[0] = 99; i = i + 1;"),
        ("wide", "    255\n", "    256\n"),
    ]:
        assert base.count(old) == 1
        compile_one(root, driver, probe, key, base.replace(old, new))
        assert "vpermi2var.qi" not in (root / f"{key}.o.ll").read_text(), key
    # Neither half is constant. Exercise both register lookups at once.
    varied = base.replace("    255\n", "    if c >= 128 { return c - 128; }\n    255\n")
    compile_one(root, driver, probe, "varied", varied)
    fn = load(root / "varied.so")
    x = ct.create_string_buffer(bytes(range(256)), CAP)
    y = ct.create_string_buffer(CAP)
    for n in range(257):
        ct.memset(y, 0xa5, 320)
        assert fn(x, y, n, 0, 0) == n
        assert y[:n] == (DIGITS[:128] + bytes(range(128)))[:n]
        assert y[n:320] == b"\xa5"*(320-n)
    # A wide sentinel would be indistinguishable from zero after truncation.
    source = (root / "base64.prvb").read_text().replace("    255\n", "    256\n")
    compile_one(root, driver, probe, "sentinel", source)
    assert "@pv_map" not in (root / "sentinel.o.ll").read_text()


def costs(root, path, rounds):
    with path.open("w") as file:
        rows = csv.writer(file, lineterminator="\n")
        rows.writerow(["program", "round", "build", "analysis_ms"])
        for name in NAMES:
            for i in range(rounds):
                for arm in ("control", "proverb")[::1 if i%2 else -1]:
                    ms = command(root / "probe/adapter", root / f"{name}.json", root / "cost.o",
                                 "native", arm)
                    rows.writerow([name, i, arm, float(ms)])


def build(root, driver):
    probe = adapter(root / "probe", harness=HERE / "adapter.rs")
    for name in NAMES:
        if name in MAPS:
            helper = (HERE / f"{MAPS[name]}.prvb").read_text().split("fn process(")[0]
            source = helper + (HERE / "dense.prvb").read_text()
        else:
            source = (HERE / f"{name}.prvb").read_text()
        compile_one(root, driver, probe, name, source)
        ir = root / f"{name}.json"
        (root / "ir.json").rename(ir)
        obj = root / f"{name}-control.o"
        command(probe, ir, obj, "native", "control")
        command("cc", "-shared", obj, "-o", root / f"{name}-control.so")
        active = "@pv_map" in (root / f"{name}.o.ll").read_text()
        assert active == (name in NAMES[:3]), name
        assert "@pv_map" not in Path(f"{obj}.ll").read_text()
        vbmi = "avx512vbmi" in Path("/proc/cpuinfo").read_text().split()
        vector = "call <64 x i8> @llvm.x86.avx512.vpermi2var.qi.512" in (root / f"{name}.o.ll").read_text()
        assert vector == (vbmi and name in MAPS), name
        if name in MAPS:
            # x86-64-v4 does not include VBMI.
            v4 = root / f"{name}-v4.o"
            command(probe, ir, v4, "x86-64-v4")
            assert "vpermi2var.qi" not in Path(f"{v4}.ll").read_text()
        if not active and not vector:
            assert obj.read_bytes() == (root / f"{name}.o").read_bytes()
    near_misses(root, driver, probe)
    (root / "hex.bin").write_bytes(HEX)
    (root / "digits.bin").write_bytes(DIGITS)
    (root / "width.bin").write_bytes(WIDTH)
    command("cc", "-shared", "-fPIC", HERE / "classify.S", "-o", "asm.so", cwd=root)
    command("cc", "-O3", "-march=native", "-shared", "-fPIC", HERE / "classify.c",
            "-o", root / "gcc.so")
    command("rustc", "--edition=2024", "--crate-type=cdylib", "-O", "-Ctarget-cpu=native",
            HERE / "classify.rs", "-o", root / "rust.so")


def peers(root, name):
    op = NAMES.index(name)
    result = {"proverb": (load(root / f"{name}.so"), op),
              "control": (load(root / f"{name}-control.so"), op),
              "gcc": (load(root / "gcc.so"), op),
              "rust": (load(root / "rust.so"), op)}
    if name != "utf8":
        result["rust-table"] = result["rust"][0], op+10
    flags = set(Path("/proc/cpuinfo").read_text().split())
    if name == "packet" or ((name in MAPS or op == 0) and
                            {"avx512vbmi", "avx512bw", "avx512f"} <= flags):
        result["asm"] = load(root / "asm.so", "decode" if op == 0 else "dense" if name in MAPS else name), op
    return result


def oracle(name, data):
    try:
        if name == "utf8":
            return len(data.decode()), b""
        if name == "base64":
            if b"=" in data:
                return FAIL, b""
            out = base64.b64decode(data, validate=True)
        elif name == "form":
            if re.search(b"%(?![0-9a-fA-F]{2})", data):
                return FAIL, b""
            out = urllib.parse.unquote_to_bytes(data.replace(b"+", b" "))
        elif name == "packet":
            out = bytearray()
            pos = 0
            while pos < len(data):
                b = data[pos]
                if not WIDTH[b]:
                    return FAIL, b""
                pos += WIDTH[b]
                out.append(b)
            if pos != len(data):
                return FAIL, b""
        else:
            out = data.translate(TABLES[name])
        return len(out), bytes(out)
    except ValueError:
        return FAIL, b""


def cases(docs):
    rng = random.Random(4705)
    doc = docs["twitter.json"]
    records = [b"\x01", b"\xa3abc", b"\xcc1", b"\xcb12345678", b"\xc0", b"\xcd12", b"\xf1", b"\xd2abcd"]
    return {
        "base64": {"twitter": base64.b64encode(doc[:600000]),
                   "binary": base64.b64encode(rng.randbytes(393237)),
                   "zeros": b"A"*524288},
        "form": {"twitter": urllib.parse.quote_plus(doc).encode(),
                 "binary": urllib.parse.quote_from_bytes(rng.randbytes(262144), safe="").encode(),
                 "plain": b"order+of+operations"*32768},
        "packet": {"mixed": b"".join(rng.choices(records, k=200000)),
                   "small": bytes(rng.randrange(128) for _ in range(524288)),
                   "wide": b"".join(rng.choices(records[2:4], k=120000))},
        "utf8": {"twitter": doc, "ascii": docs["numbers"],
                 "unicode": ("δが🌍अ"*49152).encode()},
        **{name: {"binary": rng.randbytes(524311), "twitter": doc,
                  "short": rng.randbytes(63), "tail": rng.randbytes(89)} for name in MAPS},
    }


def probes(name):
    yield b""
    yield b"A"*CAP
    yield bytes(range(256))
    for b in range(256):
        one = bytes([b])
        if name == "base64":
            for i in range(4):
                yield b"A"*(64+i) + one + b"A"*(63-i)
        elif name == "form":
            yield b"%0"+one
            yield b"%"+one+b"F"
        elif name == "packet":
            yield one + bytes(max(0, WIDTH[b]-1))
            yield one
        elif name == "utf8":
            for lead in (0xc2, 0xe0, 0xed, 0xf0, 0xf4):
                yield bytes([lead,b]) + b"\x80"*(int(lead>=224)+int(lead>=240))
    rng = random.Random(317)
    for i in range(260):
        yield rng.randbytes(i)
        if name == "base64":
            yield base64.b64encode(rng.randbytes(3*i))
        yield b"A"*i
    yield b"%"
    yield b"%f"
    yield b"XX=="
    yield b"\xc0\x80"
    yield b"\xf4\x90\x80\x80"


def check(name, bins, inputs, x, y):
    count = 0
    for data in inputs:
        n = len(data)
        expect, out = oracle(name, data)
        assert n <= CAP
        ct.memmove(x, data, n)
        for label, (fn, op) in bins.items():
            ct.memset(y, 0xa5, n+32)
            got = fn(x, y, n, 0, op)
            assert got == expect, (name, label, data[:32], n, expect, got)
            assert y[:len(out)] == out, (name, label, n)
            # An error may leave a partial output. No kernel writes beyond n.
            end = n if got == FAIL else len(out)
            assert y[end:n+32] == b"\xa5"*(n+32-end), (label, n)
            count += 1
    for fn, op in bins.values():
        assert fn(x, y, CAP+1, 0, op) == FAIL
    return count + len(bins)


def overlap(name, fn, op):
    # Exercise the private test ABI directly. A store can change a later
    # input. Compare against a sequential oracle including the guard bytes.
    rng = random.Random(173)
    count = 0
    for n in (0, 1, 2, 63, 64, 65, 127, 128, 129, 4097):
        for delta in sorted({-65, -1, 0, 1, 2, 7, 31, 63, 64, 65, n-1, n}):
            start = 80
            end = start + delta
            expected = bytearray(rng.randbytes(max(start, end) + n + 32))
            buf = ct.create_string_buffer(CAP + n + 128)
            ct.memmove(buf, bytes(expected), len(expected))
            for i in range(n):
                expected[end+i] = TABLES[name][expected[start+i]]
            assert fn(ct.byref(buf, start), ct.byref(buf, end), n, 0, op) == n
            assert buf[:len(expected)] == expected, (name, n, delta)
            count += 1
    return count


def timing(repeat, fn, op, x, y, n, calls):
    begin = time.thread_time_ns()
    repeat(fn, x, y, n, op, calls)
    return time.thread_time_ns() - begin


def run(root, datasets, rounds, seed, out):
    x, y = ct.create_string_buffer(CAP), ct.create_string_buffer(CAP+32)
    repeat = ct.CDLL(str(root / "gcc.so")).repeat
    repeat.argtypes = [ct.c_void_p]*3 + [ct.c_uint32]*3
    repeat.restype = ct.c_uint32
    rng = random.Random(seed)
    with out.open("w") as file:
        rows = csv.writer(file, lineterminator="\n")
        rows.writerow(["program", "data", "round", "build", "bytes", "calls", "thread_ns"])
        for name, group in datasets.items():
            bins = peers(root, name)
            extra = overlap(name, *bins["proverb"]) if name in MAPS else 0
            print(name, extra + check(name, bins, probes(name), x, y) +
                  check(name, bins, group.values(), x, y), "checks", flush=True)
            for label, data in group.items():
                n = len(data)
                assert n <= CAP and oracle(name, data)[0] != FAIL
                ct.memmove(x, data, n)
                samples = {k: [] for k in bins}
                warm = max(1, 262144//n)
                calls = {k: max(1, min(400000, 3000000*warm//max(1, timing(repeat, *v, x, y, n, warm))))
                         for k, v in bins.items()}
                order = list(bins)
                for i in range(rounds):
                    rng.shuffle(order)
                    for key in order:
                        ns = timing(repeat, *bins[key], x, y, n, calls[key])
                        samples[key].append(ns/(calls[key]*n))
                        rows.writerow([name, label, i, key, n, calls[key], ns])
                print(label, ' '.join(f"{k} {statistics.median(v):.4f}" for k,v in samples.items()),
                      flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("root", type=Path)
    p.add_argument("--driver", default="proverb")
    p.add_argument("--cache", type=Path, required=True)
    p.add_argument("--costs", type=Path)
    p.add_argument("--reuse", action="store_true")
    p.add_argument("--rounds", type=int, default=17)
    p.add_argument("--seed", type=int, default=12)
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    if args.rounds < 1:
        p.error("rounds must be positive")
    root = args.root.resolve()
    if not args.reuse:
        root.mkdir(parents=True)
        build(root, args.driver)
    if args.costs:
        costs(root, args.costs, args.rounds)
    run(root, cases(corpus(args.cache)[1]), args.rounds, args.seed, args.out)

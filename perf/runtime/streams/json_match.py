"""Differential and performance tests for matched structural and decoded JSON tapes."""
import argparse
import csv
import ctypes as ct
from decimal import Decimal
import json
import os
from pathlib import Path
import random
import re
import struct
import subprocess
import sys
import tempfile
import time

from bench import CAP, FAIL, HERE, adapter, command, corpus, integers, load

BAD = 1 << 31
CONTRACT = " needs(@(start < end), @(end <= 2097152), @(limit <= 2097152))"
GUARD = ("        if start >= end || end > 2097152 || limit > 2097152 {\n"
         "            return 4294967295;\n        }\n")
MODES = ("structural", "decoded")


def sources():
    grammar = "\n".join((HERE / f"{n}.prvb").read_text() for n in ("word", "plain", "grammar"))
    block = (HERE / "json_copy.prvb").read_text()
    values = (HERE / "json_values.prvb").read_text()
    # Disabled, interleaved and snapshot copies have the same signature.
    prefix = block.split("    if p >")[0]
    disabled = re.sub(r"([a-z]+): ", r"_\1: ", prefix) + "    false\n}\n"
    direct = block.split("    let mut buf")[0] + """    let mut j = 0usize;
    while j < 8 {
        y[to + j] = x[from + j];
        j = j + 1;
    }
    true
}
"""
    # Remove the proof inputs and supply safe fallback behavior for every
    # now-unproved operation. Keep the outer check in the guarded control.
    fallback = values
    for old, new, count in [
        (CONTRACT, "", 2), (" needs(@(limit <= 2097152))", "", 1),
        ("if out >= limit", "if i >= 2097152 || out >= limit", 1),
        ("x[start as usize] as u32", "byte(&x, start, end)", 1),
        ("x[p as usize] as u32", "byte(&x, p, end)", 5),
        ("p = p + 1;", "p = p.wrapping_add(1);", 2),
        ("let stop = end - 1;", "let stop = end.wrapping_sub(1);", 1),
    ]:
        assert fallback.count(old) == count, old
        fallback = fallback.replace(old, new)
    assert fallback.count(GUARD) == 1 and "let mut buf" in block
    return {name: "\n".join([grammar, helper, src]) for name, helper, src in [
        ("per_byte", disabled, fallback.replace(GUARD, "")),
        ("guarded", disabled, fallback),
        ("proverb", disabled, values),
        ("interleaved", direct, values),
        ("proverb8", block, values),
    ]}


def compile_pv(root, driver, probe, key, path):
    core, ir, obj = (root / f"{key}.{ext}" for ext in ("core", "json", "o"))
    start = time.perf_counter_ns()
    core.write_text(command(driver, "elab", path, "--core",
                            env=dict(os.environ, RUST_MIN_STACK="16777216")))
    elapsed = time.perf_counter_ns()
    program = json.loads(command(driver, "erase", "--plan", "facts", core), object_hook=integers)
    ir.write_text(json.dumps(program))
    erased = time.perf_counter_ns()
    work = command(probe, ir, obj, "native", "timings").split()
    assert len(work) == 5
    return [(elapsed-start)/1e6, (erased-elapsed)/1e6, *work, obj.stat().st_size]


def compile_trials(root, driver, probe, programs, repeats, seed):
    rng = random.Random(seed)
    with (root / "compile.csv").open("w") as stream:
        log = csv.writer(stream, lineterminator="\n")
        log.writerow(["round", "variant", "elab_ms", "erase_and_json_ms", "lower_ms",
                      "pack_in_lower_ms", "verify_ms", "opt_ms", "object_ms", "bytes"])
        for r in range(repeats):
            for name in rng.sample(list(programs), len(programs)):
                row = compile_pv(root, driver, probe, name, root / f"{name}.prvb")
                log.writerow([r, name, *row])
    for name in programs:
        command("gcc", "-shared", root / f"{name}.o", "-o", root / f"{name}.so")


def build(root, driver, repeats):
    probe = adapter(root / "probe", harness=HERE / "adapter.rs")
    programs = sources()
    for name, src in programs.items():
        (root / f"{name}.prvb").write_text(src)
    compile_trials(root, driver, probe, programs, repeats, 508)
    # Omitting the checked relation alone must invalidate direct indexing.
    for fact in ["@(start < end), ", "@(end <= 2097152), ", " needs(@(limit <= 2097152))"]:
        bad = root / "without_fact.prvb"
        bad.write_text(programs["proverb"].replace(fact, "", 1))
        trial = subprocess.run([driver, "elab", bad, "--core"], capture_output=True,
                               env=dict(os.environ, RUST_MIN_STACK="16777216"))
        assert trial.returncode > 0 and b"cannot prove" in trial.stderr, (fact, trial.stderr[:400])
    for wide in [False, True]:
        suffix = "8" if wide else ""
        command("rustc", "--edition=2024", "-O", "-Ctarget-cpu=native", "--crate-type=cdylib",
                *(["--cfg", "copy8"] if wide else []), HERE / "json_peer.rs",
                "-o", root / f"rust{suffix}.so")
        flags = ["-DCOPY8"] if wide else []
        for asm in [False, True]:
            key = ("asm" if asm else "gcc") + suffix
            command("gcc", "-O3", "-march=native", "-fPIC", "-shared", "-Wall", "-Werror",
                    *flags, HERE / "json_peer.c",
                    *(["-DASM_SCAN", HERE / "json_scan.S"] if asm else []), "-o", root / f"{key}.so")
    keys = [*programs, "rust", "gcc", "asm", "rust8", "gcc8", "asm8"]
    return {key: load(root / f"{key}.so") for key in keys}


# Python's parser validates the complete grammar. A separate byte lexer records
# offsets without relying on dict order, Unicode character counts or binary64.
TOKEN = re.compile(rb'"(?:[^"\\]|\\.)*"|[\[{\]}]|true|false|null|-?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?')
KEY = re.compile(rb'[ \r\n\t]*:')


def u24(i):
    return i.to_bytes(3, "little")


def reference(data, mode):
    def reject(value):
        raise ValueError(value)

    json.loads(data.decode("utf-8"), parse_int=str, parse_float=str,
               parse_constant=reject, object_pairs_hook=list)
    out = bytearray()
    for token in TOKEN.finditer(data):
        a, b = token.span()
        raw = token[0]
        tag = raw[:1]
        payload = b""
        if tag == b'"':
            decoded = json.loads(raw.decode()).encode()
            if KEY.match(data, b):
                tag = b'k'
            if mode:
                payload = u24(len(decoded)) + decoded
        elif tag in b"-0123456789":
            tag = b'0'
            if mode:
                digits, _, exp = raw.lower().partition(b'e')
                if len(digits.lstrip(b'-').replace(b'.', b'')) > 19 or len(exp.lstrip(b'+-')) > 6:
                    return BAD | a
                value = Decimal(raw.decode()).as_tuple()
                coefficient = int(''.join(map(str, value.digits)))
                payload = struct.pack("<BQi", value.sign, coefficient, value.exponent)
        out += tag + u24(a) + u24(b) + payload
    return bytes(out)


class Buffers:
    def __init__(self):
        self.x = ct.create_string_buffer(CAP)
        self.y = ct.create_string_buffer(CAP + 32)
        self.count = 0

    def verify(self, peers, data, mode, expected, limit=CAP):
        assert len(data) <= CAP
        self.x[:len(data)] = data
        if len(data) < CAP:
            self.x[len(data)] = b'"'  # a tempting terminator outside the logical input
        correct = expected if isinstance(expected, int) else len(expected or b"")
        if correct <= CAP and correct > limit:
            correct = FAIL
        for k, (name, fn) in enumerate(peers.items()):
            size = len(expected) if isinstance(expected, bytes) else min(limit, 64)
            ct.memset(self.y, (0xa5 + k) & 255, min(size, limit))
            self.y[limit:limit+32] = b'\xdb' * 32
            n = fn(self.x, self.y, len(data), limit, mode)
            label = (name, data[:70], mode, limit, n, correct)
            if expected is None:
                assert BAD <= n <= BAD + len(data), label
                expected = correct = n
            assert n == correct, label
            if n <= CAP:
                assert self.y[:n] == expected, label
            assert self.y[limit:limit+32] == b'\xdb' * 32, label
            self.count += 1


def check(peers, buf, trials):
    valid = [b'0', b'true', b'false', b'null', b'{}', b'[]', b'["", [], {}]',
             b' [ -0.2E-9, {"x":null,"x":2} ] ', b'["a","a\\u0000b"]',
             b'["\\b\\f\\n\\r\\t\\/\\\\\\\"","\\ud800\\udc00","\\udbff\\udfff"]',
             b'["\\u007f","\\u0080","\\u07ff","\\u0800","\\ud7ff","\\ue000","\\uffff"]',
             '"𝄞ÿ€"'.encode(), b'['*128+b']'*128, b'[-0,-0.0,0e+000003,9E-999999]',
             b'9999999999999999999', b'{"k":12345678901234567890}', b'1e1000000']
    invalid = {b'':0, b' ':1, b'null true':5, b'[1,]':3, b'{"x":}':5, b'{"x":':5,
               b'{"x"':4, b'{x:3}':1, b'{"x":1,}':7, b'01':1, b'-':0, b'1.':0,
               b'1e+':0, b'NaN':0, b'\x0b0':0, b'"\x01"':0, b'"\\z"':0, b'"\\udc00"':0,
               b'"\\ud800"':0, b'"\\u000g"':0, b'"\xc0\x80"':0, b'"\xf4\x90\x80\x80"':0,
               b'"\xed\xa0\x80"':0, b'['*129+b']'*129:128, b'["unterminated':1,
               b' [1, 2}':6, b'[1e-]':1, b'[false':6, b'{"a":  0x}':8}
    for mode in (0, 1):
        for data in valid:
            want = reference(data, mode)
            buf.verify(peers, data, mode, want)
            if isinstance(want, bytes):
                for cap in [0, len(want)-1, len(want)]:
                    buf.verify(peers, data, mode, want, cap)
        for data, pos in invalid.items():
            buf.verify(peers, data, mode, BAD | pos)
        buf.verify(peers, b' '*(CAP-1)+b'0', mode, b'0'+u24(CAP-1)+u24(CAP)
                   + (bytes(13) if mode else b''))
        for f in peers.values():
            for n, lim, op in [(CAP+1, CAP, mode), (1, CAP+1, mode), (1, CAP, 2)]:
                assert f(buf.x, buf.y, n, lim, op) == FAIL
    # Put every possible byte at each lane of the widest hand scan.
    for i in range(32):
        for c in range(256):
            data = b'"'+b'a'*i+bytes([c])+b'z'*34+b'"'
            for mode in (0, 1):
                if 32 <= c < 128 and c not in (34, 92):
                    want = reference(data, mode)
                else:
                    want = BAD | (i+2 if c == 34 else 0)
                buf.verify(peers, data, mode, want)
    rng = random.Random(470)
    for _ in range(trials):
        data = json.dumps({"a":[rng.randrange(10**16), None, bool(rng.randrange(2))],
                           "b":''.join(rng.choices('a/\n\t"\\⛄𝄞', k=rng.randrange(80)))},
                          ensure_ascii=rng.choice([True, False])).encode()
        i = rng.randrange(len(data))
        for sample in (data, data[:i], data[:i]+rng.randbytes(1)+data[i+1:]):
            for mode in (0, 1):
                try:
                    want = reference(sample, mode)
                except (UnicodeError, ValueError):
                    # Python establishes rejection. Compare exact offsets among peers.
                    want = None
                buf.verify(peers, sample, mode, want)
    print(f"{buf.count} differential calls passed", file=sys.stderr)


def fixtures(cache):
    docs = corpus(cache)[1]
    # These mixes were added after choosing the two candidate changes.
    rows = [{"device": f"dev-{i%53}", "ts": 1712345000+i, "v": ((i*17)%9000-4500)/8,
             "ok": bool(i%11), "path": f"warehouse/{i%27}/floor/{i%5}"} for i in range(9000)]
    docs["telemetry"] = json.dumps(rows, separators=(",", ":")).encode()
    rows = [{"id": i, "message": ("é/⛄\\𝄞\n" + "field-"*(1+i%13))*2,
             "tags":["✓", None, ""]} for i in range(3000)]
    docs["unicode"] = json.dumps(rows, ensure_ascii=False, separators=(",", ":")).encode()
    return docs


def measure(peers, buf, docs, rounds, stream):
    rng = random.Random(1806)
    writer = csv.writer(stream, lineterminator="\n")
    writer.writerow(["task", "file", "peer", "round", "bytes", "result", "calls", "elapsed_ns"])
    for label, data in docs.items():
        for mode, task in enumerate(MODES):
            want = BAD | (len(data)-1) if label == "malformed" else reference(data, mode)
            assert isinstance(want, int) or len(want) <= CAP
            buf.verify(peers, data, mode, want)
            result = want if isinstance(want, int) else len(want)
            args = (buf.x, buf.y, len(data), CAP, mode)
            batches = {}
            for name, fn in peers.items():
                start = time.thread_time_ns()
                for _ in range(3):
                    fn(*args)
                batches[name] = max(1, round(12_000_000 / (time.thread_time_ns()-start)))
            for r in range(rounds):
                for name in rng.sample(list(peers), len(peers)):
                    fn = peers[name]
                    count = batches[name]
                    start = time.thread_time_ns()
                    for _ in range(count):
                        value = fn(*args)
                    elapsed = time.thread_time_ns()-start
                    assert value == result
                    writer.writerow([task, label, name, r, len(data), result, count, elapsed])
            stream.flush()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--driver", type=Path, required=True)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--rounds", type=int, default=21)
    parser.add_argument("--repeat-rounds", type=int, default=31)
    parser.add_argument("--compile-rounds", type=int, default=5)
    parser.add_argument("--trials", type=int, default=500)
    parser.add_argument("--out", type=Path, required=True, help="new output directory")
    args = parser.parse_args()
    if not __debug__ or min(args.rounds, args.repeat_rounds, args.compile_rounds, args.trials) < 1:
        parser.error("enable assertions and use positive counts")
    if os.uname().machine != "x86_64" or "avx2" not in Path("/proc/cpuinfo").read_text().split():
        parser.error("the hand scan requires x86-64 Linux and AVX2")
    root = args.out.resolve()
    root.mkdir(parents=True)
    docs = fixtures(args.cache)
    with tempfile.TemporaryDirectory(dir=root) as temp:
        build_dir = Path(temp)
        peers = build(build_dir, args.driver.resolve(), args.compile_rounds)
        (build_dir / "compile.csv").replace(root / "compile.csv")
        buf = Buffers()
        check(peers, buf, args.trials)
        os.sched_setaffinity(0, {args.cpu})
        with (root / "runtime.csv").open("w") as stream:
            measure(peers, buf, docs, args.rounds, stream)
        with (root / "repeat.csv").open("w") as stream:
            measure(peers, buf, dict(reversed(list(docs.items()))), args.repeat_rounds, stream)


if __name__ == "__main__":
    main()

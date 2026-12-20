"""Compare checked scan selection with ordinary LLVM on identical planned IR."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess

import lanes
from bench import HERE
from run import BACKEND, ROOT, compile_probe
from lanes_replay import replay


def prepare(root):
    # Test only. Grant the same typed, fixed, disjoint buffers as lanes.py
    # exclusively to the selected entry. Leave helpers and production alone.
    dest = root/"adapter"
    shutil.copytree(ROOT/BACKEND, dest, dirs_exist_ok=True)
    src = dest/"lib.rs"
    s = src.read_text()
    replacements = {
        ".chain(entry)": ".chain(entry).chain([kernel(p).0])",
        "native.optimize && entry.is_some(),": "native.optimize && ids[i] == kernel(p).0,",
        "let out = llvm::compile(&ir,": "expose(&mut ir,p);let out = llvm::compile(&ir,",
    }
    for old, new in replacements.items():
        assert s.count(old) == 1
        s = s.replace(old, new)
    lower = dest/"lower.rs"
    code = lower.read_text()
    anchor = "&& let Some(scan) = strategy.scan()"
    assert code.count(anchor) == 1
    lower.write_text(code.replace(anchor, '&& std::env::args().nth(5).as_deref() == Some("new") ' + anchor))
    harness = (HERE/"adapter.rs").read_text()
    begin, end = harness.index("fn expose("), harness.index("fn main()")
    src.write_text(s+"\n"+harness[:begin]+"""
fn expose(ir: &mut String, p: &Program) {
    let (id, _) = kernel(p);
    let header = format!("define internal i32 @pv_f{id}(");
    assert_eq!(ir.matches(&header).count(), 1);
    *ir = ir.replace(&header, "define i32 @bench(");
}
""" + harness[end:])
    return src


def digits(root, streams):
    """First non-digit, including padding zeros and the exact end."""
    import csv
    import ctypes as ct
    import random
    import time

    x = ct.create_string_buffer(b"4" * lanes.CAP)
    y = ct.create_string_buffer(lanes.CAP)
    fns = {}
    for key in ("old", "new"):
        obj = root/f"digits-{key}.o"
        lanes.command(streams, root/"digits.Full.json", obj, "native", "timings", key)
        lanes.command("cc", "-shared", obj, "-o", obj.with_suffix(".so"))
        fns[key] = lanes.load(obj.with_suffix(".so"))
    for length in [*range(130), 65535, 65536, lanes.CAP]:
        for f in fns.values():
            assert f(x, y, length, 0, 0) == length
    for i in [0, 1, 31, 63, 64, 127, 128]:
        for b in range(256):
            x[i] = b
            for f in fns.values():
                assert f(x, y, i+1, 0, 0) == (i+1 if 48 <= b <= 57 else i)
        x[i] = 52
    rng = random.Random(709)
    with (root/"digits.csv").open("w") as out:
        log = csv.writer(out, lineterminator="\n")
        log.writerow(["kernel", "round", "peer", "calls", "elapsed_ns"])
        for n in (16, 129, 65535, lanes.CAP):
            calls = max(1, 1048576 // max(n, 1024))
            for i in range(-1, 21):
                for key in rng.sample(list(fns), 2):
                    f = fns[key]
                    start = time.thread_time_ns()
                    for _ in range(calls):
                        answer = f(x, y, n, 0, 0)
                    elapsed = time.thread_time_ns() - start
                    assert answer == n
                    if i >= 0:
                        log.writerow([f"digits-{n}", i, key, calls, elapsed])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("out", "cache", "measure"):
        parser.add_argument("--"+key, type=Path, required=True)
    parser.add_argument("--cpu", type=int, required=True)
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions required")
    root = args.out.resolve()
    root.mkdir(parents=True)
    streams = compile_probe(prepare(root), root/"streams")
    lanes.peers(root)
    os.sched_setaffinity(0, {args.cpu})
    old = root/"old"
    old.mkdir()
    for path in lanes.SRC.glob("*.prvb"):
        shutil.copy(path, old)
    with (root/"erase.csv").open("w") as out:
        subprocess.run([args.measure.resolve(), *sorted(old.glob("*.prvb"))], stdout=out, check=True)
    shutil.copytree(old, root/"new")
    lanes.build(root, streams, 11)
    lanes.runtime(root, 21)
    replay(root, args.cache)
    import json
    source = root/"digits.prvb"
    shutil.copy(HERE/"lanes_digits.prvb", source)
    lanes.command(args.measure.resolve(), source)
    ir = source.with_suffix(".Full.json")
    ir.write_text(json.dumps(json.loads(ir.read_text(), object_hook=lanes.integers)))
    digits(root, streams)


if __name__ == "__main__":
    main()

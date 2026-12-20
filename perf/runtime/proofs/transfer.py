"""Check and time consequences of Core proofs. Run with two release drivers."""
import argparse
import csv
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from compare import HERE, build, measure


def step(n):
    return (1664525*n + 1013904223) % 2**32


def reference(name, seed):
    total = 0
    cursor = 0
    if name in ("burst", "fixed"):
        slots = 37 if name == "fixed" else (seed >> 8) & 255
        if slots < 32:
            return 0
        for _ in range(4096):
            seed = (22695477*seed + 1) % 2**32
            state = seed
            hits = 0
            for _ in range(31):
                if state < 2**30:
                    break
                state = step(state)
                hits += state < 2**31
            total += hits % slots
    elif name == "batch":
        for _ in range(128):
            seed = (22695477*seed + 1) % 2**32
            state = seed
            for _ in range(127):
                state = step(state)
                total += state < 2**31
    elif name == "option":
        for _ in range(256):
            total += cursor
            seed = step(seed)
            cursor += seed < 2**31
    else:
        for i in range(4096):
            total += (i-cursor) ^ cursor
            seed = step(seed)
            cursor += seed < 2**31
    return total % 2**32


def sources():
    burst = (HERE / "burst.prvb").read_text()
    yield "burst", burst, 1024
    start = burst.index("    let slots =")
    end = burst.index("    let mut seed", start)
    fixed = burst[:start] + burst[end:].replace("% slots", "% 37")
    yield "fixed", fixed, 1024
    yield "batch", (HERE / "batch.prvb").read_text(), 512
    yield "option", (HERE / "option.prvb").read_text(), 40000
    span = (HERE / "span.prvb").read_text()
    yield "span", span, 2000
    # Equivalent independent consumers of the same loop invariant.
    clamp = span.replace("lo % (i + 1)", "if lo > i { i } else { lo }")
    assert span != clamp
    yield "clamp", clamp, 2000
    distance = clamp.replace("size(&xs[lo..i])", "i - lo")
    assert clamp != distance
    yield "distance", distance, 2000


def raw(driver, source, out):
    subprocess.run([driver, "build", source, "--profile=dev", "--backend=llvm",
                    "--emit=llvm-ir", "-o", out], check=True, stdout=sys.stderr)
    return out.read_text()


def guards(driver, root):
    source = root / "guard.prvb"
    text = (HERE / "batch.prvb").read_text()
    for name, variant in [("strict", text), ("inclusive", text.replace("r < 128", "r <= 128")),
                          ("absent", text.replace(" -> (r: u32) gives(@(r < 128))", " -> u32"))]:
        source.write_text(variant)
        ir = raw(driver, source, root / "guard.ll")
        assert ("range(i32 0, 128)" in ir) == (name == "strict"), name
    for case, text, _ in sources():
        if case not in ("span", "distance"):
            continue
        source.write_text(text)
        ir = raw(driver, source, root / "relation.ll")
        lines = ir.splitlines()
        conditions = [a for a, b in zip(lines, lines[1:]) if "call void @llvm.assume" in b]
        if case == "span":
            assert any("icmp ule i64" in c for c in conditions)
            assert any("icmp ult i64" in c for c in conditions)
            assert "sub nuw nsw i64" in ir and "trunc nuw i64" in ir
        else:
            assert any("icmp uge i64" in c for c in conditions)
    # The same data flow with wrapping subtraction carries no order proof.
    source.write_text("pub extern fn bench(a: u32, b: u32) -> u32 { a.wrapping_sub(b) }\n")
    ir = raw(driver, source, root / "wrap.ll")
    assert "call void @llvm.assume" not in ir and "sub nuw" not in ir


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("before", type=Path)
    p.add_argument("after", type=Path)
    p.add_argument("--cpu", default="0")
    p.add_argument("--rounds", type=int, default=17)
    args = p.parse_args()
    if args.rounds < 1:
        p.error("need a positive round count")
    if not os.environ.get("PROVERB_LLVM_LIBRARY"):
        p.error("select the same LLVM library for both drivers")
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["case", "n", "build", "calls", "checksum", "median_ns", "ratio", "wins",
                     *(f"r{i}_seconds" for i in range(1, args.rounds + 1))])
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        guards(args.after, root)
        for name, text, calls in sources():
            source = root / f"{name}.prvb"
            source.write_text(text)
            bins = {}
            for label, driver in [("before", args.before), ("after", args.after)]:
                exe = root / f"{name}-{label}"
                build(driver, source, exe, False)
                bins[label] = exe
            for n in (0, 1, 255, 65535, 2**31, 2**32-1):
                expected = reference(name, n)
                for exe in bins.values():
                    assert int(subprocess.check_output([exe, "--one", str(n)])) == expected
            n = 123456789
            expected = [reference(name, n-j) for j in range(4)]
            measure(args.cpu, name, bins, n, expected, calls, args.rounds, writer)


if __name__ == "__main__":
    main()

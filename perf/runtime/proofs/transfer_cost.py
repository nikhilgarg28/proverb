"""Paired one-thread release builds with edits to the classifier or loop."""
import argparse
import csv
import json
import os
from pathlib import Path
import random
import resource
import subprocess
import sys
import tempfile

from transfer import HERE, sources


def cpu_ms():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return 1000*(usage.ru_utime + usage.ru_stime)


def programs():
    streams = HERE.parent / "streams"
    wrapper = """

pub extern fn bench(n: u32) -> u32 {
    let x = [u8::truncate(n); 2097152];
    let mut y = [0u8; 2097152];
    let count = process(&x, &mut y, n, 0, 0);
    if count > 2097152 {
        return 0;
    }
    let mut i = 0usize;
    let mut total = 0u32;
    while i < (count as usize) {
        if i >= 2097152 {
            break;
        }
        total = total.wrapping_add(y[i] as u32);
        i = i + 1;
    }
    total
}
"""
    for name, helper in [("dense", "base64"), ("hexmap", "form"), ("tagmap", "packet")]:
        text = (streams / f"{helper}.prvb").read_text().split("fn process(")[0]
        body = (streams / "dense.prvb").read_text() + wrapper
        literal = "return 9;" if name == "tagmap" else "    255\n"
        yield name, text + body, literal
    for name, text, _ in sources():
        yield name, text, "1013904223"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--rounds", type=int, default=9)
    args = parser.parse_args()
    if not 1 <= args.rounds <= 245:
        parser.error("choose 1..245 distinct byte edits")
    if not os.environ.get("PROVERB_LLVM_LIBRARY"):
        parser.error("select the same LLVM library for both drivers")
    rng = random.Random(328)
    rows = csv.writer(sys.stdout, lineterminator="\n")
    stages = ["chapter13-check", "erase", "backend-prepare", "codegen-llvm",
              "llvm-verify", "llvm-optimize", "llvm-object"]
    rows.writerow(["case", "round", "build", "total_ms", "cpu_ms", *stages, "bytes"])
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        report = root / "build.json"
        binary = root / "bench.o"
        versions = [("before", args.before), ("after", args.after)]
        for name, text, literal in programs():
            path = root / f"{name}.prvb"
            assert text.count(literal) == 1
            for i in range(-1, args.rounds):
                new = {"return 9;": f"return {9+i+1};", "    255\n": f"    {254-i}\n",
                       "1013904223": str(1013904224+i)}[literal]
                path.write_text(text.replace(literal, new))
                rng.shuffle(versions)
                for label, tool in versions:
                    env = dict(os.environ, PROVERB_CACHE_DIR=str(root / label))
                    start = cpu_ms()
                    subprocess.run([tool, "build", path, "--threads=1", "--backend=llvm",
                                    "--profile=release", "--target-cpu=native", "--emit=obj",
                                    "--timings-json", report, "-o", binary], env=env,
                                   check=True, stdout=sys.stderr)
                    info = json.loads(report.read_text())
                    ms = {stage["stage"]: stage["ms"] for stage in info["stages"]}
                    if i >= 0:
                        rows.writerow([name, i, label, info["total_ms"], cpu_ms()-start,
                                       *(ms[key] for key in stages), binary.stat().st_size])
                        sys.stdout.flush()


if __name__ == "__main__":
    main()

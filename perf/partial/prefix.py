#!/usr/bin/env python3
"""Compare quantified builder definitions and call sites with a warm compiler."""
import argparse
import hashlib
import itertools
import json
from pathlib import Path
import statistics
import tempfile

from compare import FLAGS, HERE, check


def builder(length):
    # Change just the literal capacity. Keep the implementation, quantifiers
    # and contracts identical to the example used by the driver tests.
    source = (HERE / "quantified.prvb").read_text()
    for text in ("4usize", "; 4]", "j < 4"):
        if text not in source:
            raise ValueError(f"Cannot find the capacity in {text!r}")
        source = source.replace(text, text.replace("4", str(length)))
    return source


def program(length, mode="calls"):
    source = builder(length)
    if mode == "methods":
        return source
    if mode in ("push", "fill"):
        start, marker, _ = source.partition("    pub fn complete(")
        if not marker:
            raise ValueError("Cannot find the completion method")
        source = start.replace("{Slot, finish}", "Slot") + "}\n"
        if mode == "push":
            return source
    if mode in ("loop", "fill"):
        end = "    0" if mode == "fill" else (
            "    let ys = b.complete();\n    ys[0]" if length else "    let _ys = b.complete();\n    0"
        )
        return source + f"""
fn main() -> u32 {{
    let mut b: Filling<u32> = Filling::new();
    let mut limit: @(b.len <= {length}usize) = _;
    let mut full: @(forall |j: Nat| j < b.len ==> matches!(b.data[j], Slot::Full(_))) = _;
    let mut empty: @(forall |j: Nat| b.len <= j && j < {length} ==> matches!(b.data[j], Slot::Empty)) = _;
    while b.len < {length}usize gives(@(b.len === {length}usize)) {{
        b.push(7);
        limit = _;
        full = _;
        empty = _;
    }}
{end}
}}
"""
    if length == 0:
        return source + """
fn main() -> u32 {
    let b: Filling<u32> = Filling::new();
    let _values = b.complete();
    0
}
"""
    pushes = "".join(f"    b.push({i + 1});\n" for i in range(length))
    return source + """
fn main() -> u32 {
    let mut b: Filling<u32> = Filling::new();
""" + pushes + """    let ys = b.complete();
    ys[0]
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--lengths", type=int, nargs="+", default=[0, 1, 2, 4])
    parser.add_argument("--modes", choices=("push", "methods", "calls", "loop", "fill"), nargs="+",
                        default=["calls"], help="Compare definitions, unrolled calls and loops with or without completion")
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.runs < 1 or min(args.lengths) < 0:
        parser.error("Use nonnegative lengths and a positive sample count")
    if args.output.exists():
        parser.error("Choose a new output file")
    driver = args.compiler.resolve()
    result = {"compiler": hashlib.sha256(driver.read_bytes()).hexdigest(),
              "flags": FLAGS, "cases": []}
    check(driver, "control.prvb")
    with tempfile.TemporaryDirectory() as folder:
        for mode, length in itertools.product(args.modes, args.lengths):
            source = Path(folder) / "pushes.prvb"
            source.write_text(program(length, mode))
            samples = [check(driver, source) for _ in range(args.runs)]
            result["cases"].append({"mode": mode, "length": length,
                                     "source": hashlib.sha256(source.read_bytes()).hexdigest(),
                                     "samples": samples})
            cpu = statistics.median(s["cpu_s"] for s in samples)
            stage = statistics.median(s["stages_ms"]["chapter13-check"] for s in samples)
            print(f"{mode}, capacity {length}, median {cpu:.3f} CPU s, {stage:.1f} ms in Chapter 13",
                  flush=True)
    with args.output.open("x") as out:
        json.dump(result, out, indent=2)
        out.write("\n")


if __name__ == "__main__":
    main()

"""Compare three specific optimized loops and time the same builds against Rust."""
import argparse
import csv
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from compare import HERE, SUITE, measure
from ranges import check, reference


def four_at_once(src):
    # Only the 4096-step histogram update. Proverb advances i in each copy.
    # Keep the ordered seed dependency and all four calls to bump per step.
    rust = src.suffix == ".rs"
    start = "    for _ in 0..4096 {\n" if rust else "    while i < 4096 {\n"
    prefix, rest = src.read_text().split(start)
    body, suffix = rest.split("    }\n", 1)
    if rust:
        start = "    for _ in 0..1024 {\n"
    if body.count("bump(") != 4 or (not rust and not body.endswith("        i = i + 1;\n")):
        raise ValueError("histogram update changed, review the four-step control")
    return prefix + start + body * 4 + "    }\n" + suffix


def compile_one(driver, src, exe, target):
    ir = exe.with_suffix(".ll")
    obj = exe.with_suffix(".o")
    if src.suffix == ".rs":
        obj = exe.with_suffix(".a")
        subprocess.run(["rustc", "--edition=2024", "--crate-type=staticlib",
                        "-Copt-level=3", f"-Ctarget-cpu={target}", "-Cpanic=abort",
                        "-Ccodegen-units=1", "-Crelocation-model=pic", "-Coverflow-checks=off",
                        f"--emit=llvm-ir={ir},link={obj}", src], cwd=exe.parent, check=True)
    else:
        for kind, out in [("llvm-ir", ir), ("obj", obj)]:
            subprocess.run([driver, "build", src, "--profile=release", "--backend=llvm",
                            "--target-cpu", target, f"--emit={kind}", "-o", out],
                           check=True, stdout=sys.stderr)
    subprocess.run(["cc", "-O3", SUITE / "harness.c", obj, "-ldl", "-lpthread", "-lm",
                    "-o", exe], check=True)
    symbols = subprocess.check_output(["nm", "-S", "--defined-only", exe], text=True)
    size = int(re.search(r"^\w+ (\w+) T bench$", symbols, re.M)[1], 16)
    # These probes have one scalar LCG update per input and fixed trip counts.
    # Count static sites, then check the loop and any tails in the saved IR.
    body = re.search(r"^define [^\n]*@bench\(.*?^}", ir.read_text(), re.M | re.S)[0]
    steps = len(re.findall(r"\bmul i32 %[^,\n]+, 1664525$", body, re.M))
    calls = re.findall(r"^ +[^;\n]*?\bcall [^@\n]*?@(?!llvm\.)([^ (]+)", body, re.M)
    return size, steps, "|".join(calls)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("driver", type=Path)
    p.add_argument("--cpu", default="0")
    p.add_argument("--rounds", type=int, default=15)
    p.add_argument("--save-ir", type=Path)
    args = p.parse_args()
    if args.rounds < 1 or not os.environ.get("PROVERB_LLVM_LIBRARY"):
        p.error("set PROVERB_LLVM_LIBRARY and use at least one round")
    if args.save_ir:
        args.save_ir.mkdir(parents=True, exist_ok=True)
    suite = {row["id"]: row for row in json.loads((SUITE / "suite.json").read_text())["programs"]}
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["target", "bench_bytes", "lcg_sites", "direct_calls", "case", "n",
                     "build", "calls", "checksum", "median_ns", "ratio_to_rust", "wins",
                     *(f"r{i}_seconds" for i in range(1, args.rounds + 1))])
    for target in ["native", "x86-64"]:
        for case, calls in [("option", 240000), ("histogram", 8000), ("quicksort", 8000)]:
            if case == "option":
                stem = HERE / "option"
                n = 123456789
                expected = [reference(case, n - i) for i in range(4)]
                checks = [(i, reference(case, i)) for i in (0, 1, 255, 256, 65535, 2**31, 2**32 - 1)]
            else:
                stem = SUITE / case / "optimized"
                row = suite[case]
                n, expected = row["input"], row["expected"]
                checks = row["checks"] + row["optimized_checks"]
            with tempfile.TemporaryDirectory() as temp:
                sources = {"rust": stem.with_suffix(".rs"), "proverb": stem.with_suffix(".prvb")}
                if case == "histogram":
                    for name in ("proverb", "rust"):
                        src = sources[name]
                        control = Path(temp) / ("four" + src.suffix)
                        control.write_text(four_at_once(src))
                        sources[name + "4"] = control
                binaries, stats = {}, {}
                for name, src in sources.items():
                    exe = Path(temp) / name
                    stats[name] = (target, *compile_one(args.driver.resolve(), src, exe, target))
                    check(exe, [*checks, *((n - i, value) for i, value in enumerate(expected))])
                    binaries[name] = exe
                    if args.save_ir:
                        path = args.save_ir / f"{target}-{case}-{name}.ll"
                        path.write_bytes(exe.with_suffix(".ll").read_bytes())

                measure(args.cpu, case, binaries, n, expected, calls, args.rounds, writer,
                        metadata=stats)


if __name__ == "__main__":
    main()

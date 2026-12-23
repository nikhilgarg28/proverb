"""Count static LLVM sites reachable by direct calls from each suite entry."""
import argparse
import csv
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

SUITE = Path(__file__).resolve().parent.parent

# These are candidate sites, not proof certificates or dynamic frequencies.
PATTERNS = {
    "index_bound": r"call void @llvm\.assume\(",
    "scaled_index": r"mul nuw nsw i64 %\w+, (?:[2-9]|[1-9]\d+)$",
    "bounded_shift": r"(?:ashr|lshr|shl) i\d+ %\w+, \d+$",
    "index_lift": r"zext i32 %\w+ to i64",
    "constant_limit": r"icmp u(?:lt|le|gt|ge) i\d+ %\w+, [1-9]\d*$(?!\n  call void @llvm\.assume)",
    "variable_limit": r"icmp u(?:lt|le|gt|ge) i\d+ %\w+, %",
    "unit_step": r"(?:add|sub) nuw i\d+ %\w+, 1$",
    "narrow": r"trunc (?:nuw |nsw )*i\d+",
    "overflow": r"call .*with\.overflow",
    "large_local": r"alloca \[\d{3,} x i8\]",
    "copy": r"call void @llvm\.memmove",
    "pointer_call": r"call [^@\n]*@pv_f\d+\(ptr",
}


def reachable(ir):
    functions = {m[1]: m[0] for m in re.finditer(
        r"^define [^@]*@(\w+)\([^\n]*\{\n.*?^}", ir, re.M | re.S)}
    seen = {}
    pending = ["bench"]
    while pending:
        name = pending.pop()
        if name not in seen:
            body = seen[name] = functions[name]
            pending.extend(re.findall(r"call [^@\n]*@(pv_f\d+)\(", body))
    return "\n".join(seen.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    args = parser.parse_args()
    suite = json.loads((SUITE / "suite.json").read_text())
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["kernel", *PATTERNS])
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "out.ll"
        for program in suite["programs"]:
            name = program["id"]
            for variant in ["idiomatic", "optimized", *suite["extra_variants"].get(name, [])]:
                src = SUITE / name / (variant + ".prvb")
                subprocess.run([args.driver.resolve(), "build", src, "--backend=llvm",
                                "--profile=dev", "--emit=llvm-ir", "-o", path],
                               check=True, stdout=sys.stderr)
                ir = reachable(path.read_text())
                out.writerow([f"{name}-{variant}",
                              *(len(re.findall(p, ir, re.M)) for p in PATTERNS.values())])


if __name__ == "__main__":
    main()

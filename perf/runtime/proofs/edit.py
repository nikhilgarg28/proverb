"""Compare a new package and one edit to its cross-module callee, with a warm sysroot."""
import argparse
import csv
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--rounds", type=int, default=7)
    args = parser.parse_args()
    if args.rounds < 1 or not os.environ.get("PROVERB_LLVM_LIBRARY"):
        parser.error("select PROVERB_LLVM_LIBRARY and a positive round count")
    rows = csv.writer(sys.stdout, lineterminator="\n")
    rows.writerow(["round", "compiler", "profile", "build", "exit", "total_ms",
                   "llvm_opt_ms", "lower_ms", "verify_ms", "object_ms", "functions_reused", "functions_rebuilt", "objects_reused", "objects_rebuilt", "text_bytes"])
    drivers = [("before", args.before.resolve()), ("after", args.after.resolve())]
    for i in range(args.rounds + 1):
        for name, driver in drivers[::(-1 if i % 2 else 1)]:
            for profile in ["dev", "release"]:
                with tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp)
                    (root / "Proverb.toml").write_text('[package]\nname = "client"\n')
                    src = root / "src"
                    src.mkdir()
                    (src / "main.prvb").write_text(
                        "mod helper; pub extern fn bench(n: u32) -> u32 { helper::read(n, 17) } "
                        "fn main() -> u32 { bench(25) }")
                    for state, op, result in [("clean", "add", 42), ("edit", "sub", 8)]:
                        (src / "helper.prvb").write_text(
                            "pub fn identity<T>(x: T) -> T { x } "
                            f"pub fn read(x: u32, y: u32) -> u32 {{ identity(x.wrapping_{op}(y)) }}")
                        exe = root / "client"
                        subprocess.run([driver, "build", "--profile", profile, "--timings-json",
                                        "times.json", "-o", exe], cwd=root, stdout=sys.stderr, check=True)
                        rc = subprocess.run([exe]).returncode
                        if rc != result:
                            raise ValueError((name, profile, state, result, rc))
                        report = json.loads((root / "times.json").read_text())
                        stages = {r["stage"]: r for r in report["stages"]}
                        native = stages.get("native-functions", {})
                        objects = stages.get("native-object", {})
                        size = subprocess.check_output(["size", "-A", exe], text=True)
                        text = next(s.split()[1] for s in size.splitlines() if s.startswith(".text "))
                        if i:
                            rows.writerow([i, name, profile, state, rc, report["total_ms"],
                                           stages.get("llvm-optimize", {}).get("ms"),
                                           *(stages.get(k, {}).get("ms") for k in
                                             ["codegen-llvm", "llvm-verify", "llvm-object"]),
                                           native.get("reused"), native.get("recomputed"),
                                           objects.get("reused"), objects.get("recomputed"), text])


if __name__ == "__main__":
    main()

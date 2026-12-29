"""Compare proof aliases and repeated holes on two release drivers on Linux."""

import argparse
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import tempfile

from compare_repeats import child_cpu


def source(count, case):
    code = [
        "use std::logical::trans;",
        "logic fn client(x: Nat, y: Nat, z: Nat, first: @(x === y), second: @(y === z)) -> @(x === z) {",
    ]
    previous = "first"
    for i in range(count):
        value = "_" if case == "holes" else previous
        code.append(f"    let h{i}: @(x === y) = {value};")
        previous = f"h{i}"
    second = previous if case == "invalid" else "second"
    code += [
        f"    let both: @(x === z) = trans<Nat, x, y, z>({previous}, {second});",
        "    let _inside: @(0 < 1) = _;",
        "    both",
        "}",
    ]
    return "\n".join(code) + "\n"


def check(driver, sysroot, count, case, require_site):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "client.prvb"
        path.write_text(source(count, case))
        times = path.with_suffix(".json")
        start = child_cpu()
        result = subprocess.run(
            [driver, "check", path, "--threads", "1", "--timings-json", times],
            env=dict(os.environ, PROVERB_SYSROOT=str(sysroot)),
            capture_output=True, text=True, timeout=90,
        )
        ms = (child_cpu() - start) * 1000
        expected = result.returncode == 0
        if case == "invalid":
            expected = result.returncode == 1 and "error[P0312]" in result.stderr
            if require_site:
                expected &= f"client.prvb:{count + 3}:28" in result.stderr
        if not expected:
            raise RuntimeError(f"{driver} {case} {count}\n{result.stdout}{result.stderr}")
        stages = json.loads(times.read_text())["stages"]
        return ms, next(s["ms"] for s in stages if s["stage"] == "chapter13-frontend")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("base", type=Path)
    cli.add_argument("head", type=Path)
    cli.add_argument("--samples", type=int, default=4, help="pairs after a warmup")
    cli.add_argument("--holes", action="store_true", help="a new hole at every binding")
    cli.add_argument("--sizes", type=int, nargs="+")
    args = cli.parse_args()
    sizes = args.sizes or ((256, 512, 1024) if args.holes else (16, 32, 64, 128, 256, 512))
    if min(args.samples, *sizes) < 1:
        cli.error("sample and binding counts must be positive")
    drivers = [path.resolve(strict=True) for path in (args.base, args.head)]
    print("bindings case base_cpu_ms head_cpu_ms base_frontend_ms head_frontend_ms")
    with tempfile.TemporaryDirectory() as tmp:
        for count in sizes:
            for case in (["holes"] if args.holes else ["valid", "invalid"]):
                rows = [[], []]
                for i in range(args.samples + 1):
                    for side in ((0, 1) if i % 2 else (1, 0)):
                        sysroot = Path(tmp) / str(side)
                        result = check(drivers[side], sysroot, count, case, side == 1)
                        if i:
                            rows[side].append(result)
                values = [median(row[j] for row in side) for j in (0, 1) for side in rows]
                print(count, case, *(round(t, 2) for t in values), flush=True)


if __name__ == "__main__":
    main()

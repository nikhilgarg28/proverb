"""Measure cold dev object builds and independently exercise every exported function."""

import argparse
import contextlib
import json
import os
import resource
import subprocess
import tempfile
import time
from pathlib import Path

from session import adopt_daemons

FIXED = """use std::macros::Expr;
macro fn larger(a: Expr<u32>, b: Expr<u32>) -> Expr<u32> {
    `{ let x = $a; let y = $b; if x > y { x } else { y } }`
}
"""
COMPUTED = """use std::macros::Expr;
macro fn choose(a: Expr<u32>, b: Expr<u32>, high: bool) -> Expr<u32> {
    if high {
        `{ let x = $a; let y = $b; if x > y { x } else { y } }`
    } else {
        `{ let x = $a; let y = $b; if x < y { x } else { y } }`
    }
}
"""


def source(functions, uses, kind, expanded):
    if not expanded:
        yield FIXED if kind == "fixed" else COMPUTED
    for i in range(functions):
        yield f"pub extern fn item_{i:05}(x: u32) -> u32 {{"
        a = "x"
        for j in range(uses):
            high = kind == "fixed" or j % 2 == 0
            b = f"{10 + (i * 13 + j * 7) % 72}u32"
            if expanded:
                op = ">" if high else "<"
                expr = f"{{ let x = {a}; let y = {b}; if x {op} y {{ x }} else {{ y }} }}"
            elif kind == "fixed":
                expr = f"larger!({a}, {b})"
            else:
                expr = f"choose!({a}, {b}, {str(high).lower()})"
            a = f"v{j}"
            yield f"    let {a} = {expr};"
        yield f"    {a}\n}}"


def oracle(functions):
    """Link all exports. Compute results separately from Proverb source generation."""
    yield "#include <stdint.h>"
    yield "#include <stdio.h>"
    for i in range(functions):
        yield f"extern uint32_t item_{i:05}(uint32_t);"
    yield "static uint32_t (*const items[])(uint32_t) = {"
    for i in range(functions):
        yield f"item_{i:05},"
    yield """};
int main(void) {
    uint32_t inputs[] = {0, 10, 47, 81, UINT32_MAX};
    for (unsigned i = 0; i < sizeof(items) / sizeof(*items); ++i) {
        for (unsigned k = 0; k < sizeof(inputs) / sizeof(*inputs); ++k) {
            uint32_t v = inputs[k];
            for (unsigned j = 0; j < USES; ++j) {
                uint32_t b = 10 + (13 * i + 7 * j) % 72;
                if (COMPUTED && (j % 2)) v = v < b ? v : b;
                else v = v > b ? v : b;
            }
            uint32_t actual = items[i](inputs[k]);
            if (actual != v) {
                fprintf(stderr, "item %u input %u: expected %u, got %u\\n", i, inputs[k], v, actual);
                return 1;
            }
        }
    }
    return 0;
}"""


def child_cpu():
    """A command waits for the daemon that compiles for it. In compilers from
    before #1274 the daemon ends after the command and is ours to wait for."""
    with contextlib.suppress(ChildProcessError):
        while True:
            os.wait()
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def build(args, directory, expanded, sample, checker):
    env = dict(
        os.environ,
        PROVERB_CACHE_DIR=str(directory / "cache"),
        PROVERB_KV_DIR=str(directory / "kv"),
        PROVERB_DAEMON_IDLE="0",
    )
    src = directory / "case.prvb"
    body = "\n".join(source(args.functions, args.uses, args.kind, expanded)) + "\n"
    src.write_text(body)
    obj = directory / "case.o"
    report = directory / "timings.json"
    cmd = [
        args.compiler,
        "build",
        src,
        "--profile",
        "dev",
        "--threads",
        str(args.jobs),
        "--backend",
        "cranelift",
        "--emit",
        "obj",
        "-o",
        obj,
        "--timings-json",
        report,
    ]
    before = child_cpu()
    start = time.monotonic_ns()
    subprocess.run(cmd, env=env, check=True, cwd=directory)
    wall_ms = (time.monotonic_ns() - start) / 1e6
    cpu_ms = (child_cpu() - before) * 1000
    stages = json.loads(report.read_text())["stages"]
    for stage in ["parse-files", "typed-body", "native-functions"]:
        counts = [s for s in stages if s["stage"] == stage]
        if (
            not counts
            or any(s["reused"] for s in counts)
            or not sum(s["recomputed"] for s in counts)
        ):
            raise RuntimeError(f"expected a cold {stage} stage, got {counts}")
    exe = directory / "verify"
    subprocess.run(["cc", "-no-pie", checker, obj, "-o", exe], check=True)
    subprocess.run([exe], check=True)
    return {
        "sample": sample,
        "kind": args.kind,
        "expanded": expanded,
        "jobs": args.jobs,
        "functions": args.functions,
        "uses_per_function": args.uses,
        "placements": args.functions * args.uses,
        "bytes": src.stat().st_size,
        "child_cpu_ms": cpu_ms,
        "wall_ms": wall_ms,
        "stages": stages,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("--kind", choices=["fixed", "computed"], default="fixed")
    parser.add_argument("--functions", type=int, default=100)
    parser.add_argument("--uses", type=int, default=5)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--samples", type=int, default=3)
    parser.add_argument("--paired", action="store_true", help="also build the macro source")
    args = parser.parse_args()
    if min(args.functions, args.uses, args.jobs, args.samples) < 1:
        parser.error("sizes, jobs and samples must be positive")
    if not os.environ.get("PROVERB_SYSROOT"):
        parser.error("set PROVERB_SYSROOT to a prepared, matching standard library")
    os.environ["PROVERB_SYSROOT"] = str(Path(os.environ["PROVERB_SYSROOT"]).resolve(strict=True))
    args.compiler = args.compiler.resolve(strict=True)
    adopt_daemons()
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp).resolve()
        check = root / "verify.c"
        check.write_text("\n".join(oracle(args.functions)))
        checker = root / "verify.o"
        subprocess.run(
            [
                "cc",
                "-c",
                check,
                "-o",
                checker,
                f"-DUSES={args.uses}",
                f"-DCOMPUTED={int(args.kind == 'computed')}",
            ],
            check=True,
        )
        for sample in range(args.samples):
            arms = [True, False] if args.paired else [True]
            for expanded in reversed(arms) if sample % 2 else arms:
                with tempfile.TemporaryDirectory(dir=root) as directory:
                    row = build(args, Path(directory), expanded, sample, checker)
                    print(json.dumps(row), flush=True)


if __name__ == "__main__":
    main()

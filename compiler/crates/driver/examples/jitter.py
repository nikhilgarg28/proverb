"""Paired fresh-process Jitter workloads. Pass the two release drivers."""

import argparse
import csv
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path


def source(n, edited):
    # A single demanded chain. Changing the leaf expression preserves
    # every signature. Both versions exercise the entire chain.
    expected = 7 ^ 1
    for i in range(1, n):
        expected ^= i
    leaf = "x ^ 2u32 ^ 3u32" if edited else "x ^ 1u32"
    return "\n".join(
        [
            "use std::test::{TestResult, expect};",
            f"fn leaf(x: u32) -> u32 {{ {leaf} }}",
            "fn f0(x: u32) -> u32 { leaf(x) }",
            *(
                f"fn f{i}(x: u32) -> u32 {{ f{i - 1}(x) ^ {i}u32 }}"
                for i in range(1, n)
            ),
            f"#[test] fn probe() -> TestResult {{ expect(f{n - 1}(7u32) == {expected}u32) }}",
        ]
    )


def trial(exe, count):
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        (root / "Proverb.toml").write_text('[package]\nname = "probe"\n')
        (root / "src").mkdir()
        env = dict(os.environ, PROVERB_KV_DIR=str(root / "db"))
        for case, profile in [
            ("cold", "dev"),
            ("ir", "release"),
            ("warm", "release"),
            ("edit", "release"),
        ]:
            if case in ("cold", "edit"):
                (root / "src/lib.prvb").write_text(source(count, case == "edit"))
            cmd = [
                exe,
                "test",
                "--jitter",
                "--timings",
                "--profile",
                profile,
                "-j",
                "2",
            ]
            start = time.monotonic_ns()
            run = subprocess.run(
                cmd,
                cwd=root,
                env=env,
                capture_output=True,
                text=True,
                timeout=180,
                check=False,
            )
            ms = (time.monotonic_ns() - start) / 1e6
            log = run.stdout + run.stderr
            if (
                run.returncode
                or "test probe ... ok" not in log
                or "jitter-fallback" in log
            ):
                raise RuntimeError(log)

            def numbers(pattern, log=log):
                matches = re.findall(pattern, log)
                if len(matches) != 1:
                    raise RuntimeError(log)
                return matches[0]

            hits, emitted = map(
                int, numbers(r"jitter-object\s+(\d+) reused, (\d+) recomputed")
            )
            ir, compiled = map(
                int, numbers(r"jitter-ir\s+(\d+) reused, (\d+) recomputed")
            )
            packed, decoded = map(
                int, numbers(r"(\d+) bytes packed, (\d+) bytes decoded")
            )
            children = float(numbers(r"test-children\s+([0-9.]+) ms"))
            if not {
                "cold": compiled >= count and hits == ir == 0,
                "ir": ir >= count and compiled == 1 and hits == 0,
                "warm": hits >= count and emitted == decoded == 0,
                "edit": hits >= count and emitted == compiled == 1,
            }[case]:
                raise RuntimeError(f"Unexpected {case} cache state\n{log}")
            yield [
                case,
                round(ms, 3),
                children,
                hits,
                emitted,
                ir,
                compiled,
                packed,
                decoded,
            ]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("postcard", type=Path)
    parser.add_argument("indexed", type=Path)
    parser.add_argument("--functions", type=int, default=128)
    parser.add_argument("--pairs", type=int, default=10)
    args = parser.parse_args()
    drivers = [
        ("postcard", args.postcard.resolve()),
        ("indexed", args.indexed.resolve()),
    ]
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(
        [
            "pair",
            "format",
            "case",
            "wall_ms",
            "children_ms",
            "native_hits",
            "emits",
            "ir_hits",
            "compiles",
            "packed_bytes",
            "decoded_bytes",
        ]
    )
    for pair in range(args.pairs + 1):
        for name, exe in drivers[:: 1 if pair % 2 else -1]:
            for row in trial(exe, args.functions):
                if pair:  # discard warmup pair
                    out.writerow([pair, name, *row])
                    sys.stdout.flush()

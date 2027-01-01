"""Exercise the existing derive boundary with the repository's session harness.

Uses an existing compiler feature as a control. No user macros are involved.
Pass the path to a checkout, its driver built with jitter and a matching sysroot.
"""

import argparse
import contextlib
import copy
import csv
import importlib.util
import io
import json
import math
import os
import statistics
import sys
import tempfile
from pathlib import Path


def observations(repo, driver, samples):
    spec = importlib.util.spec_from_file_location(
        "gate_session", repo / "perf/session.py"
    )
    session = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(session)
    measure, edits = session.measure, session.edits

    def side(args, root, jitter, compiler, sysroot, backend):
        local = copy.copy(args)
        local.with_copy = root.name == "version-0"
        yield from measure(local, root, jitter, compiler, sysroot, backend)

    def fixture(args):
        marker = "#[derive(Copy)]"
        attr = marker if args.with_copy else " " * len(marker)
        for src, expected, pos in edits(args):
            yield f"{attr}\npub struct Marker {{ pub v: u32 }}\n" + src, expected, pos

    session.measure, session.edits = side, fixture
    for count in [100, 1024]:
        for fresh in [False, True]:
            saved = sys.argv
            sys.argv = [
                "session",
                str(driver),
                "--baseline",
                str(driver),
                "--jobs",
                "2",
                "--samples",
                str(samples),
                "--functions",
                str(count),
            ]
            if fresh:
                sys.argv.append("--fresh")
            lines = io.StringIO()
            try:
                with contextlib.redirect_stdout(lines):
                    session.main()
            finally:
                sys.argv = saved
            for line in lines.getvalue().splitlines():
                row = json.loads(line)

                def numbers(stage, field, row=row):
                    return (
                        "/".join(
                            str(s.get(field, "?"))
                            for s in row["stages"]
                            if s["stage"] == stage
                        )
                        or "-"
                    )

                yield {
                    "functions": count,
                    "process": "restart" if fresh else "live",
                    "runner": row["mode"],
                    "fixture": "copy" if row["version"] == "candidate" else "plain",
                    "sample": row["sample"],
                    "expected": row["expected"],
                    "result_ms": round(row["result_ms"], 4),
                    "complete_ms": round(row["complete_ms"], 4),
                    "restored": numbers("checked-components", "restored"),
                    "omitted": numbers("checked-components", "omitted"),
                    "visited": numbers("resident-bodies", "visited"),
                    "typed": numbers("typed-export", "recomputed"),
                    "elaborated": numbers("elaborated-decl", "recomputed"),
                    "checked": numbers("checked-body", "recomputed"),
                    "erased": numbers("erased-instance", "recomputed"),
                    "erased_hits": numbers("erased-instance", "reused"),
                    "jit_objects_emitted": numbers("jitter-object", "recomputed"),
                    "jit_objects_from_store": numbers("jitter-object", "reused"),
                    "jit_new_links": numbers("jitter-link", "recomputed"),
                    "jit_reused_links": numbers("jitter-link", "reused"),
                    "jit_resolved": numbers("jitter-unit", "resolved"),
                }


def report(rows):
    for count in (100, 1024):
        for process in ("live", "restart"):
            for runner in ("aot", "jitter"):
                values = []
                for fixture in ("plain", "copy"):
                    subset = [
                        r
                        for r in rows
                        if (r["functions"], r["process"], r["runner"], r["fixture"])
                        == (count, process, runner, fixture)
                        and r["sample"]
                    ]
                    times = [r["result_ms"] for r in subset]
                    values.append(times)
                    print(
                        count,
                        process,
                        runner,
                        fixture,
                        len(times),
                        "edits",
                        f"median {statistics.median(times):.2f} p95 {sorted(times)[math.ceil(0.95 * len(times)) - 1]:.2f}",
                        "ms",
                        *[
                            key + "=" + ",".join(sorted({r[key] for r in subset}))
                            for key in ("restored", "visited", "checked")
                        ],
                    )
                print(
                    f"paired copy - plain {statistics.median(b - a for a, b in zip(*values, strict=True)):+.2f} ms"
                )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("repo", type=Path)
    parser.add_argument("driver", type=Path)
    parser.add_argument("sysroot", type=Path)
    parser.add_argument("--samples", type=int, default=20)
    parser.add_argument("--out", type=Path, default=Path("edits.csv"))
    options = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        os.environ.update(
            PROVERB_SYSROOT=str(options.sysroot.resolve()),
            PROVERB_KV_BACKEND="gravel",
            PROVERB_CACHE_DIR=tmp,
        )
        data = list(
            observations(
                options.repo.resolve(), options.driver.resolve(), options.samples
            )
        )
    with options.out.open("w", newline="") as file:
        writer = csv.DictWriter(file, fieldnames=list(data[0].keys()))
        writer.writeheader()
        writer.writerows(data)
    report(data)

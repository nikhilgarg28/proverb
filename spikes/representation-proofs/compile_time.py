"""Compare release drivers on fresh, identical inputs. No dependencies."""
import argparse
import json
import os
from pathlib import Path
import statistics
import subprocess
import tempfile
import time


def source(kind):
    if kind == "std":
        return "fn main() {}\n"
    if kind == "reader":
        fields = ", ".join(f"f{i}: u8" for i in range(8))
        return ("use foundation::mem::TryFromBytes;\n"
                "#[repr(C)] #[derive(TryFromBytes)]\n"
                f"pub struct Header {{ {fields} }}\nfn main() {{}}\n")
    if kind == "distinct":
        text = "use foundation::mem::Coerce;\n"
        for i in range(1000):
            text += f"#[repr(transparent)] struct Id{i} {{ value: u32 }}\n"
            text += f"fn f{i}(x: u32) -> Id{i} {{ x.coerce() }}\n"
        return text + "fn main() {}\n"
    calls = kind != "ordinary"
    text = "use foundation::mem::Coerce;\n" if calls else ""
    # An ordinary program has nothing from this change, so that a driver
    # without `repr` can be the baseline.
    text += "#[repr(transparent)] " if calls else ""
    text += "struct Id { value: u32 }\n"
    expr = "x.coerce()" if calls else "Id { value: x }"
    for i in range(1000):
        if kind in ("fixed", "varied"):
            n = i + 1 if kind == "varied" else 7
            text += f"fn f{i}(x: [u32; {n}]) -> [Id; {n}] {{ {expr} }}\n"
        else:
            text += f"fn f{i}(x: u32) -> Id {{ {expr} }}\n"
    return text + "fn main() {}\n"


def clock():
    # A daemon does the work and isn't a child, so its processor time isn't
    # visible here. Pin the script to one processor and use wall time.
    return time.perf_counter()


def run(driver, kind, warm=None, checker=None, threads=1, stages=("chapter13-check",)):
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        path = directory / "workload.prvb"
        path.write_text(source(kind))
        sysroot = directory / "sysroot" if warm is None else warm
        report = directory / "timings.json"
        flags = ["--timings-json", report] if checker is not None and kind != "std" else []
        before = clock()
        result = subprocess.run(
            [driver, "check", path, "--offline", "--threads", str(threads), *flags],
            env=dict(os.environ, PROVERB_CACHE_DIR=str(directory / "cache"),
                     PROVERB_SYSROOT=str(sysroot),
                     PROVERB_DAEMON_IDLE="0"),
            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True, cwd=directory,
        )
        elapsed = clock() - before
        if result.returncode:
            raise SystemExit(result.stderr)
        if flags:
            report_stages = json.loads(report.read_text())["stages"]
            sample = {}
            for stage in stages:
                times = [s["ms"] for s in report_stages if s["stage"] == stage]
                if len(times) != 1 or times[0] <= 0:
                    raise SystemExit(f"expected one positive {stage} duration, got {times}")
                sample[stage] = times[0]
            checker.append(sample)
        if not list(sysroot.glob("*.core")):
            raise SystemExit("std was not rebuilt")
        return round(elapsed, 6)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("drivers", type=Path, nargs="+")
    parser.add_argument("--samples", type=int, default=5)
    parser.add_argument("--threads", type=int, default=1, help="workers per compiler process")
    parser.add_argument("--std-samples", type=int,
                        help="override --samples only for the cold std workload")
    cases = ["coerce", "ordinary", "std"]
    parser.add_argument("--cases", nargs="+", choices=cases + ["fixed", "varied", "distinct", "reader"], default=cases)
    parser.add_argument("--timings", action="store_true", help="also time the Core checker in ms")
    parser.add_argument("--stage", action="append", default=[],
                        help="report a named stage in ms on warm workloads (repeatable)")
    args = parser.parse_args()
    stages = list(dict.fromkeys((["chapter13-check"] if args.timings else []) + args.stage))
    bins = [p.resolve(strict=True) for p in args.drivers]
    if (args.threads < 1 or args.samples < 1 or len(set(bins)) != len(bins)
            or (args.std_samples is not None and args.std_samples < 1)):
        parser.error("supply distinct release drivers and positive sample and thread counts")
    with tempfile.TemporaryDirectory() as tmp:
        roots = [Path(tmp) / str(i) for i in range(len(bins))]
        for kind in args.cases:
            if kind != "std":
                for driver, root in zip(bins, roots):
                    if not root.is_dir():
                        run(driver, "ordinary", root, threads=args.threads)
            vals = [[] for _ in bins]
            reports = [[] for _ in bins]
            samples = args.std_samples if kind == "std" and args.std_samples else args.samples
            for i in range(samples):
                for j in range(len(bins))[::1 if i % 2 == 0 else -1]:
                    elapsed = run(bins[j], kind, roots[j] if kind != "std" else None,
                                  reports[j] if stages else None, args.threads, stages)
                    vals[j].append(elapsed)
                    print(kind, bins[j], elapsed, flush=True)
            for stage in stages if kind != "std" else []:
                checks = [[sample[stage] for sample in report] for report in reports]
                times = [statistics.median(c) for c in checks]
                paired = [[b / a for a, b in zip(checks[0], v)] for v in checks]
                print(json.dumps(dict(stage=stage, workload=kind, threads=args.threads,
                                      pairs=samples,
                                      paired_median_ratio=[round(statistics.median(r), 4) for r in paired],
                                      over_budget=[sum(t > 1.05 for t in r) for r in paired],
                                      wall_ms=checks, median_ms=times,
                                      ratio=[round(t / times[0], 4) for t in times])), flush=True)
            med = [statistics.median(v) for v in vals]
            paired = [[b / a for a, b in zip(vals[0], v)] for v in vals]
            print(json.dumps(dict(workload=kind, drivers=list(map(str, bins)), threads=args.threads,
                                  pairs=samples,
                                  paired_median_ratio=[round(statistics.median(r), 4) for r in paired],
                                  over_budget=[sum(t > 1.05 for t in r) for r in paired],
                                  seconds=vals, median=med,
                                  ratio=[round(m / med[0], 4) for m in med])), flush=True)


if __name__ == "__main__":
    main()

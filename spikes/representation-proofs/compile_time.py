"""Compare release drivers on fresh, identical inputs. No dependencies."""
import argparse
import json
import os
from pathlib import Path
import resource
import statistics
import subprocess
import tempfile


def source(kind):
    if kind == "std":
        return "fn main() {}\n"
    calls = kind == "coerce"
    text = "use foundation::mem::Coerce;\n" if calls else ""
    text += "#[repr(transparent)] struct Id { value: u32 }\n"
    expr = "x.coerce()" if calls else "Id { value: x }"
    for i in range(1000):
        text += f"fn f{i}(x: u32) -> Id {{ {expr} }}\n"
    return text + "fn main() {}\n"


def cpu():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime + r.ru_stime


def run(driver, kind, warm=None):
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        path = directory / "workload.prvb"
        path.write_text(source(kind))
        sysroot = directory / "sysroot" if warm is None else warm
        before = cpu()
        subprocess.run(
            [driver, "check", path, "--offline", "--threads", "1"],
            env=dict(os.environ, PROVERB_CACHE_DIR=str(directory / "cache"),
                     PROVERB_SYSROOT=str(sysroot)),
            check=True, stdout=subprocess.DEVNULL, cwd=directory,
        )
        elapsed = cpu() - before
        if not list(sysroot.glob("*.core")):
            raise SystemExit("std was not rebuilt")
        return round(elapsed, 6)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("drivers", type=Path, nargs="+")
    parser.add_argument("--samples", type=int, default=5)
    cases = ["coerce", "ordinary", "std"]
    parser.add_argument("--cases", nargs="+", choices=cases, default=cases)
    args = parser.parse_args()
    bins = [p.resolve(strict=True) for p in args.drivers]
    if args.samples < 1 or len(set(bins)) != len(bins):
        parser.error("supply distinct release drivers and a positive sample count")
    with tempfile.TemporaryDirectory() as tmp:
        roots = [Path(tmp) / str(i) for i in range(len(bins))]
        for kind in args.cases:
            if kind != "std":
                for driver, root in zip(bins, roots):
                    if not root.is_dir():
                        run(driver, "ordinary", root)
            vals = [[] for _ in bins]
            for i in range(args.samples):
                for j in range(len(bins))[::1 if i % 2 == 0 else -1]:
                    elapsed = run(bins[j], kind, roots[j] if kind != "std" else None)
                    vals[j].append(elapsed)
                    print(kind, bins[j], elapsed, flush=True)
            med = [statistics.median(v) for v in vals]
            print(json.dumps(dict(workload=kind, drivers=list(map(str, bins)),
                                  cpu_seconds=vals, median=med,
                                  ratio=[round(m / med[0], 4) for m in med])), flush=True)


if __name__ == "__main__":
    main()

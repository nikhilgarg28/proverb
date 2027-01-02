"""Compare two Proverb drivers on fresh and unchanged example checks."""

import argparse
import hashlib
import json
import shutil
import tempfile
from pathlib import Path
from statistics import median

from bench import HERE, compile_sample


def child_cpu_ms():
    # Only the driver and its children run between the two readings.
    import resource

    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return (usage.ru_utime + usage.ru_stime) * 1000


def edit_bench(root):
    # All five binaries call this function from main. Change its body
    # without touching the contract or any of its callers.
    path = root / "src/main.prvb"
    text = path.read_text()
    signature = "pub extern fn bench(seed: u32) -> u32 {"
    if text.count(signature) != 1:
        raise ValueError(f"expected one benchmark entry in {path}")
    path.write_text(text.replace(signature, signature + "\n    let _ = 0u8;"))


def check_pair(driver, package, modes, cpu, sysroot):
    # A fresh process can still have a warm package cache. Verify the work
    # rather than inferring it from wall time or the process boundary.
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        shutil.copytree(
            HERE, work, dirs_exist_ok=True, ignore=shutil.ignore_patterns("target", "__pycache__")
        )
        pair = {}
        for mode in modes:
            if mode == "edited":
                edit_bench(work / package)
            if cpu:
                start = child_cpu_ms()
            report = compile_sample(driver, work / package, "check", work, sysroot=sysroot)
            if cpu:
                report["child_cpu_ms"] = child_cpu_ms() - start
            work_counts = next(row for row in report["stages"] if row["stage"] == "typed-body")
            counts = (work_counts["recomputed"], work_counts["reused"])
            if mode == "fresh":
                if not counts[0] or counts[1]:
                    raise ValueError(f"unexpected fresh work for {package} from {driver}: {counts}")
                bodies = counts[0]
            else:
                changed = 1 if mode == "edited" else 0
                if counts != (changed, bodies - changed):
                    raise ValueError(f"unexpected {mode} work for {package} from {driver}: {counts}")
            pair[mode] = report
        return pair


def summarize(pairs, mode, field="total_ms"):
    base = [p["base"][mode][field] for p in pairs]
    head = [p["head"][mode][field] for p in pairs]
    differences = [h - b for b, h in zip(base, head)]
    return {
        "base_ms": median(base),
        "head_ms": median(head),
        "paired_delta_ms": median(differences),
        "min_delta_ms": min(differences),
        "max_delta_ms": max(differences),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("head", type=Path)
    packages = sorted(p.parent.name for p in HERE.glob("*/bench.json"))
    parser.add_argument("--package", choices=packages, help="default is every benchmark package")
    parser.add_argument("--samples", type=int, default=6, help="pairs, excluding warmup")
    parser.add_argument("--json", action="store_true", help="include every stage and sample")
    parser.add_argument(
        "--cpu", action="store_true", help="compare child CPU time on Unix, keeping wall times in JSON"
    )
    parser.add_argument(
        "--edit", action="store_true", help="also edit one benchmark body and check caller reuse"
    )
    args = parser.parse_args()
    modes = ["fresh", "unchanged"]
    if args.edit:
        modes.append("edited")
    if args.cpu:
        try:
            child_cpu_ms()
        except ImportError:
            parser.error("--cpu needs the Unix resource module")
    field = "child_cpu_ms" if args.cpu else "total_ms"
    if args.samples < 2:
        parser.error("use at least two pairs to measure both orders")

    drivers = {"base": args.base.resolve(), "head": args.head.resolve()}
    hashes = {key: hashlib.sha256(path.read_bytes()).hexdigest() for key, path in drivers.items()}
    samples = {name: [] for name in ([args.package] if args.package else packages)}
    # A compiler stamp can invalidate another build's cached std even
    # when both executables have different names. Populate one cache per
    # side during warmup, then keep it for every package and sample.
    with tempfile.TemporaryDirectory() as cache:
        for i in range(-1, args.samples):
            for name, pairs in samples.items():
                order = ["base", "head"] if i % 2 == 0 else ["head", "base"]
                pair = {
                    key: check_pair(drivers[key], name, modes, args.cpu, Path(cache) / key)
                    for key in order
                }
                if i >= 0:
                    pairs.append(pair)

    summary = {}
    for name, pairs in samples.items():
        summary[name] = {mode: summarize(pairs, mode, field) for mode in modes}
        if not args.json:
            for mode, row in summary[name].items():
                print(
                    f"{name:10} {mode:10} {row['base_ms']:8.2f} -> {row['head_ms']:8.2f} ms"
                    f"  paired change {row['paired_delta_ms']:+.2f} ms"
                    f"  [{row['min_delta_ms']:+.2f}, {row['max_delta_ms']:+.2f}]"
                )
    if args.json:
        result = {"driver_sha256": hashes, "summary": summary, "pairs": samples}
        if args.cpu:
            result["summary_field"] = field
        print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

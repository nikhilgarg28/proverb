"""Compare paired native samples against the fastest measured assembly per case."""
import argparse
import csv
import math
from pathlib import Path
from statistics import median
import sys

import remaining
from hand import CASES as GENERATED
from compare import SUITE

sys.path.insert(0, str(SUITE / "external"))
from pipeline import CASES as PIPELINE
from portable import HOLDOUTS
from run import CASES as EXTERNAL


def read_run(path, cases, *, include_input=False):
    builds = {name: {} for name in cases}
    with path.open() as file:
        for row in csv.DictReader(file):
            name = row.get("case", row.get("name"))
            if include_input:
                name = f"{name}-{row['n']}"
            key = row["build"]
            if key in builds[name]:
                raise ValueError(f"duplicate {name}/{key}")
            # Generated-input samples are whole batches. The external
            # harness already reports per-call times.
            scale = 1e9 / int(row["calls"]) if "case" in row else 1
            values = [float(v) * scale for k, v in row.items()
                      if k.startswith("r") and k[1:2].isdigit()]
            if not values or not all(math.isfinite(x) and x > 0 for x in values):
                raise ValueError(f"bad samples for {name}/{key}")
            builds[name][key] = values
    return {name: row for name, row in builds.items() if row}


def samples(path, cases, repeats):
    builds = read_run(path, cases)
    for repeat in repeats:
        for name, extra in read_run(repeat, cases).items():
            if name not in builds or builds[name].keys() != extra.keys():
                raise ValueError(f"changed comparison for {name}")
            if len({len(v) for v in extra.values()}) != 1:
                raise ValueError(f"unpaired rounds for {name}")
            for key, values in extra.items():
                builds[name][key].extend(values)
    for name in cases:
        row = builds.get(name, {})
        if not {"proverb", "hand"} <= row.keys():
            raise ValueError(f"missing pair for {name}")
        peers = [k for k in ("hand", "vnni", "packed") if k in row]
        peer = min(peers, key=lambda k: median(row[k]))
        pv, asm = row["proverb"], row[peer]
        ratio = median(x / y for x, y in zip(pv, asm, strict=True))
        yield name, peer, len(pv), median(pv), median(asm), ratio


def check_inventory():
    def require_equal(label, actual, expected):
        if actual != expected:
            raise ValueError(f"{label} coverage mismatch {sorted(actual ^ expected)}")

    generated = {p.stem for p in (SUITE / "broad").glob("*.prvb")}
    generated.update(p.parent.name for p in SUITE.glob("*/idiomatic.prvb"))
    external = {p.stem for p in (SUITE / "external").glob("*.prvb")}
    require_equal("generated", set(GENERATED) | set(remaining.NAMES), generated)
    if set(GENERATED) & set(remaining.NAMES):
        raise ValueError("duplicate generated benchmark")
    require_equal("assembly groups", set(remaining.SOURCES), set(remaining.NAMES))
    require_equal("external", set(EXTERNAL) | set(PIPELINE) | set(HOLDOUTS), external)
    if len(EXTERNAL) + len(PIPELINE) + len(HOLDOUTS) != len(external):
        raise ValueError("duplicate external benchmark")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("generated", type=Path)
    parser.add_argument("external", type=Path)
    parser.add_argument("pipeline", type=Path)
    parser.add_argument("--remaining", required=True, type=Path, help="include the full original and broad suites")
    parser.add_argument("--holdouts", required=True, type=Path, help="include all portable holdouts")
    for label in ("generated", "external", "pipeline", "remaining", "holdouts"):
        parser.add_argument(f"--repeat-{label}", type=Path, action="append", default=[],
                            help="pool an additional run of the same builds, including subsets")
    parser.add_argument("--limit", type=float, default=1.0)
    args = parser.parse_args()
    if not math.isfinite(args.limit) or args.limit <= 0:
        parser.error("--limit must be positive and finite")
    check_inventory()
    groups = [("generated", GENERATED), ("external", EXTERNAL), ("pipeline", PIPELINE),
              ("remaining", remaining.CASES), ("holdouts", HOLDOUTS)]
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["suite", "case", "peer", "rounds", "proverb_ns", "hand_ns", "paired_ratio"])
    misses = []
    for label, cases in groups:
        repeats = getattr(args, f"repeat_{label}")
        for name, peer, n, pv, hand, ratio in samples(getattr(args, label), cases, repeats):
            writer.writerow([label, name, peer, n, round(pv, 2), round(hand, 2), round(ratio, 4)])
            if ratio > args.limit:
                misses.append(f"{label}/{name}")
    if misses:
        sys.exit(f"Above {args.limit}x on " + ", ".join(misses))


if __name__ == "__main__":
    main()

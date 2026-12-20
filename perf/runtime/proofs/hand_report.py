"""Compare paired native samples against the fastest measured assembly per case."""
import argparse
import csv
import math
from pathlib import Path
from statistics import median
import sys

from hand import CASES as GENERATED
from compare import SUITE

sys.path.insert(0, str(SUITE / "external"))
from pipeline import CASES as PIPELINE
from run import CASES as EXTERNAL


def read_run(path, cases):
    builds = {name: {} for name in cases}
    with path.open() as file:
        for row in csv.DictReader(file):
            name = row.get("case", row.get("name"))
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("generated", type=Path)
    parser.add_argument("external", type=Path)
    parser.add_argument("pipeline", type=Path)
    for label in ("generated", "external", "pipeline"):
        parser.add_argument(f"--repeat-{label}", type=Path, action="append", default=[],
                            help="pool an additional run of the same builds, including subsets")
    parser.add_argument("--limit", type=float, default=1.15)
    args = parser.parse_args()
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["suite", "case", "peer", "rounds", "proverb_ns", "hand_ns", "paired_ratio"])
    misses = []
    for label, cases in [("generated", GENERATED), ("external", EXTERNAL), ("pipeline", PIPELINE)]:
        repeats = getattr(args, f"repeat_{label}")
        for name, peer, n, pv, hand, ratio in samples(getattr(args, label), cases, repeats):
            writer.writerow([label, name, peer, n, round(pv, 2), round(hand, 2), round(ratio, 4)])
            if ratio > args.limit:
                misses.append(f"{label}/{name}")
    if misses:
        sys.exit(f"Above {args.limit}x on " + ", ".join(misses))


if __name__ == "__main__":
    main()

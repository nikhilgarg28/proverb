"""Report per-round speedups against Rust and C over the full runtime inventory."""
import argparse
import csv
from pathlib import Path
from statistics import median
import sys

from hand_report import EXTERNAL, HOLDOUTS, PIPELINE, check_inventory, read_run
from remaining import INPUTS


def ratio(left, right):
    return median(a / b for a, b in zip(left, right, strict=True))


def comparisons(path, names, generated):
    data = read_run(path, names, include_input=generated)
    for name in names:
        rows = data.get(name, {})
        if not {"proverb", "c", "rust"} <= rows.keys():
            raise ValueError(f"missing language peer for {name}")
        pv, rust, c = (rows[k] for k in ("proverb", "rust", "c"))
        yield [name, len(pv), *(round(median(v), 3) for v in (pv, rust, c)),
               round(ratio(rust, pv), 6), round(ratio(c, pv), 6)]


def describe(label, pairs):
    n = len(pairs)
    both = sum(min(pair) >= 1 for pair in pairs)
    print(f"{label} ({n} cases) matched or beat both on {both}", file=sys.stderr)
    for i, language in enumerate(("Rust", "C")):
        values = [pair[i] for pair in pairs]
        wins = sum(v >= 1 for v in values)
        ahead = sum(v > 1.05 for v in values)
        behind = sum(v < 1/1.05 for v in values)
        print(f"  {language} median {median(values):.4f}x, parity or faster {wins}, "
              f"ahead/close/behind {ahead}/{n-ahead-behind}/{behind}", file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for group in ("generated", "external", "pipeline", "holdouts"):
        parser.add_argument(group, type=Path)
    args = parser.parse_args()
    check_inventory()
    generated = [f"{case}-{n}" for case, values in INPUTS.items() for n in values]
    groups = [("generated", generated), ("external", EXTERNAL),
              ("pipeline", PIPELINE), ("holdouts", HOLDOUTS)]
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["suite", "case", "rounds", "proverb_ns", "rust_ns", "c_ns",
                     "rust_over_proverb", "c_over_proverb"])
    cases = {}
    programs = {}
    for group, names in groups:
        for row in comparisons(getattr(args, group), names, group == "generated"):
            writer.writerow([group, *row])
            name = row[0].rsplit("-", 1)[0] if group == "generated" else row[0]
            cases.setdefault(group, []).append(row[-2:])
            programs.setdefault((group, name), []).append(row[-2:])
    for group, pairs in cases.items():
        describe(group, pairs)
    describe("all external inputs", [v for g in cases if g != "generated" for v in cases[g]])
    describe("all cases", [v for pair in cases.values() for v in pair])
    describe("equal program weight", [(median(r), median(c))
                                      for r, c in (zip(*v) for v in programs.values())])


if __name__ == "__main__":
    main()

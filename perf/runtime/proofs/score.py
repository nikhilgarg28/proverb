"""Score paired broad.py or hand.py samples, requiring every distribution to qualify."""
import argparse
from collections import defaultdict
import csv
from fractions import Fraction
from statistics import median


def comparison(a, b):
    """Return median paired time ratio and count of strictly faster rounds."""
    def calls(row):
        n = int(row["calls"])
        if n <= 0 or n % 4:
            raise ValueError("expected positive four-input batches")
        return n

    if Fraction(int(a["checksum"]), calls(a)) != Fraction(int(b["checksum"]), calls(b)):
        raise ValueError("unequal normalized checksums")
    ratios = [float(a[k]) / calls(a) / (float(b[k]) / calls(b))
              for k in a if k.endswith("_seconds")]
    return median(ratios), sum(r < 1 for r in ratios), len(ratios)


def score(rows, candidate):
    cases = defaultdict(dict)
    for row in rows:
        if row.get("split") == "probe":
            continue
        key = (row["target"], row["case"], int(row["n"]))
        if row["build"] in cases[key]:
            raise ValueError(f"duplicate measurement for {key} {row['build']}")
        cases[key][row["build"]] = row
    by_program = defaultdict(list)
    print("target program input   time ratios (faster rounds)")
    for (target, name, n), builds in sorted(cases.items()):
        lead = close = True
        detail = []
        peers = ["rust", "c", "before" if candidate == "proverb" else "proverb"]
        if "hand" in builds and candidate != "hand":
            peers.append("hand")
        for peer in peers:
            if peer == "before" and peer not in builds:
                continue
            ratio, wins, count = comparison(builds[candidate], builds[peer])
            detail.append(f"{peer} {ratio:.3f} ({wins}/{count})")
            if peer in ("rust", "c"):
                lead &= ratio <= .95 and wins * 11 >= count * 8
                close &= ratio <= 1.05
        by_program[target, name].append((lead, close))
        print(target, name, n, *detail)
    for target in sorted({t for t, _ in by_program}):
        results = {k: v for (t, k), v in by_program.items() if t == target}
        for i, label in enumerate(["clear lead", "within 5% or faster"]):
            names = [k for k, inputs in results.items() if all(x[i] for x in inputs)]
            print(target, label, f"{len(names)}/{len(results)}", *names)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv", type=argparse.FileType("r"))
    parser.add_argument("--candidate", default="proverb")
    args = parser.parse_args()
    score(csv.DictReader(args.csv), args.candidate)

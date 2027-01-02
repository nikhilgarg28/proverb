"""Audit the outcomes before summarizing. All time columns are nanoseconds."""
import csv
import sys
from collections import defaultdict
from pathlib import Path
from statistics import median, quantiles

root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent
suites = [
    ("stdlib", 1, "0123469", "pow-numerals.accept"),
    ("primary", 16, "01234569", "direct12"),
    ("additional", 10, "0236", "intadd twosided"),
    ("runtime", 10, "01234569", "word12 direct4 direct8 wide12 empty"),
    ("logic", 10, "012346", "combination.accept sum8 chain12 tightening.accept nat-sub-split.accept weighted signed"),
    ("controls", 1, "0123469", "implies-fact.reject no-unfold.reject nonlinear.reject omega-shadow.reject invalid ne-split.accept multi-hop.accept chain4"),
    ("mutants", 1, "78", "word12 combination.accept sum8"),
]
fields = "total prepare search combine emit close check elab fill pipeline recheck".split()
print("case,mode,n,ok,rows,used,fast," + ",".join(k+"_ms" for k in fields) +
      ",linear_p25_ms,linear_p75_ms,pipeline_p25_ms,pipeline_p75_ms")
for suite, n, modes, names in suites:
    grouped = defaultdict(list)
    with (root / (suite + ".csv")).open() as file:
        for record in csv.DictReader(file):
            name = record.pop("case")
            row = {k: int(v) for k, v in record.items()}
            row["pipeline"] = row["elab"] + row["fill"]
            m = str(row["mode"])
            assert name in names.split() and m in modes, (name, m)
            reject = suite == "stdlib" or name.endswith(".reject") or name in ("invalid", "signed")
            assert row["ok"] == int(not reject and suite != "mutants"), (name, row)
            if suite == "mutants":
                assert row["fast"] and row["check"] and not row["accepted"], row
            if m == "5" and name != "empty":
                assert row["hits"] == 1 and row["misses"] == 0, row
            if suite in ("runtime", "logic", "primary", "additional") and name not in ("empty", "signed"):
                assert row["accepted"] > 0, (name, row)
            grouped[name, m].append(row)
    for name in names.split():
        for m in modes:
            group = grouped[name, m]
            assert sorted(r["rep"] for r in group) == list(range(2, 2+n)), (name, m, len(group))
            values = {k: [r[k] for r in group] for k in group[0]}
            ms = [median(values[k]) for k in fields]
            for key in ("total", "pipeline"):
                if n > 1:
                    lo, _, hi = quantiles(values[key], n=4, method="inclusive")
                    ms.extend([lo, hi])
                else:
                    ms.extend([values[key][0]]*2)
            print(name, m, n, *(int(median(values[k])) for k in ("ok", "rows", "used", "fast")),
                  *(f"{v / 1e6:.4f}" for v in ms), sep=",")

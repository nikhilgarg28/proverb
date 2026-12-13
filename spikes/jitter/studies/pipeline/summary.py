"""Aggregate per-command elapsed times and medians of stage totals within commands."""

import json, statistics as st, csv
from collections import defaultdict

rows = defaultdict(list)
for line in open("runs.jsonl"):
    r = json.loads(line)
    if r["i"] >= 0:
        rows[r["n"], r["case"]].append(r)
for (n, c), rs in rows.items():
    keys = set().union(*(r["stages"].keys() for r in rs))
    times = {s: st.median(r["stages"].get(s, 0) for r in rs) for s in keys}
    print(
        n,
        c,
        len(rs),
        f"wall={st.median(r['wall_ms'] for r in rs):.2f}",
        " ".join(
            f"{s}={t:.2f}"
            for s, t in sorted(times.items(), key=lambda kv: -kv[1])
            if t > 0.2
        ),
    )
a = defaultdict(list)
for r in csv.DictReader(open("prefix.csv")):
    a[int(r["functions"])].append((float(r["with_std_ms"]), float(r["beside_std_ms"])))
for n, rows in a.items():
    print(
        "typecheck", n, "with and beside", *(round(st.median(t), 3) for t in zip(*rows))
    )
root = list(csv.DictReader(open("sysroot.csv")))
for key in root[0]:
    if key != "kernel_ok":
        print(key, round(st.median(float(r[key]) for r in root), 3))
    else:
        print(
            "library kernel initialized",
            sum(r[key] == "true" for r in root),
            "of",
            len(root),
        )

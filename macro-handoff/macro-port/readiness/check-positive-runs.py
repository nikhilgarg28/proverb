"""Match independent execution observations to this replay's input bytes and verdicts."""
import csv, hashlib, pathlib, sys
p = pathlib.Path(sys.argv[1])
seen = set()
for row in pathlib.Path(sys.argv[2]).read_text().splitlines():
    name, rc, digest = row.split()
    package = name + ".accept.json"
    if package in seen or rc != "43" or hashlib.sha256((p/"current"/package).read_bytes()).hexdigest() != digest:
        raise SystemExit("Unexpected, stale or repeated result for " + name)
    seen.add(package)
with (p/"outcomes.csv").open() as f:
    accepted = {r["package"] for r in csv.DictReader(f) if r["status"] == "positive accepted"}
if not accepted or seen != accepted:
    raise SystemExit("Mismatch between accepted and executed programs " + str(seen ^ accepted))
print(len(seen), "matching accepted and executed positive programs")

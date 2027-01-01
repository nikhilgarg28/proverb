"""Verify the sample against exact source archives. No crate is built or executed."""
import argparse
import collections
import csv
import hashlib
import io
import pathlib
import re
import tarfile
import urllib.request

HERE = pathlib.Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("cache", type=pathlib.Path, help="directory of unmodified .crate archives")
parser.add_argument("--fetch", action="store_true", help="fetch missing archives from static.crates.io")
parser.add_argument("--context", type=int, default=0, help="show N lines before and after each selected line")
parser.add_argument("--write", action="store_true", help="regenerate the review table")
args = parser.parse_args()
args.cache.mkdir(parents=True, exist_ok=True)
# Deliberately broad. These are lead counts, never denominators for a coverage rate.
pattern = re.compile(r"transmute|from_raw_parts|read_unaligned|assume_init|\.cast[<(]|as \*(?:const|mut)|from_utf8_unchecked|align_to|\bzeroed\(")
rows = list(csv.DictReader((HERE / "operations.tsv").read_text().splitlines(), delimiter="\t"))
mapping = dict(line.split() for line in (HERE / "routes.txt").read_text().splitlines())
if len({(r["crate"],r["source"],r["line"]) for r in rows}) != len(rows):
    raise ValueError("duplicate site")
totals = collections.Counter()
report = ["# Rust source observations", "", "Generated from [the classifications](operations.tsv) by [check.py](check.py). See [method and limits](README.md). Source links identify the release and anchor line.", "",
          "| Released source | Route | Observation and condition |", "|---|---|---|"]
files = leads = 0
seen = set()
for entry in (HERE / "archives.sha256").read_text().splitlines():
    sha, name = entry.split()
    if not re.fullmatch(r"[a-z0-9_-]+-\d+\.\d+\.\d+\.crate", name):
        raise ValueError(name)
    bundle = args.cache / name
    stem = bundle.stem
    crate, version = stem.rsplit("-", 1)
    if args.fetch and not bundle.exists():
        with urllib.request.urlopen(f"https://static.crates.io/crates/{crate}/{name}", timeout=45) as f:
            blob = f.read()
        if hashlib.sha256(blob).hexdigest() != sha:
            raise ValueError(name)
        bundle.write_bytes(blob)
    blob = bundle.read_bytes()
    if hashlib.sha256(blob).hexdigest() != sha:
        raise ValueError(name)
    src = {}
    with tarfile.open(fileobj=io.BytesIO(blob), mode="r:gz") as archive:
        for member in archive:
            if member.isfile() and member.name.startswith(stem + "/src/") and member.name.endswith(".rs"):
                lines = archive.extractfile(member).read().decode().splitlines()
                src[member.name[len(stem)+5:]] = lines
                files += 1
                leads += sum(bool(pattern.search(s)) for s in lines if not s.lstrip().startswith("//"))
    for r in sorted((r for r in rows if r["crate"] == crate), key=lambda r: (r["source"],int(r["line"]))):
        path, n, route, desc = r["source"], int(r["line"]), r["route"], r["operation and safety condition"]
        lines = src[path]
        if n < 1 or not lines[n-1].strip():
            raise ValueError(r)
        if args.context:
            print(stem, path, n, route)
            for j in range(max(n-args.context-1,0),min(len(lines),n+args.context)):
                print(">" if j+1 == n else " ", j+1, lines[j])
        totals[mapping[route]] += 1
        seen.add(crate)
        url = f"https://docs.rs/crate/{crate}/{version}/source/src/{path}#{n}"
        report.append(f"| [{stem} {path} L{n}]({url}) | {mapping[route]} · {route} | {desc} |")
if seen != {r["crate"] for r in rows} or len(seen) != len((HERE / "archives.sha256").read_text().splitlines()):
    raise ValueError("sample and manifest disagree")
result = "\n".join(report) + "\n"
if args.write:
    (HERE / "observations.md").write_text(result)
elif result != (HERE / "observations.md").read_text():
    raise ValueError("stale report")
print(len(seen), "crates,", files, "Rust files,", leads, "candidate lines,", len(rows), "selected sites")
print(dict(sorted(totals.items())))

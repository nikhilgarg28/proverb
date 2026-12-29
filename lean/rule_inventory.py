"""Inventory of the written spec and its coverage in the shared Lean fragment."""
import csv
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
TABLE = HERE / "Reference" / "rule-status.tsv"
MARKER = re.compile(r"r\[([\w.-]+)\]")
STATUSES = {"covered", "partly", "applies, not modelled", "outside the fragment", "not a checking rule"}


def spec_rules():
    rules = {}
    for path in sorted((HERE.parent / "spec").rglob("*.md")):
        lines = path.read_text().splitlines()
        in_fence = False
        for i, line in enumerate(lines):
            if line.startswith("```"):
                in_fence = not in_fence
            if in_fence or not (m := MARKER.fullmatch(line)):
                continue
            rule = m[1]
            if rule in rules:
                raise ValueError(f"duplicate spec rule {rule}")
            end = next((j for j in range(i + 1, len(lines))
                        if MARKER.fullmatch(lines[j]) or lines[j].startswith("# ")
                        or lines[j].startswith("## ")), len(lines))
            rules[rule] = (path, "\n".join(lines[i + 1:end]).strip())
    return rules


def inventory():
    with TABLE.open(newline="") as file:
        rows = list(csv.DictReader(file, delimiter="\t"))
    index = {row["rule"]: row for row in rows}
    if len(index) != len(rows):
        raise ValueError("duplicate rule in the status table")
    invalid = [rule for rule, row in index.items() if row["status"] not in STATUSES]
    if invalid:
        raise ValueError(f"invalid rule statuses: {', '.join(invalid)}")
    return index


def check():
    spec = spec_rules()
    table = inventory()
    missing = spec.keys() - table.keys()
    # Owner-approved rule whose text is in companion design PR #951.
    # Keep the row required on both sides of that PR's merge.
    pending = {"values.moved"}
    missing |= pending - table.keys()
    obsolete = table.keys() - spec.keys() - pending
    if missing or obsolete:
        raise ValueError(f"rule inventory mismatch, missing {sorted(missing)}, obsolete {sorted(obsolete)}")
    return len(table)


if __name__ == "__main__":
    try:
        print(f"Checked {check()} spec rule statuses")
    except ValueError as error:
        sys.exit(str(error))

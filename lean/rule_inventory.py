"""Inventory of the written spec and its coverage in the shared Lean fragment."""
import argparse
import csv
import hashlib
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
TABLE = HERE / "Reference" / "rule-status.tsv"
REVISIONS = HERE / "Reference" / "rule-revisions.tsv"
# Approved text from companion design PRs #951 and #1043. Require its
# model binding now and compare the text once each design has merged.
PENDING = {"values.moved", "ops.pat.let-place"}
# Retired in companion design PR #951.
RETIRED = {"elab.join.value"}
MARKER = re.compile(r"r\[([\w.-]+)\]")
STATUSES = {"covered", "partly", "applies, not modelled", "outside the fragment", "not a checking rule"}


def spec_rules(directory=HERE.parent / "spec"):
    rules = {}
    for path in sorted(directory.rglob("*.md")):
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
    missing = spec.keys() - table.keys() - RETIRED
    missing |= PENDING - table.keys()
    obsolete = table.keys() - spec.keys() - PENDING
    if missing or obsolete:
        raise ValueError(
            f"rule inventory mismatch, missing {sorted(missing)}, obsolete {sorted(obsolete)}. "
            "Add a row to lean/Reference/rule-status.tsv for each new rule with its coverage "
            "status. For a modelled rule, record the Lean definition and use --refresh RULE."
        )
    check_revisions(spec, table)
    return len(table)


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def modelled(table):
    return {rule: row["lean"] for rule, row in table.items()
            if row["status"] in {"partly", "covered"}}


def revisions():
    with REVISIONS.open(newline="") as file:
        rows = list(csv.DictReader(file, delimiter="\t"))
    by_rule = {row["rule"]: (row["english_sha256"], row["lean"]) for row in rows}
    if len(by_rule) != len(rows):
        raise ValueError("duplicate rule revision")
    return by_rule


def check_revisions(spec, table):
    recorded = revisions()
    live = modelled(table)
    problems = []
    for rule in sorted(live.keys() | recorded.keys()):
        definitions = live.get(rule)
        revision = recorded.get(rule)
        if not definitions or not revision:
            problems.append(f"{rule}: missing rule definition or recorded revision")
        elif definitions != revision[1]:
            problems.append(f"{rule}: linked Lean definition list changed")
        elif rule in spec and digest(spec[rule][1]) != revision[0]:
            path = spec[rule][0].relative_to(HERE.parent)
            problems.append(f"{rule}: English changed in {path}; review {definitions}")
    if problems:
        raise ValueError("Rule revisions need review:\n" + "\n".join(problems))


def refresh(rules, spec_directory):
    spec = spec_rules(spec_directory)
    live = modelled(inventory())
    recorded = revisions()
    for rule in rules:
        if rule not in spec or not live.get(rule):
            raise ValueError(f"{rule}: needs English text and a linked model definition")
        recorded[rule] = digest(spec[rule][1]), live[rule]
    with REVISIONS.open("w", newline="") as file:
        writer = csv.writer(file, delimiter="\t", lineterminator="\n")
        writer.writerow(["rule", "english_sha256", "lean"])
        writer.writerows((rule, *revision) for rule, revision in sorted(recorded.items()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refresh", nargs="+", metavar="RULE",
                        help="record the English revision after reviewing the linked definition")
    parser.add_argument("--spec", type=Path, default=HERE.parent / "spec",
                        help="spec directory for refreshing an approved companion rule")
    args = parser.parse_args()
    try:
        if args.refresh:
            refresh(args.refresh, args.spec)
        else:
            print(f"Checked {check()} spec rule statuses and linked English revisions")
    except ValueError as error:
        sys.exit(str(error))

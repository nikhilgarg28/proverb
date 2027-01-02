"""Inventory of the written spec and its coverage in the shared Lean fragment."""
import argparse
import csv
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
TABLE = HERE / "Reference" / "rule-status.tsv"
REVISIONS = HERE / "Reference" / "rule-revisions.tsv"
# Decided rules whose build has yet to update the shared model.
UNBUILT = HERE / "Reference" / "rule-unbuilt.tsv"
# Approved text from companion design PRs #951 and #1043. Require its
# model binding now and compare the text once each design has merged.
PENDING = {"values.moved", "ops.pat.let-place"}
# Retired in companion design PR #951.
RETIRED = {"elab.join.value"}
MARKER = re.compile(r"r\[([\w.-]+)\]")
STATUSES = {"covered", "partly", "applies, not modelled", "outside the fragment", "not a checking rule"}


def spec_rules(directory=HERE.parent / "spec"):
    return rules_in((path, path.read_text()) for path in sorted(directory.rglob("*.md")))


def rules_in(chapters):
    rules = {}
    for path, text in chapters:
        lines = text.splitlines()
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


def read_table(text, name):
    rows = list(csv.DictReader(text.splitlines(), delimiter="\t"))
    index = {row["rule"]: {key: value or "" for key, value in row.items()} for row in rows}
    if len(index) != len(rows):
        raise ValueError(f"duplicate rule in {name}")
    return index


def inventory():
    index = read_table(TABLE.read_text(), TABLE.name)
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
    unbuilt = read_table(UNBUILT.read_text(), UNBUILT.name)
    if unknown := unbuilt.keys() - spec.keys():
        raise ValueError(f"{UNBUILT.name} names rules that the spec doesn't have: {sorted(unknown)}")
    if invalid := [rule for rule, row in unbuilt.items() if not re.fullmatch(r"\d{4}", row["rfc"])]:
        raise ValueError(f"{UNBUILT.name} needs a four-digit RFC number for {invalid}")
    check_revisions(spec, table, unbuilt)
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


def check_revisions(spec, table, unbuilt=()):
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
        elif rule in spec and rule not in unbuilt and digest(spec[rule][1]) != revision[0]:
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


def table_rules(rfc, *headings):
    """The rules in the first column of the named tables of an RFC."""
    rules, inside = set(), False
    for line in rfc.splitlines():
        if line.startswith("## "):
            inside = line[3:].strip() in headings
        elif inside and line.startswith("|"):
            rules.update(re.findall(r"`([\w.-]+)`", line.split("|")[1]))
    return rules


def named_rfcs(subjects, title, body):
    """The RFCs that a build says it builds: in a commit's subject, in the
    pull request's title or under "What authorizes it"."""
    authority = re.search(r"^## What authorizes it$(.*?)(?=^## |\Z)",
                          body.replace("\r", ""), re.M | re.S)
    text = "\n".join([*subjects, title, authority[1] if authority else ""])
    groups = re.findall(r"\bRFCs? ((?:\d{4}(?:, and |, | and )?)+)", text)
    return {number for group in groups for number in re.findall(r"\d{4}", group)}


def branch_problems(old_spec, spec, old_table, table, old_unbuilt, unbuilt, reworded, builds, built):
    """What a branch leaves undone for the rules that it adds, changes or
    builds. `builds` says whether it changes the compiler or the model, and
    `built` holds the RFCs that it names."""
    problems = []
    for rule in sorted(spec.keys() & table.keys()):
        row, old_row = table[rule], old_table.get(rule)
        changed = (rule not in old_spec or old_spec[rule][1] != spec[rule][1]) and rule not in reworded
        new_status = old_row is None or old_row["status"] != row["status"]
        finished = rule in old_unbuilt and rule not in unbuilt
        if row["status"] == "applies, not modelled" and (new_status or finished or changed and rule not in unbuilt):
            problems.append(f"{rule}: applies to the shared model, so the model must cover it")
        elif (row["status"] == "outside the fragment" and not row["note"] and rule not in unbuilt
              and (changed or finished or old_row is not None and new_status)):
            problems.append(f"{rule}: its note must say what the shared model lacks for it")
        elif row["lean"] and changed and not builds and rule not in unbuilt:
            problems.append(f"{rule}: its meaning changes and the model doesn't, so {UNBUILT.name} must list it")
    # A step of a longer build answers for the rules that it finishes or
    # advances. The others stay if their row already says what remains.
    advanced = {row["rfc"] for rule, row in old_unbuilt.items() if unbuilt.get(rule) != row}
    for rule, row in sorted(unbuilt.items()):
        if (builds and row["rfc"] in built and old_unbuilt.get(rule) == row
                and not (row["left"] and row["rfc"] in advanced)):
            problems.append(f"{rule}: this branch builds RFC {row['rfc']} and leaves its row in "
                            f"{UNBUILT.name} as it was")
    return problems


def check_branch(base):
    def git(*args):
        return subprocess.check_output(["git", "-C", str(HERE.parent), *args], text=True)

    def at_base(path):
        listed = git("ls-tree", "--name-only", fork, "--", path)
        return git("show", f"{fork}:{path}") if listed else "rule\n"

    def table_at_base(path):
        return read_table(at_base(path.relative_to(HERE.parent).as_posix()), path.name)

    fork = git("merge-base", base, "HEAD").strip()
    paths = git("diff", "--no-renames", "--name-only", fork, "HEAD").splitlines()
    if not paths:
        return
    chapters = [p for p in git("ls-tree", "-r", "--name-only", fork, "--", "spec").splitlines()
                if p.endswith(".md")]
    rfcs = [HERE.parent / p for p in paths if re.fullmatch(r"design/rfcs/\d{4}-.*\.md", p)]
    reworded = {rule for rfc in rfcs if rfc.exists()
                for rule in table_rules(rfc.read_text(), "Reworded rules", "Renamed rules")}
    builds = any(p.startswith(("compiler/crates/", "lean/Proverb", "lean/Reference/"))
                 and not p.endswith(".tsv") for p in paths)
    subjects = git("log", "--no-merges", "--format=%s", f"{fork}..HEAD").splitlines()
    built = named_rfcs(subjects, os.environ.get("PR_TITLE", ""), os.environ.get("PR_BODY", ""))
    problems = branch_problems(
        rules_in((p, git("show", f"{fork}:{p}")) for p in chapters), spec_rules(),
        table_at_base(TABLE), inventory(),
        table_at_base(UNBUILT), read_table(UNBUILT.read_text(), UNBUILT.name),
        reworded, builds, built)
    if problems:
        raise ValueError(
            "The shared Lean model must keep up with these rules:\n" + "\n".join(problems)
            + "\n\nA design adds a row to lean/Reference/rule-unbuilt.tsv for each rule that it adds or "
            "changes. The build removes the row and updates the model and rule-status.tsv. A build "
            "of a part says in the row's `left` column what remains. See \"The shared model keeps up\" "
            "in AGENTS.md.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refresh", nargs="+", metavar="RULE",
                        help="record the English revision after reviewing the linked definition")
    parser.add_argument("--spec", type=Path, default=HERE.parent / "spec",
                        help="spec directory for refreshing an approved companion rule")
    parser.add_argument("--base", help="also check the rules this branch adds, changes or builds "
                                       "since it left BASE, such as origin/main")
    args = parser.parse_args()
    try:
        if args.refresh:
            refresh(args.refresh, args.spec)
        else:
            print(f"Checked {check()} spec rule statuses and linked English revisions")
            if args.base:
                check_branch(args.base)
                print(f"Checked the rules that this branch adds, changes or builds since {args.base}")
    except ValueError as error:
        sys.exit(str(error))

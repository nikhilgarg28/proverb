"""Read the original Git trees. Write migration tables next to this script.

Requires Git with merge-tree --merge-base and Python 3.10+. No checkout, branch,
index or original object database is modified. Conflicts are path counts.
"""

import argparse
import collections
import csv
import io
import json
import os
import re
import subprocess
import tarfile
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
WEB = "https://github.com/nikhilgarg28/proverb"
BASE = "6537054edd02f3ee24aafc2a2aa07c27743e68f9"
DESIGN = "b574b497931780c343f7345f14dfb5bc84256772"
EXPR = "5f4c3db9c87f4f6757aa156d54e4463175c2be78"
DERIVE = "49e373121f2e33064af9b8302b80a4d8b38abcb1"
SOURCE = "f73299627e1dd186bb6445e0320c709fde376fc0"
PROPOSAL = "b92d2083be37f95af0916542b566bf5ca10ca249"

# Milestone at which the whole rule is reviewed. Many rules need earlier slices.
GROUPS = {
    "03": "fn.no-macro template template.leave use.expansion",
    "04": "fn.code",
    "05": "value.name value.code use.params use.variadic use.options use.const error",
    "06": "value.any value.var value.array template.fill template.scope",
    "07": "fn.tier error.atomic collision",
    "08": "value.impl value.type template.opaque derive require require.bounds",
    "09": "value.generated value.trait template.splice template.fragment use.call derive.generated attr",
    "10": "value.decl value.identity use.attribute use.function",
    "11": "model.derived template.proof",
    "12": "fn",
}
OWNER = {
    "macro." + name: num for num, parts in GROUPS.items() for name in parts.split()
}
OWNER.update({"gen.derive": "13", "gen.derive.impl": "13"})
# Donor groups are reading/extraction guides. Never apply the old stack wholesale.
DONORS = {
    "03": "6df4cd869 42307aa53 fdecf4516 f1a2f605b 2e656faf1 f6a75a7ac c432337bb 10e8193a2 901f4be7a be1ef4982 749099f84 f4eee8f2b ff009ee04",
    "04": "823643e8d 7ab5f24ad 7d55f487f d100c498c 28b28e92e e36e79251 2dd111bd3 ce595c9f4 5f4c3db9c",
    "05": "94d42cda1 4fef9c901 dff22ba5f a8b9878e7 36dabae5a b7259c215 1e580ca01 aef22c518",
    "06": "18606efdc 4294a41c1 50a5deec1 8e1c1b5a9",
    "07": "dbbe55cb1 14ca51bdf 164ea08fb 8979794c6 221fe4803 7f5820951 6fcd77e56 4bb5b355d b8867cf8a a20644f18",
    "08": "046bc8cb5 08a7e57b1 f016785ce 65f2288b6 49e373121",
    "reconcile": "977126085 1c1988945 b13c5320e 61bb352fc 7c7a0526c 7aecc93bd acf5afb3c 41d7ded12 f606b145e 6d76a0e27 fb3c2216d",
    "regenerate": "299c54e24 fd387c518",
}
BY_HASH = {sha: group for group, hashes in DONORS.items() for sha in hashes.split()}


def write(name, fields, rows):
    with (ROOT / name).open("w", newline="") as file:
        w = csv.writer(file)
        w.writerow(fields.split())
        w.writerows(rows)


def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


# Keep the PR donor pinned separately from the active draft.
DRAFT = "7e50518b378fed7443207d29bb3024ae92d6abf7"
DRAFT_ROOT = "../scratch/macro-design/"


def cases():
    path = "spec/21-macros.md"
    rules = {
        line[2:-1]: i
        for i, line in enumerate(git("show", DRAFT + ":" + path).splitlines(), 1)
        if line.startswith("r[")
    }
    assert set(rules) == {r for r in OWNER if r.startswith("macro.")}
    data = subprocess.check_output(["git", "archive", DRAFT, "litmus-packages/macros"])
    linked = collections.defaultdict(lambda: [0, 0])
    rows = []
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        for f in archive:
            if not f.name.endswith(".json"):
                continue
            case = json.load(archive.extractfile(f))
            name, result, _ = Path(f.name).name.rsplit(".", 2)
            for r in case["spec"]:
                linked[r][int(result == "reject")] += 1
            flags = []
            files = "\n".join(case["files"].values())
            if "unparsed" in case:
                flags.append("paper")
            if re.search(r"\{\s*\.\.\s*\}", files):
                flags.append("check-placeholder")
            if "#[model(" in files:
                flags.append("model-spelling")
            if ".source" in files:
                flags.append("source-observable")
            if "derive impl" in files:
                flags.append("legacy-form")
            if "size_of" in files:
                flags.append("const-review")
            rows.append(
                (
                    name,
                    result,
                    ",".join(case["spec"]),
                    ",".join(sorted({OWNER[r] for r in case["spec"]})),
                    ",".join(flags),
                    case["question"],
                    DRAFT_ROOT + f.name,
                )
            )
    write(
        "examples.csv",
        "name expected cited_rules review_milestones flags question source",
        sorted(rows),
    )
    write(
        "rules.csv",
        "rule review_milestone linked_accepts linked_rejects proposed_text",
        [
            (r, OWNER[r], *linked[r], f"{DRAFT_ROOT}{path}#L{line}")
            for r, line in rules.items()
        ],
    )
    print(
        len(rules),
        "rules,",
        len(rows),
        "examples",
        dict(collections.Counter(r[1] for r in rows)),
    )
    print(
        "flags",
        dict(collections.Counter(v for r in rows for v in r[4].split(",") if v)),
    )
    print("missing a polarity", [(r, linked[r]) for r in rules if 0 in linked[r]])


def commits():
    contributions = []
    for ref, base, num in [
        (DESIGN, PROPOSAL, 167),
        (EXPR, SOURCE, 174),
        (DERIVE, EXPR, 207),
    ]:
        for entry in git(
            "log", "--reverse", "--first-parent", "--format=%H%x09%s", base + ".." + ref
        ).splitlines():
            sha, sub = entry.split("\t", 1)
            group = "01" if num == 167 else BY_HASH[sha[:9]]
            contributions.append((num, sha, group, sub, WEB + "/commit/" + sha))
    write("first-parent.csv", "pr commit read_for subject link", contributions)
    print("first parent counts", dict(collections.Counter(r[0] for r in contributions)))
    assert set(BY_HASH) == {r[1][:9] for r in contributions if r[0] != 167}
    paths = git("ls-tree", "-r", "--name-only", DERIVE, "compiler/crates").splitlines()
    tests = [
        p
        for p in paths
        if "/tests/" in p and ("macro" in p or "declaration-templates" in p)
    ]
    write(
        "test-donors.csv",
        "path link",
        [(p, WEB + "/blob/" + DERIVE + "/" + p) for p in tests],
    )
    print(
        "test path matches",
        len(tests),
        "of which",
        sum("/source-runs/macro-" in p for p in tests),
        "source runs",
    )


def conflicts(main):
    # Each row is independent. Composite uses the build stack's explicit
    # original base to keep pre-existing branch history out of the delta.
    obj = Path(git("rev-parse", "--git-path", "objects")).resolve()
    rows = []
    for label, base, head in [
        ("167", PROPOSAL, DESIGN),
        ("174", SOURCE, EXPR),
        ("207", EXPR, DERIVE),
        ("174+207", SOURCE, DERIVE),
    ]:
        assert git("merge-base", base, head) == base
        with tempfile.TemporaryDirectory() as d:
            env = dict(
                os.environ,
                GIT_OBJECT_DIRECTORY=d,
                GIT_ALTERNATE_OBJECT_DIRECTORIES=str(obj),
            )
            run = subprocess.run(
                [
                    "git",
                    "merge-tree",
                    "--write-tree",
                    "--no-messages",
                    "--name-only",
                    "--merge-base=" + base,
                    main,
                    head,
                ],
                text=True,
                capture_output=True,
                env=env,
                check=False,
            )
            if run.returncode not in (0, 1):
                raise RuntimeError(run.stderr)
            parts = run.stdout.strip().splitlines()
            assert re.fullmatch("[a-f0-9]{40}", parts[0])
            bad = set(filter(bool, parts[1:]))
            assert bool(bad) == bool(run.returncode)
        changes = {
            s.split("\t")[-1]: s.split("\t")[0]
            for s in git("diff", "--name-status", base, head).splitlines()
        }
        print(label, len(changes), "changed paths", len(bad), "conflict paths")
        for p in sorted(set(changes) | bad):
            rows.append(
                (label, changes.get(p, "-"), int(p in bad), p, main, base, head)
            )
    write(
        "merge-paths.csv", "stack status conflict path main historical_base head", rows
    )


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("checkout", type=Path)
    ap.add_argument("--main", default=BASE)
    ap.add_argument("--cases-only", action="store_true")
    args = ap.parse_args()
    os.chdir(args.checkout)
    main = git("rev-parse", "--verify", args.main + "^{commit}")
    print("main", main)
    cases()
    if not args.cases_only:
        commits()
        conflicts(main)

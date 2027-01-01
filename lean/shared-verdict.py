"""Fast shared-model verdicts over compiler syntax trees and their coverage."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import time

from rule_inventory import inventory


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PHASES = ("typing", "typing-valid", "source", "lower", "core")
COMPILER_BOUNDARY = {
    "typing": "typecheck",
    "typing-valid": "typecheck",
    "source": "elaboration before Core",
    "lower": "elaboration before Core",
    "core": "elab",
}


def compiler_verdict(proverb, command, env, name):
    try:
        result = subprocess.run([proverb, command, "--json", str(ROOT / name)],
                                cwd=ROOT, env=env, capture_output=True, text=True, timeout=30)
    except subprocess.TimeoutExpired:
        return {"verdict": "unavailable", "detail": ["compiler timed out"]}
    if not result.returncode:
        return {"verdict": "accept", "detail": []}
    errors = []
    for line in (result.stdout + "\n" + result.stderr).splitlines():
        try:
            entry = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(entry, dict) and entry.get("code") and entry.get("severity", "error") == "error":
            errors.append(entry["code"])
    codes = sorted(set(errors))
    if not codes or any(c.startswith("P09") for c in codes):
        detail = codes or (result.stdout + result.stderr).splitlines()[:1]
        return {"verdict": "unavailable", "detail": detail}
    return {"verdict": "reject", "detail": codes}


def compare(cases, proverb, xtask, phase, work, jobs):
    command = COMPILER_BOUNDARY[phase]
    env = os.environ.copy()
    # Compiler workers can outlive a driver invocation, so the script
    # targets use a persistent cache outside the temporary export directory.
    env.setdefault("XDG_CACHE_HOME", str(HERE / ".lake" / "shared-verdict-cache"))
    # Each corpus file is a separate scratch workspace. Release its
    # compiler process after the verdict so memory scales with --jobs.
    env["PROVERB_DAEMON_IDLE"] = "0"
    readable = [case for case in cases if case["verdict"] != "unsupported"]

    rust_lowered = {}
    if phase in ("source", "lower"):
        names = work / "readable.json"
        lowered = work / "lowered.json"
        names.write_text(json.dumps([case["name"] for case in readable]))
        subprocess.run([xtask, "shared-lower", names, lowered], cwd=ROOT, env=env, check=True)
        rust_lowered = json.loads(lowered.read_text())

    def check(case):
        observed = rust_lowered.get(case["name"])
        if observed is None:
            observed = compiler_verdict(proverb, command, env, case["name"])
        case["compiler"] = observed
        expected = case["verdict"]
        if observed["verdict"] == "unavailable":
            verdict = "unavailable"
        elif expected not in ("accept", "reject"):
            verdict = expected
        elif expected == observed["verdict"]:
            verdict = "agree"
        else:
            verdict = "differ"
        case["comparison"] = verdict

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(check, readable))


def coverage(cases, declared_checks):
    checks = defaultdict(lambda: {"pass": set(), "fail": set(), "fail_exactly_here": set()})
    check_keys = {tuple(key) for key in declared_checks}
    for key in check_keys:
        checks[key]
    rules = defaultdict(set)
    for case in cases:
        name = case["name"]
        for rule in case.get("rules", []):
            rules[rule].add(name)
        observed = case.get("checks", [])
        failures = [check for check in observed if not check["passed"]]
        for check in observed:
            key = (check["rule"], check["part"])
            if key not in check_keys:
                raise ValueError(f"Undeclared check {key[0]} / {key[1]}")
            rules[check["rule"]].add(name)
            checks[key]["pass" if check["passed"] else "fail"].add(name)
            if (not check["passed"] and len(failures) == 1 and case["verdict"] == "reject"
                    and case["detail"] == [check["rule"]]):
                checks[key]["fail_exactly_here"].add(name)
    return {
        "rules": {rule: sorted(rules[rule]) for rule, row in inventory().items()
                  if rules[rule] or row["status"] in ("covered", "partly")},
        "checks": [{"rule": rule, "part": part, **{k: sorted(v) for k, v in outcomes.items()}}
                   for (rule, part), outcomes in sorted(checks.items())],
        "untested_checks": [{"rule": rule, "part": part}
                            for (rule, part), outcomes in sorted(checks.items())
                            if not outcomes["fail_exactly_here"]],
    }


def changed(previous, current):
    def index(report):
        return {c["name"]: (c["verdict"], c["detail"]) for c in report["cases"]}

    before = index(previous)
    after = index(current)
    for name in sorted(before.keys() | after.keys()):
        if before.get(name) != after.get(name):
            yield {"name": name, "before": before.get(name), "after": after.get(name)}


def check_recorded(cases, path):
    """Compare the complete case set, including named gaps and rejection rules."""
    expected = {}
    for line in path.read_text().splitlines():
        name, verdict, *detail = line.split("\t")
        if name in expected:
            raise ValueError(f"duplicate case in {path}: {name}")
        expected[name] = (verdict, detail)
    actual = {Path(c["name"]).name: (c["verdict"], c["detail"]) for c in cases}
    if not expected or len(actual) != len(cases):
        raise ValueError("expected a nonempty manifest and unique case names")
    different = [name for name in sorted(expected.keys() | actual.keys())
                 if expected.get(name) != actual.get(name)]
    for name in different:
        print(f"{name}: expected {expected.get(name)}, got {actual.get(name)}")
    print(f"{len(actual)} cases checked against {path}, {len(different)} differences")
    return bool(different)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=PHASES, nargs="?", default="core")
    parser.add_argument("--xtask", type=Path, default=ROOT / "compiler/target/debug/xtask")
    parser.add_argument("--proverb", type=Path, help="compare every readable case with this compiler")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--fixtures", action="store_true", help="read the shared-model fixtures instead")
    parser.add_argument("--only", help="substring of the case path")
    parser.add_argument("--out", type=Path, help="write verdicts and rule/check coverage to JSON")
    parser.add_argument("--expect", type=Path, help="compare case names, verdicts and details with a TSV")
    parser.add_argument("--baseline", type=Path, help="print verdict changes since an earlier JSON report")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    start = time.monotonic()
    with TemporaryDirectory(prefix="shared-verdict-") as directory:
        work = Path(directory)
        trees = work / "trees.json"
        output = work / "cases.json"
        export = [args.xtask.resolve(), "shared-input", trees]
        if args.only is not None:
            export += ["--only", args.only]
        if args.fixtures:
            export.append("--fixtures")
        subprocess.run(export, cwd=ROOT, check=True)
        subprocess.run(["lake", "build", "Reference.FinishGenerated"], cwd=HERE, check=True)
        subprocess.run(["lake", "env", "lean", "--run", "FinishVerdictMain.lean",
                        args.phase, trees, output], cwd=HERE, check=True)
        evaluated = json.loads(output.read_text())
        cases = evaluated["cases"]
        fast = time.monotonic() - start
        if args.proverb:
            compare(cases, args.proverb.resolve(), args.xtask.resolve(), args.phase, work, args.jobs)

    report = {"phase": args.phase, "cases": cases, **coverage(cases, evaluated["checkParts"])}
    print(f"{len(cases)} cases through {args.phase} in {fast:.2f}s")
    if args.phase == "core":
        print("Core uses the unproved executable checker with the fragment logic.")
    print(dict(sorted(Counter(c["verdict"] for c in cases).items())))
    reasons = Counter(d for c in cases if c["verdict"] == "unsupported" for d in c["detail"])
    for reason, count in reasons.most_common():
        print(f"  {count:4} not modelled yet   {reason}")
    print(f"{len(report['untested_checks'])} declared checks lack an isolated failure")
    if args.proverb:
        boundary = COMPILER_BOUNDARY[args.phase]
        report["compiler_boundary"] = boundary
        if args.phase == "source":
            print("The compiler performs source checks during elaboration, so this boundary includes lowering.")
        if args.phase == "lower":
            print("The compiler lowers with holes. The Lean lowering verdict includes hole filling.")
        print(f"Compiler {boundary} comparison in {time.monotonic() - start - fast:.2f}s")
        print(dict(sorted(Counter(c["comparison"] for c in cases if "comparison" in c).items())))
    if args.baseline:
        previous = json.loads(args.baseline.read_text())
        if previous["phase"] != args.phase:
            parser.error("baseline phase differs from the current phase")
        report["changed"] = list(changed(previous, report))
        for case in report["changed"]:
            print(f"  {case['name']}  {case['before']} -> {case['after']}")
        print(f"{len(report['changed'])} verdicts changed")
    if args.out:
        args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    if args.expect and check_recorded(cases, args.expect):
        return True
    return any(c["verdict"] in ("model-error", "silent", "conflict") for c in cases)


if __name__ == "__main__":
    raise SystemExit(main())

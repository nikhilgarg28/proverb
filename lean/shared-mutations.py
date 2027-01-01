"""Run the shared verdict corpus against one deliberately changed check at a time."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
MODULES = ("RuleSite", "Finish", "FinishSource", "FinishLower", "FinishLogic", "FinishImport", "FinishGenerated")
COMPARISON = {"≤": "<", "<": "≤", "≥": ">", ">": "≥", "==": "!=", "!=": "==",
              "=": "≠", "≠": "=", "∈": "∉", "∉": "∈"}
# Changes in helpers that directly supply a rule's premise.
HELPERS = {
    "fits": "types.literal.range",
    "validType": "types.primitive",
    "uniqueNames": "mod.names.collision",
    "finiteRecord": "types.decl.finite",
    "counter": "elab.hole",
    "Goal.holds": "elab.hole",
}
TOKEN = re.compile(
    r'"(?:[^"\\]|\\.)*"|--[^\n]*|:=|=>|<-|←|->|\|>|<\||<\$>|<\*>|\*>|<\*|<;>|>>=|>>|'
    r'>=|<=|==|!=|[=≠≤≥<>∈∉]'
)
DECL = re.compile(r"(?m)^(?:def|partial def|theorem|structure|inductive|abbrev|private def) (\S+)")
RULE_ID = re.compile(r'(?m)^  id := "([^"]+)"$')


@dataclass(frozen=True)
class Edit:
    rule: str
    module: str
    start: int
    old: str
    new: str
    label: str
    part: str = ""


def command(args, cwd=HERE, env=None):
    result = subprocess.run(args, cwd=cwd, env=env, text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError((result.stdout + result.stderr).strip())
    return result.stdout


def comparisons(sources):
    for module in ("Finish", "FinishSource", "FinishLower"):
        source = sources[module]
        declarations = list(DECL.finditer(source))
        for i, decl in enumerate(declarations):
            end = declarations[i + 1].start() if i + 1 < len(declarations) else len(source)
            body_from = source.index("\n", decl.start()) + 1
            body = source[body_from:end]
            if rule := RULE_ID.search(body):
                rule = rule[1]
            else:
                rule = HELPERS.get(decl[1])
            if rule is None:
                continue
            for tok in TOKEN.finditer(body):
                old = tok[0]
                if old not in COMPARISON:
                    continue
                start = body_from + tok.start()
                line = source.count("\n", 0, start) + 1
                column = start - source.rfind("\n", 0, start)
                yield Edit(rule, module, start, old, COMPARISON[old],
                           f"{module}:{line}:{column} {decl[1]} {old} to {COMPARISON[old]}")

            if decl[1] == "fits":
                old = "-(2 ^ (w-1))"
                start = source.index(old, body_from, end)
                yield Edit(rule, module, start, old, "-(2 ^ w)", "fits widened signed lower bound")


def forced_checks(source, parts):
    old = ".map fun r => (r.id,r.says input)"
    start = source.index(old)
    assert source.count(old) == 1
    for rule, part in sorted(parts):
        test = f"r.id == {json.dumps(rule)} && part == {json.dumps(part)}"
        new = (
            ".map fun r =>\n"
            "    let claims := r.says input\n"
            "    (r.id,{claims with checks := claims.checks.map fun (part,passed) =>\n"
            f"      (part,passed || ({test}))}})"
        )
        yield Edit(rule, "RuleSite", start, old, new, f"force {part} to pass", part)


def verdicts(lean, trees, output, phase, env=None):
    command([lean, "--run", "FinishVerdictMain.lean", phase, trees, output], env=env)
    return json.loads(output.read_text())


def by_name(outputs):
    return {c["name"]: (c["verdict"], c["detail"]) for o in outputs for c in o["cases"]}


def experiment(edit, sources, lean, base_env, work, trees, baseline, phase):
    with TemporaryDirectory(prefix="edit-", dir=work) as directory:
        root = Path(directory)
        refs = root / "Reference"
        refs.mkdir()
        affected = MODULES[MODULES.index(edit.module):]
        library = Path(base_env["LEAN_PATH"].split(os.pathsep)[0]) / "Reference"
        for entry in library.iterdir():
            if entry.name.split(".", 1)[0] not in affected:
                (refs / entry.name).symlink_to(entry)
        env = {**base_env, "LEAN_PATH": str(root) + os.pathsep + base_env["LEAN_PATH"]}
        try:
            for module in affected:
                source = sources[module]
                if module == edit.module:
                    stop = edit.start + len(edit.old)
                    assert source[edit.start:stop] == edit.old
                    source = source[:edit.start] + edit.new + source[stop:]
                path = refs / f"{module}.lean"
                path.write_text(source)
                command([lean, "-R", root, "-o", path.with_suffix(".olean"), path], env=env)
            after = by_name(verdicts(lean, t, root / "output.json", phase, env) for t in trees)
            hits = [{"case": n, "before": old, "after": after[n]}
                    for n, old in baseline.items() if old != after[n]]
            return {"outcome": "detected" if hits else "survived", "changed": hits}
        except RuntimeError as exc:
            return {"outcome": "invalid", "detail": str(exc)}


def generated(work):
    lean = command(["lake", "env", "which", "lean"]).strip()
    env = {**os.environ, "LEAN_PATH": command(["lake", "env", "printenv", "LEAN_PATH"]).strip()}
    sources = {m: (HERE / f"Reference/{m}.lean").read_text() for m in MODULES}
    remarks = (
        ("stale borrowed field", "FinishSource",
         "flow.setContent x updated", "flow.setContent x old", "core"),
        ("signed minimum", "Finish", "-(2 ^ (w-1)) ≤ v", "-(2 ^ (w-1)) < v", "core"),
        ("signed maximum", "Finish", "v < 2 ^ (w-1)", "v ≤ 2 ^ (w-1)", "core"),
        ("join", "FinishSource", "[valuesOpenJoin,valuesModesBare", "[valuesModesBare", "core"),
        ("call fact", "FinishLower", "name ∉ live ++ indexedNames p c", "name ∉ live", "experiment"),
        ("drop glue shadow", "Finish",
         "if p.world.glueSigs.any (fun (name,_) => (p.world.functions.lookup name).isSome) then",
         "if false then", "experiment"),
        ("drop receiver", "Finish", "  dropHeader p.header\n", "", "experiment"),
        ("by-value contract", "Finish",
         "  if (w.functions.lookup f).any (fun sig => !sig.finalEquals.isEmpty) then\n"
         '    .blocked (atType p "fn.contract.final") "by-value call gives outside fragment"\n'
         "  else\n    typeCall w p f [(.val,arg)]",
         "  typeCall w p f [(.val,arg)]", "experiment"),
    )
    baselines = {phase: by_name([json.loads((work / (phase + ".json")).read_text())])
                 for phase in ("core", "experiment")}

    def run(change):
        label, module, old, new, phase = change
        source = sources[module]
        assert source.count(old) == 1, label
        edit = Edit(label, module, source.index(old), old, new, label)
        result = experiment(edit, sources, lean, env, work, [work / "trees.json"], baselines[phase], phase)
        hits = result.pop("changed", [])
        if hits:
            first = hits[0]
            result.update(first=1 + int(first["case"].split("_")[1].split(".")[0]),
                          example=first, differences=len(hits))
        return label, result

    with ThreadPoolExecutor(max_workers=2) as pool:
        return dict(pool.map(run, remarks))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--xtask", type=Path, default=ROOT / "compiler/target/debug/xtask")
    parser.add_argument("--rule", action="append", help="select a rule ID or a prefix")
    parser.add_argument("--target", choices=("core", "typing", "typing-valid"), default="core",
                        help="compare ordinary runner verdicts or verdicts for typing candidates")
    parser.add_argument("--corpus", choices=("fixtures", "litmus", "both"), default="both")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    command(["lake", "build", "Reference.FinishGenerated"])
    lean = command(["lake", "env", "which", "lean"]).strip()
    env = {**os.environ, "LEAN_PATH": command(["lake", "env", "printenv", "LEAN_PATH"]).strip()}
    sources = {m: (HERE / f"Reference/{m}.lean").read_text() for m in MODULES}
    with TemporaryDirectory(prefix="shared-mutations-", dir=HERE / ".lake") as directory:
        work = Path(directory)
        trees = []
        for corpus in ("fixtures", "litmus"):
            if args.corpus not in (corpus, "both"):
                continue
            path = work / f"{corpus}.json"
            export = [args.xtask.resolve(), "shared-input", path]
            if corpus == "fixtures":
                export.append("--fixtures")
            command(export, cwd=ROOT)
            trees.append(path)
        outputs = [verdicts(lean, tree, work / "baseline.json", args.target, env) for tree in trees]
        baseline = by_name(outputs)
        parts = {tuple(p) for p in outputs[0]["checkParts"]}
        isolated, failures = set(), set()
        for output in outputs:
            for case in output["cases"]:
                failed = [c for c in case.get("checks", []) if not c["passed"]]
                failures.update((c["rule"], c["part"]) for c in failed)
                if len(failed) == 1 and case["verdict"] == "reject" and case["detail"] == [failed[0]["rule"]]:
                    isolated.add((failed[0]["rule"], failed[0]["part"]))
        edits = list(forced_checks(sources["RuleSite"], parts)) + list(comparisons(sources))
        if args.target != "core":
            edits = [e for e in edits if e.module in ("RuleSite", "Finish")]
        if args.rule:
            edits = [e for e in edits if any(e.rule.startswith(rule) for rule in args.rule)]
        edits.sort(key=lambda e: ((e.rule, e.part) in isolated, not e.part, e.rule, e.label))
        print(f"{len(edits)} edits over {len(baseline)} cases", flush=True)

        def run(edit):
            if edit.part and (edit.rule, edit.part) not in failures:
                # This edit changes only actual false results, so an
                # entirely clean trace cannot exercise it.
                result = {"outcome": "survived", "detail": "no case reaches a false check"}
            else:
                result = experiment(edit, sources, lean, env, work, trees, baseline, args.target)
            return {**asdict(edit), **result}

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            results = []
            for result in pool.map(run, edits):
                results.append(result)
                print(f"{result['outcome']:8} {result['rule']}  {result['label']}", flush=True)
        if args.out:
            args.out.write_text(json.dumps(results, indent=2) + "\n")
        print(dict(Counter(r["outcome"] for r in results)))
        return any(r["outcome"] == "invalid" for r in results)


if __name__ == "__main__":
    raise SystemExit(main())

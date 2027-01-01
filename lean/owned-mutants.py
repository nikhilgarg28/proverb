"""Deterministic, single-edit trials on compiler Core emitted by owned-runs."""
from collections import Counter, defaultdict
from pathlib import Path
import argparse
import json
import os
import random
import subprocess
import sys

HERE = Path(__file__).resolve().parent
COMPILER = HERE.parent / "compiler"


def nodes(value):
    if isinstance(value, list):
        for child in value:
            yield from nodes(child)
    if isinstance(value, dict):
        if len(value) == 1:
            key, item = next(iter(value.items()))
            if isinstance(item, dict):
                yield value, key, item
        for child in value.values():
            yield from nodes(child)


def action(node):
    for key in ("endE", "pack", "unpack", "clear"):
        if key in node:
            return key
    call = node.get("assign", {}).get("r", {}).get("call", {})
    if call.get("f", {}).get("callee", {}).get("fn", {}).get("g") == "$drop":
        return "drop"


def repeatable(value):
    # A move or an exclusive argument could invalidate the second RHS
    # before the checker gets to the assignment itself.
    if isinstance(value, dict):
        return not value.keys() & {"move", "mut", "muts"} and all(map(repeatable, value.values()))
    if isinstance(value, list):
        return all(map(repeatable, value))
    return True


def copy_and_drop(node, call, names):
    """Give the copy its own drop result so the original drop still checks."""
    value = call["args"][0]["val"]["o"]
    if "move" not in value:
        return None
    z, unit = names
    copy = {"use": {"o": {"copy": value["move"]}}}
    drop = {"call": dict(call, args=[{"val": {"o": {"move": {"p": {"loc": {"x": z}}}}}}])}
    rest = {"endE": {"x": z, "rest": dict(node)}}
    rest = {"endE": {"x": unit, "rest": rest}}
    for x, ty, rhs in [(unit, {"tuple": {"elems": []}}, drop), (z, call["f"]["types"][0], copy)]:
        rest = {"assign": {"p": {"loc": {"x": x}}, "r": rhs, "rest": rest}}
        rest = {"var": {"x": x, "ty": ty, "rest": rest}}
    return rest


def edits(program, name, body):
    sig = dict(program["fns"])[name]
    types = {x: t for x, (_, t) in sig["params"]}
    fields = {d["name"]: dict(d["fields"]) for d in program["structs"]}
    joins = []
    for _, key, row in nodes(body):
        if key == "var" and "ty" in row:
            types[row["x"]] = row["ty"]
        if key == "join":
            joins.append(row["j"])

    # Include parameters, case binders and other names outside var nodes.
    used = json.dumps([sig, body])
    suffix = 0
    while any(f'"{base}{suffix}"' in used for base in ("$z", "$zu")):
        suffix += 1
    names = (f"$z{suffix}", f"$zu{suffix}")
    flips = {"move": "copy", "copy": "move", "continue": "break", "break": "continue",
             "mut": "shr", "shr": "mut"}
    for node, key, row in nodes(body):
        if (kind := action(node)) and "rest" in row:
            rest = row["rest"]
            yield "delete " + kind, node, rest
            yield "duplicate " + kind, node, {key: dict(row, rest=dict(node))}
            if action(rest):
                other, fields2 = next(iter(rest.items()))
                first = {key: dict(row, rest=fields2["rest"])}
                yield "swap " + kind, node, {other: dict(fields2, rest=first)}
        if key == "assign":
            if kind == "drop":
                both = copy_and_drop(node, row["r"]["call"], names)
                if both is not None:
                    yield "copy and drop both", node, both
            elif repeatable(row["r"]):
                yield "assign twice", node, {"assign": dict(row, rest=dict(node))}
        if key in flips and ("p" in row or "l" in row):
            yield key, node, {flips[key]: row}
        if key == "loc" and row["x"] in types:
            for x, ty in types.items():
                if ty == types[row["x"]] and x != row["x"]:
                    yield "local", node, {"loc": {"x": x}}
        if key == "field" and "p" in row:
            root = row["p"].get("loc", {}).get("x")
            ty = types.get(root)
            if isinstance(ty, dict) and "named" in ty:
                for f in fields.get(ty["named"]["name"], {}):
                    if f != row["f"]:
                        yield "sibling", node, {"field": dict(row, f=f)}
        if key == "jump":
            for j in joins:
                if j != row["j"]:
                    yield "jump", node, {"jump": dict(row, j=j)}
        if key == "call":
            args = row["args"]
            places = [a[m]["p"] for a in args for m in ("mut", "shr") if m in a]
            for a in args:
                for mode in ("mut", "shr"):
                    if mode in a:
                        for p in places:
                            if p != a[mode]["p"]:
                                yield "overlap", a, {mode: {"p": p}}


def modules(work):
    for path in json.loads((work / "manifest.json").read_text()):
        raw = json.loads(Path(path).read_text())
        for name, _ in raw["program"]["bodies"]:
            if not name.endswith("::exercise"):
                continue
            prefix = name.removesuffix("exercise")
            def belongs(x):
                return (x["name"] if isinstance(x, dict) else x[0]).startswith(prefix)
            program = {k: [x for x in v if belongs(x)] if isinstance(v, list) else v
                       for k, v in raw["program"].items()}
            yield dict(raw, program=program)


def directed(program, name, body):
    # Reach faults that changing an existing operand alone seldom exercises.
    done = {"ret": {"o": {"const": {"c": "unit"}}, "gives": []}}
    yield "absurd", body, {"absurd": {"t": {"var": {"x": "$impossible"}}}}
    linear = {x["name"] for x in program["structs"] + program["enums"] if x.get("linear")}
    for x, (mode, ty) in dict(program["fns"])[name]["params"]:
        p = {"loc": {"x": x}}
        if mode == "val" and isinstance(ty, dict) and ty.get("named", {}).get("name") in linear:
            yield "abandon linear", body, done
        if mode == "shr":
            move = {"move": {"p": p}}
            yield "move shared", body, {"ret": {"o": move, "gives": []}}
            yield "clear shared", body, {"clear": {"p": p, "rest": done}}
            call = {"f": {"callee": {"fn": {"g": "$drop"}}, "types": [ty],
                          "indices": [], "evidence": []}, "args": [{"val": {"o": move}}],
                    "largs": [], "binds": [], "apart": []}
            assign = {"p": {"loc": {"x": "$unit"}}, "r": {"call": call}, "rest": done}
            yield "drop shared", body, {"var": {"x": "$unit", "ty": {"tuple": {"elems": []}},
                                                "rest": {"assign": assign}}}
    for node, key, row in nodes(body):
        if key == "case":
            yield "remove arms", node, {"case": dict(row, arms=[])}
        if action(node) == "drop":
            op = row["r"]["call"]["args"][0]["val"]["o"]["move"]
            read = {"ret": {"o": {"copy": op}, "gives": []}}
            yield "read dropped", node, {"assign": dict(row, rest=read)}
        if key == "clear" and "assign" in row["rest"]:
            assign = row["rest"]["assign"]
            clear = {"clear": dict(row, rest=assign["rest"])}
            yield "swap clear", node, {"assign": dict(assign, rest=clear)}


def generate(work, directory, seed, linear=False):
    rng = random.Random(seed)
    # Keep the old trial reproducible when these two categories are added.
    additional = random.Random(seed)
    cases = []
    extra = set()
    with (directory / "inputs.jsonl").open("w") as out:
        for raw in modules(work):
            program = raw["program"]
            caller = next(n for n, _ in program["bodies"] if n.endswith("::exercise"))
            entries = {r["f"]["callee"].get("fn", {}).get("g")
                       for _, k, r in nodes(dict(program["bodies"])[caller]) if k == "call"}

            def write(label, name):
                cases.append((label, name))
                print(json.dumps(raw, separators=(",", ":")), file=out)
            write("control", caller)
            options = defaultdict(list)
            for name, body in program["bodies"]:
                if name.endswith("::drop"):
                    continue
                for label, node, replacement in directed(program, name, body):
                    # Unused helpers may also drop their parameters.
                    if label == "read dropped" and name not in entries:
                        continue
                    if linear and label in ("abandon linear", "clear shared"):
                        if name in entries:
                            options[label].append((node, replacement, name))
                        continue
                    if label not in extra and (name != caller or label == "absurd"):
                        extra.add(label)
                        options[label].append((node, replacement, name))
                if name == caller:
                    continue
                for label, node, replacement in edits(program, name, body):
                    if replacement != node:
                        options[label].append((node, replacement, name))
            for label in sorted(options):
                choices = additional if label in ("copy and drop both", "assign twice") else rng
                node, replacement, name = options[label][0] if label in extra else choices.choice(options[label])
                old = node.copy()
                node.clear()
                node.update(replacement)
                write(label, name)
                node.clear()
                node.update(old)
    return cases


def check_sample(args, d, cases):
    # Replay the full proof library once for a fixed sample of changed bodies.
    indices = list(range(len(cases)))
    random.Random(args.seed).shuffle(indices)
    sample = {}
    for i in indices:
        label = cases[i][0]
        sample.setdefault(label, i)
    rows = []
    with (d / "inputs.jsonl").open() as inputs:
        for i, line in enumerate(inputs):
            if i in sample.values():
                rows.append(dict(fixture=str(i), name=cases[i][1], program=json.loads(line)["program"]))
    selected = d / "selected.json"
    selected.write_text(json.dumps(rows))
    library = d / "library.json"
    subprocess.run([args.cargo, "xtask", "shared-library", library], cwd=COMPILER, check=True)
    subprocess.run([args.lake, "build", "Proverb.ProofLibrary"], cwd=HERE, check=True)
    report = d / "kernel.json"
    subprocess.run([args.lake, "env", "lean", "--run", "SharedCompilerBodiesMain.lean",
                    library, library.with_suffix(".terms"), library.with_suffix(".proof.json"),
                    selected, report], cwd=HERE, check=True)
    return {int(row["fixture"]): row for row in json.loads(report.read_text())}


def summarize(d, cases, sample):
    rules = (d / "rules.txt").read_text().splitlines()
    outcomes = (d / "outcomes.txt").read_text().splitlines()
    if len(rules) != len(cases) or len(outcomes) != len(cases):
        raise RuntimeError("incomplete checker or machine results")
    counts = defaultdict(Counter)
    by_edit = defaultdict(Counter)
    for i, ((label, name), rule, outcome) in enumerate(zip(cases, rules, outcomes)):
        caller, result = outcome.split(" ", 1)
        if caller.rsplit("::", 1)[0] != name.rsplit("::", 1)[0]:
            raise RuntimeError(f"incorrect caller for {name}")
        if label == "control":
            if (rule, result) != ("accept", "clean"):
                raise RuntimeError((i, name, rule, result))
            continue
        counts[result][rule] += 1
        by_edit[label][result] += 1
        verdict = sample.get(i, {}).get("kernel")
        if result.startswith("fault ") and (rule == "accept" or verdict == "accept"):
            raise RuntimeError(("accepted fault", i, label, name, rule, verdict, result))
        if verdict and verdict != ("accept" if rule == "accept" else "reject"):
            raise RuntimeError(("checker difference", i, rule, sample[i]))
    for label, outcomes in sorted(by_edit.items()):
        print("edit", label, sum(outcomes.values()), dict(outcomes))
    for result, rules in sorted(counts.items()):
        print(result, sum(rules.values()), dict(rules))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--work", type=Path, default=HERE / ".lake/owned")
    parser.add_argument("--cargo", default="cargo")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--seed", type=int, default=1004)
    parser.add_argument("--ci", action="store_true")
    parser.add_argument("--linear", action="store_true", help="repeat linear and shared edits per entry")
    args = parser.parse_args()
    # A single generated caller nests the Core for up to 32 calls.
    if args.linear:
        sys.setrecursionlimit(max(sys.getrecursionlimit(), 5000))
    if args.linear and args.work == HERE / ".lake/owned":
        args.work = HERE / ".lake/owned-linear"
    d = args.work.resolve() / "mutants"
    d.mkdir(exist_ok=True)
    cases = generate(args.work, d, args.seed, args.linear)
    print(len(cases), Counter(label for label, _ in cases), flush=True)
    (d / "cases.json").write_text(json.dumps(cases))
    sample = {} if args.ci else check_sample(args, d, cases)
    (d / "rules.txt").unlink(missing_ok=True)
    subprocess.run([args.cargo, "test", "-p", "proverb-driver", "--bin", "proverb",
                    "core_io::owned_mutants", "--", "--exact"], cwd=COMPILER,
                   env=dict(os.environ, PROVERB_OWNED_MUTANTS=str(d), RUST_MIN_STACK="16777216"), check=True)
    subprocess.run([args.lake, "env", "lean", "--run", "OwnedCompilerMain.lean", "mutants",
                    d / "inputs.jsonl", d / "outcomes.txt"], cwd=HERE, check=True)

    summarize(d, cases, sample)


if __name__ == "__main__":
    main()

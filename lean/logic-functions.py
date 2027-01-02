"""Directed and generated comparisons for written unfoldings."""

from collections import Counter
from itertools import permutations
import json
from pathlib import Path
import random
import subprocess


HERE = Path(__file__).resolve().parent
KNOWN = {"both_layers", "chain_in", "in_argument", "mixed", "turned"}
REFUSED = {"arm_fact", "leak_fact", "cycle", "duplicate_arg", "duplicate_fn", "proof_as_bool", "unknown_arg", "unknown_fn"}


def generate(seed):
    """Choose the expected slot directly, independently of the model's substitution."""
    rng = random.Random(seed)
    for slot, result in enumerate(("x", "y")):
        pick = f"logic fn pick(x: bool, y: bool) -> bool {{ {result} }}"
        wrap = "logic fn wrap(x: bool, y: bool) -> bool { pick(x, y) }"
        for a, b in permutations(("a", "b")):
            chosen, other = (a, b) if slot == 0 else (b, a)
            call = f"pick({a}, {b})"
            opened = f"unfold!({call})"
            layer = f"unfold!(wrap({a}, {b}))"
            nested = f"unfold!(pick({opened}, {opened}))"
            for kind, lhs, rhs, expected in [
                ("slot", opened, chosen, "accept"),
                ("wrong", opened, other, "reject"),
                ("opaque", layer, chosen, "reject"),
                ("layer", layer, call, "accept"),
                ("nested", nested, opened, "accept"),
                ("both", opened, f"unfold!(pick({chosen}, {chosen}))", "accept"),
            ]:
                for i, order in enumerate(permutations(range(3))):
                    left, right = (lhs, rhs) if rng.randrange(2) else (rhs, lhs)
                    proof = f"logic fn test(a: bool, b: bool) -> @({left} === {right}) {{ _ }}"
                    items = [pick, wrap, proof]
                    yield f"{kind}_{slot}_{a}_{i}", "\n".join(items[j] for j in order) + "\n", expected


def branch_cases():
    enum = "#[derive(Logical)]\nenum Chain { End, Link(bool, Chain) }\n"
    for bit, other in [("true", "false"), ("false", "true")]:
        flip = f"logic fn flag(x: bool) -> bool {{ if x {{ {bit} }} else {{ {other} }} }}\n"
        constant = f"logic fn same(x: bool) -> bool {{ if x {{ {bit} }} else {{ {bit} }} }}\n"
        head = enum + f"logic fn head(xs: Chain) -> bool {{ match xs {{ Chain::End => {bit}, Chain::Link(x, rest) => x, }} }}\n"
        recur = enum + f"logic fn last(xs: Chain) -> bool {{ match xs {{ Chain::End => {bit}, Chain::Link(x, rest) => last(rest), }} }}\n"
        nested = recur.replace("last(rest)", f"match rest {{ Chain::End => {bit}, Chain::Link(y, tail) => last(tail), }}")
        for kind, source, expected in [
            ("if", flip + f"logic fn test() -> @(unfold!(flag(true)) === {bit}) {{ _ }}", "accept"),
            ("if_wrong", flip + f"logic fn test() -> @(unfold!(flag(true)) === {other}) {{ _ }}", "reject"),
            ("unknown", constant + f"logic fn test(a: bool) -> @(unfold!(same(a)) === {bit}) {{ _ }}", "reject"),
            ("enum", head + f"logic fn test() -> @(unfold!(head(Chain::End)) === {bit}) {{ _ }}", "accept"),
            ("payload", head + f"logic fn test() -> @(unfold!(head(Chain::Link({other}, Chain::End))) === {other}) {{ _ }}", "accept"),
            ("recursive", recur, "accept"),
            ("nested_match", nested, "accept"),
            ("nondecreasing", recur.replace("last(rest)", "last(xs)"), "reject"),
            ("one_layer", recur + f"logic fn test() -> @(unfold!(last(Chain::Link({bit}, Chain::End))) === last(Chain::End)) {{ _ }}", "accept"),
            ("no_extra", recur + f"logic fn test() -> @(unfold!(last(Chain::Link({bit}, Chain::End))) === {bit}) {{ _ }}", "reject"),
        ]:
            yield f"{kind}_{bit}", source + "\n", expected


def structural_cases():
    """Use the same calls under all six permutations of the matches."""
    enum = "#[derive(Logical)]\nenum Chain { End, Link(bool, Chain) }\n"

    def split(x, end, link):
        return f"match {x} {{ Chain::End => {end}, Chain::Link(a{x}, t{x}) => {link}, }}"

    for file, verdict in [("lexgrow2.accept", "accept"), ("loop1.reject", "reject")]:
        path = HERE.parent / "litmus/logic-recursion" / (file + ".prvb")
        yield file.split(".")[0], path.read_text(), verdict
    # repeated-match-field uses a second enum as a payload, outside the
    # model's fragment. The driver checks its two concrete results.
    for suffix in ("flip", "fixed", "second", "renamed"):
        name = "repeated-match-" + suffix
        path = HERE.parent / "litmus/types-logical" / (name + ".accept.prvb")
        yield name, path.read_text(), "accept"
    # The first arm still shrinks. A call under addition in the other
    # arm that keeps the list must rule out the order for the whole body.
    source = (HERE.parent / "litmus/types-logical/repeated-match-flip.accept.prvb").read_text()
    yield "repeated_non_decreasing", source.replace("g(Flag::On, t)", "1 + g(Flag::On, xs)"), "reject"
    pair = enum + "logic fn f(x: Chain, y: Chain) -> bool { "
    for name, body, expected in [
        ("loop2", split("x", split("y", "true", "f(Chain::Link(true, x), ty)"),
                        "f(tx, Chain::Link(true, y))"), "reject"),
        ("loop3", split("x", split("y", "true", "f(y, ty)"),
                        "f(tx, Chain::Link(ax, Chain::Link(ax, y)))"), "reject"),
        ("both_fixed", split("x", "true", "f(tx, Chain::Link(ax, y))"), "accept"),
        ("zip", split("x", "true", split("y", "true", "f(tx, ty)")), "accept"),
    ]:
        yield name, pair + body + " }\n", expected
    ack = split("x", "y", split("y", "g(tx, x)", "g(tx, g(x, ty))"))
    yield "ack_inner", enum + "logic fn g(x: Chain, y: Chain) -> Chain { " + ack + " }\n", "accept"
    triple = enum + "logic fn f(x: Chain, y: Chain, z: Chain) -> bool { "
    calls = {"x": "f(tx, Chain::Link(ax, y), z)",
             "y": "f(x, ty, Chain::Link(ay, z))",
             "z": "f(x, y, tz)"}
    for order in permutations("xyz"):
        for cycle in (False, True):
            body = "true"
            for x in reversed(order):
                call = "f(Chain::Link(az, x), y, tz)" if cycle and x == "z" else calls[x]
                body = split(x, body, call)
            name = ("cycle_" if cycle else "decrease_") + "".join(order)
            yield name, triple + body + " }\n", "reject" if cycle else "accept"


def compare(args, work, evaluate):
    work.mkdir()
    generated = list(generate(args.seed)) + list(branch_cases()) + list(structural_cases())
    fixtures = sorted((HERE / "Reference/finish/logic-functions").glob("*.prvb"))
    cases = generated + [(p.stem, p.read_text(), "reject" if p.stem in REFUSED else "accept")
                         for p in fixtures]
    _, rows, _ = evaluate(args, work, [source for _, source, _ in cases])
    failed = not (KNOWN | REFUSED | {"shared_name", "arm_order"}) <= {path.stem for path in fixtures}
    for (name, _, expected), row in zip(cases, rows, strict=True):
        row["fixture"] = name
        row["expected"] = expected
        if (name in KNOWN and row["result"] == "different" and row["model"] == "accept"
                and row["compiler"]["driver"]["detail"] == ["P0312"]):
            row.update(result="known-difference", reason="issues/written-unfolding-comparison.md")
        if (name == "leak_fact" and row["result"] == "different" and row["model"] == "reject"
                and row["detail"] == ["logic.unfold.scope"] and row["compiler"]["verdict"] == "accept"):
            row.update(result="known-difference", reason="issues/written-unfolding-comparison.md")
        family, _, bit = name.rpartition("_")
        if bit in {"true", "false"} and row["result"] == "different":
            driver = row["compiler"]["driver"]
            code = {"nested_match": "P0300", "one_layer": "P0312"}.get(family)
            if ((code and row["model"] == "accept" and driver["detail"] == [code])
                    or (family == "no_extra" and row["model"] == "reject"
                        and row["detail"] == ["logic.unfold.scope"] and driver["verdict"] == "accept")):
                row.update(result="known-difference", reason="issues/recursive-logic-comparison.md")
        if row["result"] not in {"agree", "known-difference"} or row["model"] != expected or row["source"] != expected:
            print("Unexpected logic verdict", name, row)
            failed = True
    counts = dict(Counter(row["result"] for row in rows))
    print("Logic functions:", counts, flush=True)
    summary = {"counts": counts, "cases": rows}
    if args.mutations:
        summary["mutations"] = mutations(work, generated)
    return summary, failed


# Run each edit in a disposable Lean file against the same exported trees.
# On successful proofs change both definitions *after* checking, keeping
# their names and signatures. Replay of the old equations must now fail.
PROBE = """
namespace Reference.Shared
open Lean LogicFunctions

def probe (j : Json) : Except String Json := do
  let kinds ← j.getObjValAs? (Array String) "kinds"
  let tokens ← j.getObjValAs? (Array Bool) "tokens"
  let cases ← (← j.getObjVal? "cases").getArr?
  let results ← cases.mapM fun item => do
    let ds ← JsonInput.logicalProgram kinds tokens item
    let name ← item.getObjValAs? String "name"
    let verdict ← match ((LogicFunctions.check ds).run allRules Work.done).result with
      | .accept c => do
        if !c.definitions.any (·.name == "pick") then pure "accept" else do
          let defs := c.definitions.map fun d =>
            if d.name == "pick" then
              {d with body := if d.body == .slot 0 then .slot 1 else .slot 0}
            else {d with body := .slot 0}
          let changed := {c with definitions := defs}
          pure (if changed.validDependencies then "stale" else "accept")
      | .reject _ => pure "reject"
      | .invalidCandidate _ reason => throw reason
      | .unspecified _ _ => throw s!"unexpected gap in {name}"
    return (name, toJson verdict)
  return Json.mkObj results.toList
end Reference.Shared

def main (args : List String) : IO Unit := do
  let [input, output] := args | throw (IO.userError "expected tree and result files")
  let result ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile input) >>= Reference.Shared.probe)
  IO.FS.writeFile output result.compress
"""


def mutations(work, generated):
    model = (HERE / "Reference/LogicFunctions.lean").read_text()
    reader = (HERE / "Reference/LogicImport.lean").read_text()
    source = "import Reference.FinishImport\n" + model + "\n" + reader[reader.index("namespace "):] + PROBE
    edits = {
        "swap-arms": ("(arms[tags.idxOf k]?)", "(arms.reverse[tags.idxOf k]?)"),
        "nondecreasing-call": ("if x == root then Change.same", "if x == root then Change.smaller"),
        "split-unknown": ("| none => stuck", """| none => match arms with
    | first :: rest => if rest.all (· == first) then first else stuck
    | [] => stuck"""),
        "extra-opening": ("combinations.mapM instantiate", """combinations.mapM (fun xs => do
      let v ← instantiate xs
      if let .call f ys := v then
        if let some inner := ctx.earlier.find? (·.name == f) then
          if let some z := inner.body.instantiate ys then return z
      return v)"""),
        "reversed-arguments": ("combinations.mapM instantiate", "combinations.mapM (fun xs => instantiate xs.reverse)"),
        "stale-equation": ("defs.find? (·.name == eq.definition.name) == some eq.definition",
                           "defs.any (·.name == eq.definition.name)"),
    }
    trees = json.loads((work / "trees.json").read_text())
    names = {f"case_{i:05d}.prvb": (name, expected) for i, (name, _, expected) in enumerate(generated)}
    trees["cases"] = [item for item in trees["cases"] if item["name"] in names]
    inputs = work / "generated.json"
    inputs.write_text(json.dumps(trees))

    def run(text):
        path, output = work / "Probe.lean", work / "probe.json"
        path.write_text(text)
        subprocess.run(["lake", "env", "lean", "--run", path, inputs, output], cwd=HERE, check=True)
        return json.loads(output.read_text())

    if run(source) != {path: expected for path, (_, expected) in names.items()}:
        raise RuntimeError("unmodified replay failed")
    results = {}
    for label, (old, new) in edits.items():
        if source.count(old) != 1:
            raise RuntimeError(f"missing or ambiguous edit for {label}")
        verdicts = run(source.replace(old, new))
        changed = [name for path, (name, expected) in names.items() if verdicts[path] != expected]
        if not changed:
            raise RuntimeError(f"{label} survived")
        print(f"{label} detected by {len(changed)} cases, first {changed[0]}")
        results[label] = changed
    return results

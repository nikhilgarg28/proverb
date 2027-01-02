"""Run in the Lean build environment on a completed contract-search directory.

Each experiment compiles changed modules in isolation. Require a difference
on a false postcondition, or a changed verdict for intentionally inconsistent needs.
"""
import argparse
import json
import os
from pathlib import Path
import runpy
import shutil


HERE = Path(__file__).resolve().parent
MUTATIONS = (
    ("compare only tail proof counts", "FinishSource",
     "types t == goals", "t.proofs.length == goals.length"),
    ("keep a guard on a written place", "FinishLogic",
     "if visible t then t else match names.find?",
     'if visible t then (match t with | .var x => ((names.find? fun e => e.2.endsWith ("." ++ x)).map (fun e => Term.var e.2)).getD t | _ => t) else match names.find?'),
    ("keep the first arriving guard", "FinishSource",
     "choices.find? fun e => e.2.1 == negative && decide (e.2.2 = goal)",
     "first.find? fun e => e.2.1 == negative && decide (e.2.2 = goal)"),
    ("prove anything from False", "FinishLower",
     "then\n          return ← .reject (lowerAt p rule)\n        else return ← RuleSite.modelError .lower p \"invalid contradiction candidate\"",
     "then\n          return contradiction\n        else return ← RuleSite.modelError .lower p \"invalid contradiction candidate\""),
    ("retain pre-write version", "FinishSource",
     "v.after.setContent x a.root", "v.after"),
    ("use first branch equation", "FinishSource",
     "guard (rest.all fun | .known u => decide (u = t) | _ => false)",
     "guard true"),
    ("forget break during exit comparison", "FinishSource",
     "let post := arrivals.map fun (tag,a) => (tag,a.after)",
     "let post := (if site == .exit then arrivals.take 1 else arrivals).map fun (tag,a) => (tag,a.after)"),
    ("use incoming argument for result", "FinishLower",
     "({} : Inst T L).bind h.resultName v",
     "({} : Inst T L).bind h.resultName (K.var ((h.params.head?.map Prod.fst).getD h.resultName))"),
    ("allow stale kept binding", "FinishSource",
     "if flow.logic.lookup name != some goal then ok := false",
     "if false then ok := false"),
)


def main(root):
    shared = runpy.run_path(str(HERE / "shared-mutations.py"))
    lean = shutil.which("lean")
    if not lean or not os.environ.get("LEAN_PATH"):
        raise RuntimeError("run in the Lean build environment")
    sources = {m: (HERE / f"Reference/{m}.lean").read_text() for m in shared["MODULES"]}
    baseline = shared["by_name"]([json.loads((root / "lean.json").read_text())])
    search = runpy.run_path(str(HERE / "contract-search.py"))
    corpus = search["programs"]()
    if baseline.keys() != corpus.keys():
        raise ValueError("regenerate the search directory")
    failed = []
    for label, module, old, new in MUTATIONS:
        source = sources[module]
        if source.count(old) != 1:
            raise ValueError(label)
        edit = shared["Edit"](label, module, source.index(old), old, new, label)
        result = shared["experiment"](edit, sources, lean, os.environ, root,
                                      [root / "input.json"], baseline, "core")
        if result["outcome"] == "invalid":
            raise RuntimeError(result["detail"])
        for hit in result["changed"]:
            case = corpus[hit["case"]]
            if hit["before"][0] != "reject" or hit["after"][0] not in ("accept", "model-error"):
                continue
            if case.shape == "contradictory":
                if label == "prove anything from False":
                    print(label, hit, "inconsistent needs", case.goal, flush=True)
                    break
                continue
            if label == "prove anything from False":
                continue
            runs = ((n, c, case.run(n, c)) for n, c in search["inputs"](case))
            witness = next((row for row in runs if row[2] and not row[2][1]), None)
            if witness:
                print(label, hit, witness, case.goal, flush=True)
                break
        else:
            print(label, "no false-goal witness", result["changed"][:2], flush=True)
            failed.append(label)
    if failed:
        raise SystemExit(str(failed))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    main(parser.parse_args().directory.resolve())

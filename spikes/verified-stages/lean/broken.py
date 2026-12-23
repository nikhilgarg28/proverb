"""Break the exported resolver in nine ways and confirm Lean rejects each.

Run after `check.sh`. Prints one line per version, about a minute in all.
"""
import os
import subprocess
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
WHOLE = open(f"{HERE}/Scopes.lean").read()


def broken(within, old, new):
    """The file with the first `old` after `within` replaced."""
    at = WHOLE.index(old, WHOLE.index(within))
    return WHOLE[:at] + new + WHOLE[at + len(old):]


RESOLVE, PASSED, HIT = "def scopes.resolve ", "def scopes.passed ", "def scopes.hit "
THEOREM = "theorem scopes.resolve_ok"
VERSIONS = {
    "code: reads one past the end": broken(RESOLVE, "let q ← U64.sub p (U64.lit 1)", "let q := p"),
    "code: opening a block does not lower the count": broken(PASSED, "let t1 ← U64.sub skip (U64.lit 1)", "let t1 := skip"),
    "code: accepts a declaration in a closed block": broken(HIT, "j8 (skip.1 == (U64.lit 0).1)", "j8 true"),
    "code: returns the position after the declaration": broken(RESOLVE, "(OptionModel.Some U64 q)", "(OptionModel.Some U64 p)"),
    "code: gives up at once": broken(RESOLVE, "return .again (p, skip)", "return .exit (p, skip)"),
    "theorem: claims validity at the next position": broken(THEOREM, "ks ns name.1 i.1 (", "ks ns name.1 (i.1 + 1) ("),
    "theorem: drops the bound on `i`": broken(THEOREM, "(h_ : (i.1 ≤ (List.length U32 kinds.1)))", "(h_ : True)"),
    "proof: one lemma used for another": broken(THEOREM, "(scopes.none_start ks ns", "(scopes.floor_start ks"),
    "meaning: `visible` without the block check": broken(
        "theorem scopes.visible_is",
        " ∧ (scopes.below ks j i (scopes.count 1 ks 0 j) (scopes.count 2 ks 0 j))", ""),
}


def run(version):
    n, (name, text) = version
    path = f"{HERE}/build/Broken{n}.lean"
    with open(path, "w") as f:
        f.write(text)
    lean = subprocess.run(["lean", path], capture_output=True, text=True, env=dict(os.environ, LEAN_PATH=f"{HERE}/build"))
    return name, "rejected" if lean.returncode == 1 and "error" in lean.stdout else "NOT REJECTED"


with ThreadPoolExecutor(4) as pool:
    for name, verdict in pool.map(run, enumerate(VERSIONS.items())):
        print(f"{verdict}: {name}", flush=True)

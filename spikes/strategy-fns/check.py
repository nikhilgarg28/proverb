"""Check the examples, then broken ones, with the compiler of this branch.

    python3 check.py <proverb>
"""

import os
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
WALK = "auto(g, names!(floor, below, count_next))"
HIT = "if kind != 3 { false } else if n != name { false } else { skip == 0 }"

# The resolver with one thing broken.
RESOLVER = {
    # the code is wrong
    "accepts a declaration in a closed block": (HIT, HIT.replace("skip == 0", "true")),
    "looks for uses, not declarations": (HIT, HIT.replace("kind != 3", "kind != 4")),
    "forgets that a block closed": ("        skip + 1\n", "        skip\n"),
    "forgets that a block opened": ("{ skip - 1 }", "{ skip }"),
    "takes closing for opening": ("    if kind == 1 {", "    if kind == 2 {"),
    "returns the position after the declaration": ("return Some(q);", "return Some(p);"),
    "gives up at the declaration": ("            return Some(q);", "            return None;"),
    # a lemma is false: no strategy may prove it
    "a step counts nothing": ("+ is(w, nth(ts, p, q))) {", ") {"),
    "any walk starts with one block skipped": ("@(floor(ks, i, i, 0)) {", "@(floor(ks, i, i, 1)) {"),
    # a lemma is true, but the strategy is not told what it needs
    "a definition is not named": (WALK, WALK.replace("below, ", "")),
    "a lemma is not named": (WALK, WALK.replace(", count_next", "")),
}

# Strategies that lie. What they are asked for is false: `h` says `n` is 1,
# and `xs` is any list. In scope, `Local` 0 is `xs`, 1 is `n` and 2 is `h`.
LIE = """use std::logical::List;
use super::strategy::{Equation, Fact, Goal, Proof, Term, crush, known, note, swap};

logic fn size(xs: List<Nat>) -> Nat {
    match xs {
        List::Nil => 0,
        List::Cons(_x, rest) => 1 + size(rest),
    }
}

logic fn forged(g: Goal) -> Option<Proof> {
    match g.want {
        Term::Same(a, b) => known(swap(g, Equation { proof: Term::Local(2), of: Term::Local(1), left: a, right: b })),
        _other => Option::None,
    }
}

logic fn wrong(xs: List<Nat>, n: Nat, h: @(n === 1)) -> @(size(xs) === n) {
    prove!(_) by |g: Goal| STRATEGY
}
"""
STRATEGIES = {
    "gives a proof of something else": "Option::Some(Proof::Exact(Term::Local(2)))",
    "names a proof no step found": "Option::Some(Proof::Found(0))",
    "makes up an equation": "forged(g)",
    "notes a fact with the proof of another": "known(note(g, Fact { proof: Term::Local(2), says: g.want }))",
    "asks for something else": "known(Goal { want: Term::Same(Term::Local(1), Term::Local(1)), facts: g.facts, next: g.next, done: g.done })",
    "puts the goal among the facts": "known(Goal { want: g.want, facts: List::Cons(Fact { proof: Term::Local(9), says: g.want }, g.facts), next: g.next, done: g.done })",
    "is honest, about a false goal": "crush(g, names!(size))",
}


def check(package):
    command = [sys.argv[1], "check", package]
    done = subprocess.run(command, capture_output=True, text=True)
    return done.returncode, done.stdout + done.stderr


def broken(version):
    name, module, source = version
    with tempfile.TemporaryDirectory() as folder:
        os.mkdir(f"{folder}/src")
        shutil.copy(f"{HERE}/Proverb.toml", folder)
        shutil.copy(f"{HERE}/src/strategy.prvb", f"{folder}/src")
        with open(f"{folder}/src/lib.prvb", "w") as f:
            f.write(f"mod strategy;\nmod {module};\n")
        with open(f"{folder}/src/{module}.prvb", "w") as f:
            f.write(source)
        code, said = check(folder)
    # P0312: there is no proof
    refused = code == 1 and "error[P0312]" in said and said.count("error[") == 1
    return name, "refused" if refused else "NOT REFUSED " + said[:300]


def versions():
    whole = open(f"{HERE}/src/resolver.prvb").read()
    for name, (old, new) in RESOLVER.items():
        assert whole.count(old) == 1, name
        yield f"the resolver {name}", "resolver", whole.replace(old, new)
    for name, strategy in STRATEGIES.items():
        yield f"a strategy {name}", "lie", LIE.replace("STRATEGY", strategy)


code, said = check(HERE)
print(said if code else "the examples check")
with ThreadPoolExecutor(3) as pool:
    for name, verdict in pool.map(broken, versions()):
        print(f"{verdict}: {name}", flush=True)

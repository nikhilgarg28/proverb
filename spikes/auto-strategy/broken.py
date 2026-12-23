"""Break the resolver and its proof and confirm the compiler rejects each.

    python3 broken.py <proverb>
"""

import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

WHOLE = open(f"{os.path.dirname(os.path.abspath(__file__))}/resolver.prvb").read()
HIT = "if kind != 3 { false } else if n != name { false } else { skip == 0 }"
VERSIONS = {
    # the code is wrong
    "accepts a declaration in a closed block": (HIT, HIT.replace("skip == 0", "true")),
    "looks for uses, not declarations": (HIT, HIT.replace("kind != 3", "kind != 4")),
    "forgets that a block closed": ("        skip + 1\n", "        skip\n"),
    "forgets that a block opened": ("{ skip - 1 }", "{ skip }"),
    "takes closing for opening": ("    if kind == 1 {", "    if kind == 2 {"),
    "returns the position after the declaration": ("return Some(q);", "return Some(p);"),
    "gives up at the declaration": ("            return Some(q);", "            return None;"),
    # a lemma is false: `auto` must not prove it
    "a step counts nothing": ("+ is(w, nth(ts, p, q))) {", ") {"),
    "any walk starts with one block skipped": ("@(floor(ks, i, i, 0)) {", "@(floor(ks, i, i, 1)) {"),
    "a skipped declaration is the answer": ("f: @(floor(ks, i, q, 0)), k:", "f: @(floor(ks, i, q, 1)), k:"),
    "nothing visible from q on, without looking at q": (
        "    here: @(!visible(ks, ns, name, i, q)))",
        "    here: @(!visible(ks, ns, name, i, q + 1)))",
    ),
    # a lemma is true, but `auto` is not told what it needs
    "a definition is not named": ("auto!(floor, below, count_next)", "auto!(floor, count_next)"),
    "a lemma is not named": ("auto!(floor, below, count_next)", "auto!(floor, below)"),
}


def run(version):
    name, (old, new) = version
    assert WHOLE.count(old) == 1, name
    with tempfile.TemporaryDirectory() as folder:
        with open(f"{folder}/broken.prvb", "w") as f:
            f.write(WHOLE.replace(old, new))
        command = [sys.argv[1], "check", f"{folder}/broken.prvb"]
        check = subprocess.run(command, capture_output=True, text=True, cwd=folder)
    # P0312: no proof was found
    refused = check.returncode == 1 and "error[P0312]" in check.stderr + check.stdout
    return name, "rejected" if refused else "NOT REJECTED " + (check.stderr + check.stdout)[:300]


with ThreadPoolExecutor(3) as pool:
    for name, verdict in pool.map(run, VERSIONS.items()):
        print(f"{verdict}: {name}", flush=True)

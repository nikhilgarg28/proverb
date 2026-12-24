"""Break the resolver in seven ways and confirm the compiler rejects each.

    python3 broken.py <proverb> [scopes_short.prvb]
"""
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

FILE = sys.argv[2] if len(sys.argv) > 2 else "scopes.prvb"
WHOLE = open(f"{os.path.dirname(os.path.abspath(__file__))}/{FILE}").read()
HIT = "if kind != 3 { false } else if n != name { false } else { skip == 0 }"
FOUND = "            return Some(q);"
VERSIONS = {
    "accepts a declaration in a closed block": (HIT, HIT.replace("skip == 0", "true")),
    "looks for uses, not declarations": (HIT, HIT.replace("kind != 3", "kind != 4")),
    "forgets that a block closed": ("        skip + 1\n", "        skip\n"),
    "forgets that a block opened": ("{ skip - 1 }", "{ skip }"),
    "takes closing for opening": ("    if kind == 1 {", "    if kind == 2 {"),
    "returns the position after the declaration": ("return Some(q);", "return Some(p);"),
    "gives up at the declaration": (FOUND, "            return None;"),
}


def run(version):
    name, (old, new) = version
    assert WHOLE.count(old) == 1, name
    with tempfile.TemporaryDirectory() as folder:
        with open(f"{folder}/broken.prvb", "w") as f:
            f.write(WHOLE.replace(old, new))
        check = subprocess.run([sys.argv[1], "check", f"{folder}/broken.prvb"], capture_output=True, text=True, cwd=folder)
    refused = check.returncode == 1 and "error[P0312]" in check.stderr + check.stdout
    return name, "rejected" if refused else "NOT REJECTED"


with ThreadPoolExecutor(4) as pool:
    for name, verdict in pool.map(run, VERSIONS.items()):
        print(f"{verdict}: {name}", flush=True)

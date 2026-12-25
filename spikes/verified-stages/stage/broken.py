"""Break the resolver in several ways and confirm the compiler rejects each.

    python3 broken.py <proverb> [scopes_short.prvb | table.prvb]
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
if FILE == "table.prvb":
    VERSIONS |= {
        "stores the position itself": ("            j + 1\n        }\n    }\n}\n\nfn resolve_all", "            j\n        }\n    }\n}\n\nfn resolve_all"),
        "fills declarations, not uses": ("if kinds[i] == 4 {", "if kinds[i] == 3 {"),
        "writes every answer to the first entry": ("out[i] = a;", "out[0] = a;"),
        "never writes": ("            out[i] = a;\n", ""),
        "leaves out the last entry": ("while i < kinds.len() {", "while i + 1 < kinds.len() {"),
        "looks up another name": ("resolve(&kinds, &names, i, names[i], ks, ns)", "resolve(&kinds, &names, i, names[0], ks, ns)"),
    }


def run(version):
    name, (old, new) = version
    assert WHOLE.count(old) == 1, name
    with tempfile.TemporaryDirectory() as folder:
        with open(f"{folder}/broken.prvb", "w") as f:
            f.write(WHOLE.replace(old, new))
        check = subprocess.run([sys.argv[1], "check", f"{folder}/broken.prvb"], capture_output=True, text=True, cwd=folder)
    # P0200: a proof of the wrong statement, which a lemma's result can be
    said = check.stderr + check.stdout
    refused = check.returncode == 1 and any(f"error[{c}]" in said for c in ("P0312", "P0200"))
    return name, "rejected" if refused else "NOT REJECTED"


with ThreadPoolExecutor(4) as pool:
    for name, verdict in pool.map(run, VERSIONS.items()):
        print(f"{verdict}: {name}", flush=True)

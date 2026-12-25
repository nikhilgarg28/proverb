"""Break the resolver in several ways and confirm the compiler rejects each.

    python3 broken.py <proverb> [scopes_short.prvb | table.prvb | onepass.prvb | byname.prvb | short.prvb]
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

if FILE == "onepass.prvb":
    VERSIONS = {
        "accepts another name": ("if kind == 3 && declared == name {", "if kind == 3 {"),
        "accepts a block that opens": ("if kind == 3 && declared == name {", "if declared == name {"),
        "returns the position itself": ("                return r;\n" if 0 else "            return r;\n", "            return j;\n"),
        "looks only at the last declaration": ("        r = e;\n        none = none1;", "        r = 0;\n        none = none1;"),
        "closes no block": ("            return e;\n", "            return r;\n"),
        "closes every block": ("            return e;\n", "            return 0;\n"),
        "closes at a declaration": ("        if kind == 1 {", "        if kind == 3 {"),
        "forgets a declaration": ("if kind == 1 || kind == 3 {", "if kind == 1 {"),
        "forgets a block that opens": ("if kind == 1 || kind == 3 {", "if kind == 3 {"),
        "forgets that a block closes": ("            cur = r;\n", ""),
        "counts a token from its own position": ("            cur = i;\n", "            cur = i - 1;\n"),
        "never writes an answer": ("find(&kinds, &names, &out, i, name, cur, ks, ns);", "0usize;"),
        "leaves out the last entry": ("while i < kinds.len() {", "while i + 1 < kinds.len() {"),
        "looks up another name": ("find(&kinds, &names, &out, i, name, cur, ks, ns)", "find(&kinds, &names, &out, i, names[0], cur, ks, ns)"),
    }

if FILE == "byname.prvb":
    USE = "            link[i] = zed;\n            out[i] = a;\n"
    VERSIONS = {
        "does not enter a declaration in the table": ("            now[name] = j;\n", ""),
        "enters the position itself": ("            now[name] = j;\n", "            now[name] = i;\n"),
        "enters a declaration under another name": ("            now[name] = j;\n", "            now[0] = j;\n"),
        "does not put an outer declaration back": ("        now[x] = a;\n", ""),
        "forgets the name when its block closes": ("        now[x] = a;\n", "        now[x] = 0;\n"),
        "puts back under another name": ("let x = names[j] as usize;", "let x = names[i] as usize;"),
        "puts back what the wrong entry says": ("        let a = out[j];\n", "        let a = out[i];\n"),
        "closes at a declaration": ("        if kind == 1 {\n            let open1", "        if kind == 3 {\n            let open1"),
        "closes every block": ("            return e;\n", "            return 0;\n"),
        "closes no block": ("            return e;\n", "            return r;\n"),
        "follows the link of another token": ("        let e = link[j];", "        let e = link[i];"),
        "never closes": ("            let r = close(&kinds, &names, &out, &link, &mut now, i, cur, ks, ns);", "            let r = cur;"),
        "never writes an answer": (USE, USE.replace("out[i] = a", "out[i] = zed")),
        "does not write a use": (USE, USE.replace("            out[i] = a;\n", "")),
        "leaves out the last token": ("while i < kinds.len() {", "while i + 1 < kinds.len() {"),
        "looks up another name": ("let name = names[i] as usize;", "let name = names[0] as usize;"),
        "starts with any table": ("        zero: @(forall |n: Nat| n < now.len() ==> now[n] === 0),\n", "        zero: @(forall |n: Nat| n < now.len() ==> now[n] <= 1),\n"),
        "takes names that are not in the table": ("        fit: @(forall |k: Nat| k < names.len() ==> nth(ns, 0, k) < now.len()),\n        zero", "        fit: @(forall |k: Nat| k < names.len() ==> nth(ns, 0, k) <= now.len()),\n        zero"),
    }

if FILE == "short.prvb":
    USE = "record(&mut out, &mut link, i, a, 0, ks, ns);"
    VERSIONS = {
        "does not enter a declaration in the table": ("            now[name] = j;\n", ""),
        "enters the position itself": ("            now[name] = j;\n", "            now[name] = i;\n"),
        "enters a declaration under another name": ("            now[name] = j;\n", "            now[0] = j;\n"),
        "does not put an outer declaration back": ("        now[x] = a;\n", ""),
        "forgets the name when its block closes": ("        now[x] = a;\n", "        now[x] = 0;\n"),
        "puts back under another name": ("let x = names[j] as usize;", "let x = names[i] as usize;"),
        "puts back what the wrong entry says": ("        let a = out[j];\n", "        let a = out[i];\n"),
        "closes at a declaration": ("        if kinds[j] == 1 {", "        if kinds[j] == 3 {"),
        "closes every block": ("            return e;\n", "            return 0;\n"),
        "closes no block": ("            return e;\n", "            return r;\n"),
        "follows the link of another token": ("        let e = link[j];", "        let e = link[i];"),
        "never closes": ("            let r = close(&kinds, &names, &out, &link, &mut now, i, cur, ks, ns);", "            let r = cur;"),
        "never writes an answer": ("    out[i] = a;\n", ""),
        "writes the wrong answer": (USE, USE.replace("i, a", "i, 0")),
        "does not record a use": (USE, ""),
        "leaves out the last token": ("while i < kinds.len() {", "while i + 1 < kinds.len() {"),
        "looks up another name": ("let name = names[i] as usize;", "let name = names[0] as usize;"),
        "starts with any table": ("        zero: @(forall |n: Nat| n < now.len() ==> now[n] === 0),\n", "        zero: @(forall |n: Nat| n < now.len() ==> now[n] <= 1),\n"),
        "takes names that are not in the table": ("        fit: @(forall |k: Nat| k < names.len() ==> nth(ns, 0, k) < now.len()),\n        zero", "        fit: @(forall |k: Nat| k < names.len() ==> nth(ns, 0, k) <= now.len()),\n        zero"),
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

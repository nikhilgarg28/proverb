"""Rewrite Proverb sources and documents to the spellings of RFC 0004.

usage: rewrite.py MODE FILE...
  MODE full : keywords, classes and rule ids (sources, the specification)
  MODE ids  : rule ids only (issues, design records)
JSON package cases have their virtual `.prvb` files rewritten, unless the
case is marked as a syntax rejection.
"""
import json, re, sys

IDS = [
    (r"gen\.interface", "gen.trait"),
    (r"core\.check\.interface", "core.check.trait"),
    (r"fn\.closure\.move\.interface", "fn.closure.move.trait"),
    (r"mem\.alloc\.interface", "mem.alloc.trait"),
    (r"mod\.vis\.interface", "mod.vis.trait"),
    (r"overview\.rule\.interfaces", "overview.rule.traits"),
    (r"text\.fmt\.interfaces", "text.fmt.traits"),
    (r"text\.lit\.interface", "text.lit.trait"),
    (r"values\.drop\.interface", "values.drop.trait"),
    (r"(?<![\w.])mod\.import", "mod.use"),
    (r"types\.class\.syntax", "types.class.derive"),
    (r"ops\.try\.interface", "ops.try.trait"),
    (r"litmus/gen-interface/", "litmus/gen-trait/"),
]

def ids(t):
    for a, b in IDS:
        t = re.sub(a, b, t)
    return t

KEEP = ["interface to C", "C interface", "user interface", "command-line interface",
        "foreign function interface"]

def words(t):
    held = {}
    for i, k in enumerate(KEEP):
        key = f"\x00{i}\x00"
        held[key] = k
        t = t.replace(k, key)
    t = re.sub(r"\b([Aa])n interface", lambda m: m.group(1) + " trait", t)
    t = re.sub(r"\binterface", "trait", t)
    t = re.sub(r"\bInterface", "Trait", t)
    for key, k in held.items():
        t = t.replace(key, k)
    return t

def uses(t, markdown):
    t = re.sub(r"(?m)^(\s*(?:pub(?:\([a-z]+\))?\s+)?)import(?=\s+[A-Za-z_\"])", r"\1use", t)
    if markdown:
        t = re.sub(r"`import(?=[` ])", "`use", t)
    return t

def skip_balanced(t, i, open_, close):
    depth = 0
    while i < len(t):
        c = t[i]
        if c == open_:
            depth += 1
        elif c == close and not (close == ">" and t[i - 1] == "-"):
            depth -= 1
            if depth == 0:
                return i + 1
        i += 1
    return i

DECL = re.compile(r"\b(struct|enum|union)\s+[A-Za-z_]\w*")
LEAD = re.compile(r"((?:pub(?:\([a-z]+\))?\s+)?(?:extern\s+)?)\Z")

def classes(t):
    out, pos = [], 0
    for m in DECL.finditer(t):
        if m.start() < pos:
            continue
        i = m.end()
        if i < len(t) and t[i] == "<":
            i = skip_balanced(t, i, "<", ">")
        j = i
        while j < len(t) and t[j] == " ":
            j += 1
        if j < len(t) and t[j] == "(":
            i = skip_balanced(t, j, "(", ")")
        j = i
        while j < len(t) and t[j] == " ":
            j += 1
        if not (j < len(t) and t[j] == ":" and t[j + 1 : j + 2] != ":"):
            continue
        c = re.match(r":\s*((?:!?[A-Z]\w*)(?:\s*\+\s*!?[A-Z]\w*)*)", t[j:])
        if not c:
            continue
        names = [n.strip() for n in c.group(1).split("+")]
        end = j + c.end()
        lead = LEAD.search(t[pos : m.start()])
        start = pos + lead.start(1)
        line = t.rfind("\n", 0, start) + 1
        before = t[pos:start]
        if t[line:start].strip() == "":
            indent = t[line:start]
            head = t[pos:line]
            # the attributes just above the declaration, which may hold a derive
            attrs = re.search(r"((?:[ \t]*#\[[^\n]*\]\n)+)$", head)
            block = attrs.group(1) if attrs else ""
            keep = head[: len(head) - len(block)]
            prev = re.search(r"(?m)^([ \t]*)#\[derive\(([^)\n]*)\)\]$", block)
            if prev:
                merged = ", ".join(names) + (", " + prev.group(2).strip() if prev.group(2).strip() else "")
                block = block[: prev.start()] + f"{prev.group(1)}#[derive({merged})]" + block[prev.end():]
                out.append(keep + block + indent)
            else:
                out.append(head + f"{indent}#[derive({', '.join(names)})]\n{indent}")
        else:
            out.append(before + f"#[derive({', '.join(names)})] ")
        out.append(t[start:i])
        pos = end
    out.append(t[pos:])
    return "".join(out)

def source(t, markdown=False):
    return ids(classes(uses(words(t), markdown)))

def main():
    mode, files = sys.argv[1], sys.argv[2:]
    changed = 0
    for p in files:
        old = open(p, encoding="utf-8").read()
        if p.endswith(".json"):
            case = json.loads(old)
            if (case.get("error") or {}).get("stage") == "syntax":
                continue
            if mode == "full":
                case["files"] = {k: (source(v) if k.endswith(".prvb") else v)
                                 for k, v in case.get("files", {}).items()}
                case["question"] = words(case.get("question", ""))
            case["spec"] = [ids(s) for s in case.get("spec", [])]
            new = json.dumps(case, indent=2, ensure_ascii=False) + "\n"
        elif mode == "full":
            new = source(old, markdown=p.endswith(".md"))
        else:
            new = ids(old)
        if new != old:
            open(p, "w", encoding="utf-8").write(new)
            changed += 1
    print(f"{changed} of {len(files)} files changed")

if __name__ == "__main__":
    main()

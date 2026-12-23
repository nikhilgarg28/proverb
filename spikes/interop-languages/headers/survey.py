"""Which public C functions fit the forms of RFC 0115 as they are, and why the
others do not. A rough reading of types and names, checked by eye on samples."""
import json, subprocess, sys, re, collections
name, header, prefix, *flags = sys.argv[1:]
src = "".join(f"#include <{h}>\n" for h in header.split(","))
ast = subprocess.run(["clang", "-x", "c", "-", "-fsyntax-only", "-Xclang", "-ast-dump=json", *flags], input=src, capture_output=True, text=True).stdout
top = json.loads(ast)["inner"]
typedef = {d["name"]: d["type"].get("desugaredQualType", d["type"]["qualType"]) for d in top if d["kind"] == "TypedefDecl"}
def canon(t):
    for _ in range(12):
        n = re.sub(r"\b(\w+)\b", lambda m: typedef[m[1]] if m[1] in typedef and m[1] != "size_t" and "(" not in typedef[m[1]] and "[" not in typedef[m[1]] else m[1], t)
        if n == t: break
        t = n
    return re.sub(r"\s+", " ", t).strip()
fnptr = {k for k, v in typedef.items() if "(*)" in v or re.search(r"\)\(|\(\w*, ?|\w \(", v)}
seen, why, n = {}, collections.Counter(), 0
ex = collections.defaultdict(list)
for d in top:
    if d["kind"] != "FunctionDecl" or not re.match(prefix, d["name"]) or d["name"] in seen or d.get("storageClass") == "static": continue
    seen[d["name"]] = 1; n += 1
    q = d["type"]["qualType"]; res = canon(q[:q.index("(")]); bad = set()
    ps = [(p.get("name", ""), p["type"]["qualType"]) for p in d.get("inner", []) if p["kind"] == "ParmVarDecl"]
    if d.get("variadic"): bad.add("variadic")
    if re.fullmatch(r"(const )?char \*", res): bad.add("text result")
    elif res.count("*") > 1: bad.add("other result")
    for i, (pn, raw) in enumerate(ps):
        t = canon(raw)
        if "(*" in t or raw.strip(" *").split()[-1] in fnptr: continue
        stars = t.count("*") + t.count("[")
        nxt = canon(ps[i + 1][1]) if i + 1 < len(ps) else ""
        nn = ps[i + 1][0].lower() if i + 1 < len(ps) else ""
        isint = bool(re.fullmatch(r"(unsigned |signed )?(int|long|long long|short|unsigned|size_t|unsigned long|ssize_t|unsigned int)", nxt)) and bool(re.search(r"len|size|^n|cnt|count|bytes|sz|num|amt", nn) or not nn and stars)
        bytes_ = re.fullmatch(r"(const )?(void|char|unsigned char|uint8_t|signed char) \*( ?const)?", t)
        if stars == 1 and bytes_:
            if isint and nxt == "size_t": continue
            if isint: bad.add("length not size_t")
            elif re.match(r"const char", t): bad.add("C string")
            elif "void" in t: continue            # a context, or an object
            elif re.match(r"char", t): bad.add("text buffer")
            else: bad.add("bytes, length elsewhere")
        elif stars == 2:
            bad.add("out pointer" if not t.startswith("const char") and "char" not in t else "text out")
        elif stars > 2: bad.add("other")
    if "va_list" in q: bad.add("variadic")
    for b in bad: why[b] += 1; ex[b].append(d["name"])
    if not bad: why["fits"] += 1
only = collections.Counter()
print(f"{name:10} {n:4} functions, fits {why['fits']} ({100*why['fits']//max(n,1)}%)", dict((k, v) for k, v in why.most_common() if k != "fits"))
if "-v" in sys.argv: pass
json.dump({"name": name, "n": n, "why": why, "ex": {k: v[:8] for k, v in ex.items()}, "all": {k: v for k, v in ex.items()}}, open(f"{name}.json", "w"))

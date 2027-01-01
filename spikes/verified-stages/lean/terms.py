"""Core's logical terms, printed as Lean source.

A `proverb elab --core` file holds kernel terms in two spellings: closed
definitions (`constant`, `fn`/`arg`) and terms inside function bodies
(`const`, `f`/`a`, with named variables). Both are printed fully explicit,
so Lean has nothing to infer and its kernel sees the term Core stored.
"""
import re

PRIMITIVES = set("""Nat Nat.zero Nat.succ Nat.pred Nat.rec Nat.add Nat.mul Nat.sub Nat.beq Nat.ble
Int Int.ofNat Int.negSucc Int.rec Bool Bool.false Bool.true Bool.rec PUnit PUnit.unit PUnit.rec
True True.intro False False.elim And And.intro And.left And.right Or Or.inl Or.inr Or.elim
Eq Eq.refl Eq.rec Nat.le Nat.le.refl Nat.le.step Nat.le.rec
PSigma PSigma.mk PSigma.fst PSigma.snd""".split())


# primitives Lean declares with implicit arguments
IMPLICIT = {n for n in PRIMITIVES if n.endswith(".rec") or n.startswith(("Eq", "PSigma", "And.", "Or."))} | {
    "False.elim", "Nat.le.refl", "Nat.le.step"}


class Unsupported(Exception):
    """Something this spike's exporter does not cover."""


def constant(name):
    """The Lean name of a Core constant."""
    if name in PRIMITIVES:
        return name
    for prefix, suffix in (("$unfold package ", ".package"), ("$unfold equation ", ".unfold")):
        if name.startswith(prefix):
            name = name[len(prefix):]
            tail = re.search(r" tail (\d+)$", name)
            if tail:
                name, suffix = name[: tail.start()], suffix + tail.group(1)
            return constant(name) + suffix
    name = name.replace("std::option::Option.model", "OptionModel").replace("foundation::option::Option.model", "OptionModel")
    name = ".".join(re.sub(r"[^A-Za-z0-9_']", "_", part) for part in name.replace("::", ".").split("."))
    # a name with no dot could mean one in the namespace of the definition being read
    return name if "." in name or name in ("List", "OptionModel") else "Proverb." + name


class Names:
    """Core variables (`%1`, `$h4`, `k'2`) as distinct Lean identifiers."""

    RESERVED = {"at", "by", "do", "else", "end", "for", "from", "fun", "have", "if", "in", "let", "match",
                "open", "show", "then", "with", "where", "return", "none", "some", "loop", "fuel"}

    def __init__(self):
        self.of, self.used = {}, set()

    def __call__(self, x):
        if x not in self.of:
            base = re.sub(r"[^A-Za-z0-9_']", "", x.replace("%", "r")) or "x"
            if base[0].isdigit() or base[0] == "'" or base == "_" or base in self.RESERVED:
                base = "h" + base
            name, n = base, 2
            while name in self.used:
                name, n = f"{base}_{n}", n + 1
            self.used.add(name)
            self.of[x] = name
        return self.of[x]


def node(t):
    return next(iter(t.items()))


def is_numeral(t):
    kind, v = node(t)
    if kind == "app":
        return is_numeral(v["fn"] if "fn" in v else v["f"]) and is_numeral(v["arg"] if "arg" in v else v["a"])
    return kind == "nat" or kind in ("const", "constant") and v["name"] in ("Nat.succ", "Nat.add", "Nat.mul", "Nat.sub")


def show(t, names=None, bound=(), models=None):
    """`t` as Lean source, atoms unparenthesized."""
    go = lambda s, b=bound: show(s, names, b, models)
    kind, v = node(t)
    if kind == "bound":
        return bound[-1 - (v["index"] if "index" in v else v["i"])]
    if kind == "var":
        return names(v["x"])
    if kind == "sort":
        u = v["level"] if "level" in v else v["u"]
        return "Prop" if u == 0 else "Type" if u == 1 else f"(Sort {u})"
    if kind in ("const", "constant"):
        n = constant(v["name"])
        levels = "" if not v["levels"] else ".{" + ",".join(map(str, v["levels"])) + "}"
        return f"@{n}{levels}" if v["name"] in IMPLICIT or levels else n
    if kind == "nat":
        return str(v.get("n", v.get("value")))
    if kind == "app":
        args = []
        while "app" in t:
            a = t["app"]
            args.append(a["arg"] if "arg" in a else a["a"])
            t = a["fn"] if "fn" in a else a["f"]
        shown = [go(a) for a in reversed(args)]
        if node(t)[1].get("name") == "Nat.le.rec":
            # Lean marks one argument of this recursor's step implicit
            shown = [a.replace("(fun", "(@fun", 1) if a.startswith("(fun") else a for a in shown]
        return "(" + " ".join([go(t)] + shown) + ")"
    if kind in ("lam", "pi"):
        x = f"x{len(bound)}"
        dom, body = go(v["domain"]), go(v["body"], bound + (x,))
        return f"(fun ({x} : {dom}) => {body})" if kind == "lam" else f"(({x} : {dom}) → {body})"
    if kind == "letE" and is_numeral(v["value"]):
        # Lean's kernel computes with big numbers only in a term with no
        # variables, and a `let` counts as one: left in place, it would count
        # to 2^64 one at a time
        return go(v["body"], bound + (go(v["value"]),))
    if kind == "letE":
        x = f"x{len(bound)}"
        ty = go(v["ty"] if "ty" in v else v["type"])
        return f"(let {x} : {ty} := {go(v['value'])}; {go(v['body'], bound + (x,))})"
    if kind == "isBool":
        return f"(@Eq.{{1}} Bool {go(v['t'])} {str(v['value']).lower()})"
    if kind == "model" and models:
        return models(v, go)
    raise Unsupported(f"the logical form `{kind}`")


def refs(t, acc):
    """Every constant `t` names."""
    if isinstance(t, dict):
        for k, v in t.items():
            if k in ("constant", "const") and isinstance(v, dict) and "name" in v:
                acc.add(v["name"])
            refs(v, acc)
    elif isinstance(t, list):
        for x in t:
            refs(x, acc)
    return acc


def needed(roots, definitions):
    """The definitions the roots reach, in their own order."""
    by, seen, stack = {d["name"]: d for d in definitions}, set(), list(roots)
    while stack:
        n = stack.pop()
        if n not in seen:
            seen.add(n)
            if n in by:
                stack += refs(by[n], set())
    return [d for d in definitions if d["name"] in seen], seen


def inductive(i):
    out = [f"inductive {constant(i['name'])} : {show(i['type'])} where"]
    # the parameters are written as constructor arguments, which is how Core states them
    for c in i["ctors"]:
        out.append(f"  | {constant(c['name']).split('.')[-1]} : {show(c['type'])}")
    return "\n".join(out)


def is_data(ty):
    """Whether a definition of type `ty` is a type or a value, not a proof."""
    while "pi" in ty:
        ty = ty["pi"]["body"]
    while "app" in ty:
        ty = ty["app"]["fn"]
    return "sort" in ty or ty.get("constant", {}).get("name") == "PSigma"


def definition(d):
    word = "def" if not d["opaqueBody"] else "opaque" if is_data(d["type"]) else "theorem"
    mark = "" if word == "theorem" else "noncomputable "
    return f"{mark}{word} {constant(d['name'])} : {show(d['type'])} :=\n  {show(d['value'])}"

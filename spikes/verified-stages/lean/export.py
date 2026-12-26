"""Export a checked Proverb crate to Lean: `export.py core.json crate.prvb > Crate.lean`.

`core.json` is what `proverb elab --core` prints. Three things come out:
the crate's logical functions and lemmas as Core stored them; each running
function as a Lean function over `Run`; and for each a theorem that it does
not fault and meets its `gives`, whose proof is made of the proof terms the
compiler found, so Lean's kernel checks those again.

Covered: integers without a sign, `bool`, `Option`, shared slices, calls,
`if`, `while`, `return`. Everything else raises `Unsupported`.
"""
import json
import re
import sys

from readable import Reader, model_form
from terms import Names, Unsupported, constant, definition, node, show

INT = {8: "U8", 16: "U16", 32: "U32", 64: "U64"}


def ty(t):
    """The Lean type of a runtime type's values."""
    if t == "bool":
        return "Bool"
    kind, v = node(t)
    if kind == "int" and not v["signed"] and v["width"] in INT:
        return INT[v["width"]]
    if kind == "slice":
        return f"(Slice {ty(v['elem'])})"
    if kind == "named" and v["name"] in ("std::option::Option", "foundation::option::Option"):
        return f"(OptionModel {ty(v['args'][0])})"
    raise Unsupported(f"the type {json.dumps(t)[:80]}")


def hoist(s, types, count):
    """`s` with each read `xs[i]` inside a larger step made a step of its own."""
    if isinstance(s, list):
        return [hoist(x, types, count) for x in s]
    if not isinstance(s, dict):
        return s
    if "assign" in s:
        v = dict(s["assign"], rest=hoist(s["assign"]["rest"], types, count))
        reads = []

        def lift(t, top):
            if isinstance(t, dict):
                if "copy" in t and "elem" in t["copy"]["p"] and not top:
                    count[0] += 1
                    x = f"e{count[0]}"
                    base = t["copy"]["p"]["elem"]["p"]
                    if "loc" not in base:
                        raise Unsupported("an element of a place that is not a local")
                    types[x] = types[base["loc"]["x"]][len("(Slice "):-1]
                    reads.append((x, t))
                    return {"copy": {"p": {"loc": {"x": x}}}}
                return {k: lift(x, False) for k, x in t.items()}
            return [lift(x, False) for x in t] if isinstance(t, list) else t
        r = v["r"]
        v["r"] = {"use": {"o": lift(r["use"]["o"], True)}} if "use" in r else lift(r, False)
        out = {"assign": v}
        for x, o in reversed(reads):
            out = {"assign": {"p": {"loc": {"x": x}}, "r": {"use": {"o": o}}, "rest": out}}
        return out
    return {k: hoist(x, types, count) for k, x in s.items()}


# ---- functions ----

class Fn:
    def __init__(self, name, sig, body, fns, loops):
        self.name, self.sig, self.body, self.fns, self.loops = name, sig, body, fns, loops
        if sig["typeParams"] or sig["results"]:
            raise Unsupported("type parameters and logical results")
        self.names = Names()
        self.generic = [(self.names(x), a) for x, a in sig["generic"]]
        self.params = [(self.names(x), x, mode, t) for x, (mode, t) in ((p[0], p[1]) for p in sig["params"])]
        if any(mode == "mut" for _, _, mode, _ in self.params):
            raise Unsupported("&mut parameters")
        self.fresh = 0

    # -- shared by the model and the proof: values of operands --

    def term(self, t):
        return show(t, self.names, (), lambda v, go: model_form(v, go))

    def lty(self, a, how=None):
        """A logical type (`{"ty": {"type": t}}`)."""
        kind, v = node(a)
        if kind != "ty":
            raise Unsupported("a variable of a runtime type's logical value")
        return (how or self.term)(v["type"])

    def const(self, c):
        kind, v = node(c)
        if kind == "bool":
            return str(v["value"]).lower()
        if kind == "int" and not v["signed"] and v["width"] in INT:
            return f"({INT[v['width']]}.lit {v['value']})"
        raise Unsupported(f"the constant {json.dumps(c)}")

    def local(self, p):
        kind, v = node(p)
        if kind != "loc":
            raise Unsupported(f"the place form `{kind}`")
        return v["x"]

    def operand(self, o, env):
        kind, v = node(o)
        if kind == "const":
            return self.const(v["c"])
        return env[self.local(v["p"])]

    def argument(self, a, env):
        kind, v = node(a)
        if kind == "val":
            return self.operand(v["o"], env)
        if kind == "shr":
            return env[self.local(v["p"])]
        raise Unsupported(f"the argument form `{kind}`")

    CMP = {"eq": "Nat.beq {a}.1 {b}.1", "ne": "Bool.not (Nat.beq {a}.1 {b}.1)", "le": "Nat.ble {a}.1 {b}.1",
           "ge": "Nat.ble {b}.1 {a}.1", "lt": "Nat.ble (Nat.succ {a}.1) {b}.1", "gt": "Nat.ble (Nat.succ {b}.1) {a}.1"}
    READ = {"eq": "{a}.1 == {b}.1", "ne": "!({a}.1 == {b}.1)", "le": "Nat.ble {a}.1 {b}.1",
            "ge": "Nat.ble {b}.1 {a}.1", "lt": "Nat.blt {a}.1 {b}.1", "gt": "Nat.blt {b}.1 {a}.1"}

    def compute(self, r, env):
        """What a right-hand side does: ('pure', value), ('get', slice, index,
        proof), ('arith', type, op, a, b, proof) or ('call', function, args, ..)."""
        kind, v = node(r)
        if kind == "use":
            okind, ov = node(v["o"])
            if okind == "copy" and "elem" in ov["p"]:
                e = ov["p"]["elem"]
                return ("get", env[self.local(e["p"])], self.operand(e["index"], env), e["proof"])
            return ("pure", self.operand(v["o"], env))
        if kind == "variant":
            head, t = node(v["ty"])
            if head == "named" and t["name"] in ("std::option::Option", "foundation::option::Option"):
                inner = " ".join(self.operand(o, env) for o in v["fields"])
                return ("pure", f"(OptionModel.{v['v']} {ty(t['args'][0])}{' ' + inner if inner else ''})")
        if kind == "len":
            return ("pure", f"(len {env[self.local(v['p'])]})")
        if kind != "call":
            raise Unsupported(f"the right-hand side `{kind}`")
        callee = v["f"]["callee"]
        if "fn" not in callee or v["f"]["types"] or v["apart"]:
            raise Unsupported("a call of a trait member or a generic function")
        g = callee["fn"]["g"]
        args = [self.argument(a, env) for a in v["args"]]
        proofs = [a["term"]["t"] for a in v["largs"]]
        sig = self.fns.get(g) or prim(g)
        if "intrinsic" not in sig or not sig["intrinsic"]:
            return ("call", g, args, v["f"]["indices"], proofs, v["binds"])
        op, w = node(sig["intrinsic"]) if isinstance(sig["intrinsic"], dict) else (sig["intrinsic"], None)
        if op in ("cmp", "arith") and ty(sig["params"][0][1][1]) not in INT.values():
            raise Unsupported("a binary operation on `bool`")
        if op == "cmp":
            return ("cmp", w["op"], *args)
        if op == "not" and len(args) == 1:
            return ("not", args[0])
        if op == "arith" and w["mode"] == "proved" and w["op"] in ("add", "sub", "mul", "div", "rem"):
            return ("arith", ty(sig["params"][0][1][1]), w["op"], *args, proofs[0])
        raise Unsupported(f"the operation {json.dumps(sig['intrinsic'])}")

    def call(self, g, args):
        fuel = " fuel" if g in self.loops else ""
        return " ".join([constant(g) + fuel] + args)

    # -- the running function --

    def model(self, s, env, ret, joins, loops, ind):
        """The lines of a `do` block that runs `s`."""
        out, pad, env = [], "  " * ind, dict(env)
        while True:
            kind, v = node(s)
            if kind in ("endE", "clear", "var", "letE"):
                s = v["rest"]
            elif kind == "assign":
                x = self.local(v["p"])
                step = self.compute(v["r"], env)
                name = self.names(x)
                if step[0] in ("pure", "cmp", "not"):
                    value = (step[1] if step[0] == "pure" else f"(!{step[1]})" if step[0] == "not"
                             else "(" + self.READ[step[1]].format(a=step[2], b=step[3]) + ")")
                    if x.startswith("$t"):
                        env[x] = value  # a temporary is read once, so it is written where it is read
                    else:
                        out.append(f"{pad}let {name} := {value}")
                        env[x] = name
                else:
                    run = {"get": lambda: f"get {step[1]} {step[2]}",
                           "arith": lambda: f"{step[1]}.{step[2]} {step[3]} {step[4]}",
                           "call": lambda: self.call(step[1], step[2])}[step[0]]()
                    out.append(f"{pad}let {name} ← {run}")
                    env[x] = name
                s = v["rest"]
            elif kind == "case":
                arms = {a[0]: a[1][1] for a in v["arms"]}
                if set(arms) != {"true", "false"}:
                    raise Unsupported("match on an enum")
                out.append(f"{pad}if {self.operand(v['o'], env)} then")
                out += self.model(arms["true"], env, ret, joins, loops, ind + 1)
                out.append(f"{pad}else")
                out += self.model(arms["false"], env, ret, joins, loops, ind + 1)
                return out
            elif kind == "join":
                listed = [l[0] for l in v["listed"]]
                j = self.names(v["j"])
                inner = dict(env, **{x: self.names(x) for x in listed})
                binders = " ".join(f"({self.names(x)} : {self.types[x]})" for x in listed) or "(_ : Unit)"
                out.append(f"{pad}let {j} := fun {binders} => do")
                out += self.model(v["body"], inner, ret, joins, loops, ind + 1)
                joins = dict(joins, **{v["j"]: listed})
                s = v["rest"]
            elif kind == "jump":
                values = " ".join(env[x] for x in joins[v["j"]]) or "()"
                return out + [f"{pad}{self.names(v['j'])} {values}"]
            elif kind == "loop":
                heads, exits = [l[0] for l in v["listed"]], [l[0] for l in v["exitListed"]]
                tup = lambda xs, e: tuple_of([e[x] for x in xs])
                own = {x: self.names(x) for x in heads + exits}
                out.append(f"{pad}loop fuel {tup(heads, env)}")
                out.append(f"{pad}  (fun {tup(heads, own)} => do")
                up = {l: ("again", r) for l, (_, r) in loops.items()}
                nested = {l: (h, e, lambda t, w=w: f".done ({w(t)})") for l, (h, e, w) in loops.items()}
                nested[v["l"]] = (heads, exits, lambda t: t)
                done = lambda t: f".done {ret(t)}" if ret(t).startswith("(") or " " not in ret(t) else f".done ({ret(t)})"
                out += self.model(v["body"], dict(env, **own), done, {}, nested, ind + 2)
                out[-1] += ")"
                out.append(f"{pad}  (fun {tup(exits, own)} => do")
                out += self.model(v["rest"], dict(env, **own), ret, joins, loops, ind + 2)
                out[-1] += ")"
                return out
            elif kind in ("continue", "break"):
                heads, exits, wrap = loops[v["l"]]
                xs, word = (heads, ".again") if kind == "continue" else (exits, ".exit")
                return out + [f"{pad}return {wrap(word + ' (' + ', '.join(env[x] for x in xs) + ')')}"]
            elif kind == "ret":
                return out + [f"{pad}return {ret(self.operand(v['o'], env))}"]
            else:
                raise Unsupported(f"the statement `{kind}`")

    def find_types(self, s):
        """The type of every local, for the binders of join points."""
        self.types = {x: ty(t) for _, x, _, t in self.params}

        def walk(t):
            if isinstance(t, dict):
                if "var" in t and isinstance(t["var"], dict) and "rest" in t["var"]:
                    self.types[t["var"]["x"]] = ty(t["var"]["ty"])
                for k in t.values():
                    walk(k)
            elif isinstance(t, list):
                for k in t:
                    walk(k)
        walk(s)

    # -- the proof --

    def proof(self, s, env, post, joins, loops, ind):
        out, pad, env = [], "  " * ind, dict(env)
        n = self.names

        def binders(listed, params):
            """The variables and facts a join point or a loop state brings."""
            return [(n(l[1]), l[0]) for l in listed], [(n(x), self.lty(a)) for x, a in params]

        while True:
            kind, v = node(s)
            if kind in ("endE", "clear", "var"):
                s = v["rest"]
            elif kind == "letE":
                if not v["x"].startswith("$end."):
                    out.append(f"{pad}let {n(v['x'])} : {self.lty(v['ty'])} :=\n{pad}  {self.term(v['value'])}")
                s = v["rest"]
            elif kind == "assign":
                x, step = self.local(v["p"]), self.compute(v["r"], env)
                if step[0] in ("get", "arith", "call"):
                    after = self.model(v["rest"], dict(env, **{x: n(x)}), self.ret, joins, self.nest, 0)
                    if after == [f"return {n(x)}"]:
                        out.append(f"{pad}Sat.last <|")
                if step[0] == "pure" and "call" not in v["r"]:
                    env[x] = step[1]
                elif step[0] == "get":
                    slice_, i, pf = step[1:]
                    pf = self.term(pf)
                    out.append(f"{pad}Sat.get {pf} <|")
                    out.append(f"{pad}let {n(x)} : {self.types[x]} := List.get {self.types[x]} {slice_}.1 {i}.1 {pf}")
                    env[x] = n(x)
                else:
                    r = n(f"%{self.fresh}")
                    self.fresh += 1
                    if step[0] == "pure":
                        out.append(f"{pad}let {r} : {self.types[x]} := {step[1]}")
                    elif step[0] == "not":
                        out.append(f"{pad}let {r} : Bool := Bool.not {step[1]}")
                    elif step[0] == "cmp":
                        out.append(f"{pad}let {r} : Bool := {self.CMP[step[1]].format(a=step[2], b=step[3])}")
                    elif step[0] == "arith":
                        t, op, a, b, pf = step[1:]
                        pf = self.term(pf)
                        value = {"add": f"sum {a} {b} {pf}", "sub": f"difference {a} {b}",
                                 "div": f"quotient {a} {b}", "rem": f"remainder {a} {b}", "mul": f"product {a} {b} {pf}"}[op]
                        out.append(f"{pad}Sat.arith ({t}.{op}_ok {a} {b} {pf}) <|")
                        out.append(f"{pad}let {r} : {t} := {t}.{value}")
                    else:
                        g, args, indices, needs, binds = step[1:]
                        fuel = ["fuel"] if g in self.loops else []
                        given = " ".join([constant(g) + "_ok"] + [self.term(t) for t in indices] + args
                                         + [self.term(t) for t in needs] + fuel)
                        out.append(f"{pad}Sat.call ({given}) fun {r} given =>")
                        out += unpack(pad, "given", [n(b) for b in binds])
                    env[x] = r
                s = v["rest"]
            elif kind == "case":
                arms = {a[0]: a[1][1] for a in v["arms"]}
                c, h = self.operand(v["o"], env), n(v["h"])
                out.append(f"{pad}Sat.cond")
                for value in ("true", "false"):
                    out.append(f"{pad}  (fun ({h} : {c} = {value}) =>")
                    out += self.proof(arms[value], env, post, joins, loops, ind + 2)
                    out[-1] += ")"
                return out
            elif kind == "join":
                (ys, fs), j = binders(v["listed"], v["params"]), n(v["j"])
                inner = dict(env, **{x: y for y, x in ys})
                # the rest is checked before the body, which is how Core numbers results
                after = dict(joins, **{v["j"]: [x for _, x in ys]})
                rest = self.proof(v["rest"], env, post, after, loops, ind)
                run = "\n".join(self.model(v["body"], inner, self.ret, joins, self.nest, ind + 2))
                takes = [(y, self.types[x]) for y, x in ys] or [("_", "Unit")]
                arrow = " → ".join([t for _, t in takes] + [f"Run {self.returns}"])
                out.append(f"{pad}let {j} : {arrow} := fun {' '.join(y for y, _ in takes)} => do\n{run}")
                bound = " ".join(f"({y} : {self.types[x]})" for y, x in ys) + " " + " ".join(f"({y} : {a})" for y, a in fs)
                out.append(f"{pad}have {j}_ok : ∀ {bound},\n{pad}    ({j} {' '.join(y for y, _ in ys) or '()'}).Sat {post} :=")
                out.append(f"{pad}  fun {' '.join([y for y, _ in ys] + [y for y, _ in fs])} =>")
                out += self.proof(v["body"], inner, post, joins, loops, ind + 2)
                return out + rest
            elif kind == "jump":
                values = [env[x] for x in joins[v["j"]]] + [self.term(a["term"]["t"]) for a in v["args"]]
                return out + [f"{pad}{n(v['j'])}_ok {' '.join(values)}"]
            elif kind == "loop":
                if loops:
                    raise Unsupported("a loop in a loop")
                hs, hf = binders(v["listed"], v["params"])
                es, ef = binders(v["exitListed"], v["exitParams"])
                tup = lambda ys: tuple_of([y for y, _ in ys])
                state = lambda ys: " × ".join(self.types[x] for _, x in ys) or "Unit"
                conj = lambda fs: " ∧\n".join(f"{pad}      {a}" for _, a in fs) or f"{pad}      True"
                head, left = n("head"), n("left")
                out.append(f"{pad}let {head} : {state(hs)} → Prop := fun {tup(hs)} =>\n{conj(hf)}")
                out.append(f"{pad}let {left} : {state(es)} → Prop := fun {tup(es)} =>\n{conj(ef)}")
                inits = pack([self.term(a["term"]["t"]) for a in v["inits"]])
                out.append(f"{pad}Sat.loop {head} {left} {inits}")
                body = dict(env, **{x: y for y, x in hs})
                out.append(f"{pad}  (fun {tup(hs)} facts =>")
                out += unpack(pad + "    ", "facts", [y for y, _ in hf])
                saved, self.ret, self.nest = (self.ret, self.nest, self.returns), lambda t: f"(.done {t})", {
                    v["l"]: ([x for _, x in hs], [x for _, x in es], lambda t: t)}
                self.returns = f"(Turn ({state(hs)}) ({state(es)}) {self.returns})"
                out += self.proof(v["body"], body, f"(Turn.Post {head} {left} {post})", {}, {v["l"]: ([x for _, x in hs], [x for _, x in es])}, ind + 2)
                self.ret, self.nest, self.returns = saved
                out[-1] += ")"
                out.append(f"{pad}  (fun {tup(es)} facts =>")
                out += unpack(pad + "    ", "facts", [y for y, _ in ef])
                out += self.proof(v["rest"], dict(env, **{x: y for y, x in es}), post, joins, loops, ind + 2)
                out[-1] += ")"
                return out
            elif kind in ("continue", "break"):
                return out + [f"{pad}Sat.ret {pack([self.term(a['term']['t']) for a in v['args']])}"]
            elif kind == "ret":
                return out + [f"{pad}Sat.ret {pack([self.term(a['term']['t']) for a in v['gives']])}"]
            elif kind == "absurd":
                return out + [f"{pad}absurd {self.term(v['t'])} id"]
            else:
                raise Unsupported(f"the statement `{kind}`")

    def source(self):
        self.find_types(self.body)
        self.body = hoist(self.body, self.types, [0])
        n, out = self.names, []
        env = {x: name for name, x, _, _ in self.params}
        result = ty(self.sig["ret"]["owned"]["ty"])
        params = "".join(f" ({name} : {ty(t)})" for name, _, _, t in self.params)
        fuel = " (fuel : Nat)" if self.name in self.loops else ""
        c = constant(self.name)
        out.append(f"def {c}{fuel}{params} : Run {result} := do")
        out += self.model(self.body, env, lambda t: t, {}, {}, 1)
        read = lambda a: self.lty(a, Reader(n))
        generic = "".join(f" ({x} : {read(a)})" for x, a in self.generic)
        needs = "".join(f"\n    ({n(p['name'])} : {read(p['ty'])})" for p in self.sig["needs"])
        r = n(self.sig["result"])
        gives = " ∧\n      ".join(read(a) for _, a in self.sig["gives"]) or "True"
        fuel = "\n    (fuel : Nat)" if self.name in self.loops else ""
        out.append(f"\ntheorem {c}_ok{generic}{params}{needs}{fuel} :")
        call = " ".join([c] + (["fuel"] if fuel else []) + [name for name, _, _, _ in self.params])
        out.append(f"    ({call}).Sat fun ({r} : {result}) =>\n      {gives} :=")
        out.append(f"  let post : {result} → Prop := fun ({r} : {result}) =>\n      {gives}")
        self.ret, self.nest, self.returns = (lambda t: t), {}, result
        out += self.proof(self.body, env, "post", {}, {}, 1)
        return "\n".join(out)


def tuple_of(xs):
    return xs[0] if len(xs) == 1 else "(" + ", ".join(xs) + ")"


def pack(ts):
    return "trivial" if not ts else ts[0] if len(ts) == 1 else "⟨" + ", ".join(ts) + "⟩"


def unpack(pad, from_, names):
    """Name the parts of a conjunction."""
    out, path = [], from_
    for i, x in enumerate(names):
        last = i == len(names) - 1
        out.append(f"{pad}let {x} := {path}{'' if last else '.1'}")
        path += ".2"
    return out


def prim(g):
    """The signature of an operation the dump names but does not declare."""
    parts = g.lstrip("$").split(".")
    widths = {"u8": 8, "u16": 16, "u32": 32, "u64": 64, "usize": 64}
    if not g.startswith("$") or parts[-1] not in widths:
        raise Unsupported(f"a call of `{g}`, from another crate")
    t = {"int": {"width": widths[parts[-1]], "signed": False}}
    op = {"cmp": {"op": parts[0]}} if len(parts) == 3 else {"arith": {"op": parts[0], "mode": parts[1]}}
    return {"intrinsic": op, "params": [["a", ["val", t]], ["b", ["val", t]]]}


def has_loop(t):
    if isinstance(t, dict):
        return "loop" in t or any(has_loop(x) for x in t.values())
    return isinstance(t, list) and any(has_loop(x) for x in t)


def callees(t, acc):
    if isinstance(t, dict):
        if "callee" in t and "fn" in t["callee"]:
            acc.add(t["callee"]["fn"]["g"])
        for x in t.values():
            callees(x, acc)
    elif isinstance(t, list):
        for x in t:
            callees(x, acc)
    return acc


def spec(program, source):
    """What each logical function the contracts reach means, one equation each."""
    parameters = {m[1]: re.findall(r"(\w+): ", m[2])
                  for m in re.finditer(r"logic fn (\w+)\(([^@]*?)\)", source)}
    out = ["\n/-! ## What the logical functions mean -/\n"]
    for d in program["definitions"]:
        prefix = "$unfold equation "
        if d["name"].startswith(prefix):
            f = d["name"][len(prefix):]
            out.append(Reader(Names()).equation(d, parameters.get(f.split("::")[-1], [])) + "\n")
    return out


def crate(program, source=""):
    """The Lean text of one crate: its logic, then its functions, callees first."""
    fns = {name: sig for name, sig in program["fns"]}
    bodies = {name: body for name, body in program["bodies"]}
    if program["inductives"]:
        raise Unsupported("logical types of the crate's own")
    for f in bodies:
        if f.split("::")[0] == f.split("::")[-1]:
            raise Unsupported(f"a function named as its crate, `{f}`, which Lean would read in two ways")
    loops = {f for f in bodies if has_loop(bodies[f])}
    while more := {f for f in bodies if f not in loops and callees(bodies[f], set()) & loops}:
        loops |= more
    out = ["/-! ## The logical functions and lemmas, as Core stored them -/\n"]
    out += [definition(d) for d in program["definitions"]]
    out += spec(program, source)
    out.append("/-! ## The running functions, and what is proved of each -/\n")
    seen = set()

    def visit(f, above=()):
        if f in above:
            raise Unsupported("recursion")
        if f in bodies and f not in seen:
            for g in sorted(callees(bodies[f], set())):
                visit(g, above + (f,))
            seen.add(f)
            out.append(Fn(f, fns[f], bodies[f], fns, loops).source() + "\n")
    for f in bodies:
        visit(f)
    return "\n".join(out)


HEAD = """import Proverb.Run
import Proverb.LinearCertificate

-- Generated by export.py. Do not edit.

set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 100000
namespace Proverb
"""


def main(core, source):
    print(HEAD)
    print(crate(json.load(open(core))["program"], open(source).read()))
    print("end Proverb")


if __name__ == "__main__":
    try:
        main(*sys.argv[1:3])
    except Unsupported as e:
        sys.exit(f"not covered by this exporter: {e}")

"""Core's logical terms as a person would write them in Lean.

Used for the parts of an export a person reads: what each function is
proved to do, and what each logical function in that statement means.
"""
from terms import Unsupported, constant, node, show

OPS = {"Nat.add": "+", "Nat.sub": "-", "Nat.mul": "*", "Nat.le": "≤", "And": "∧", "Or": "∨"}
# the constructors of the types whose case analysis is written as `match`:
# how many fields each has, and which of them is the type itself
CASES = {"List.rec": [("Nil", 0, None), ("Cons", 2, 1)],
         "std::option::Option.model.rec": [("Some", 1, None), ("None", 0, None)],
         "foundation::option::Option.model.rec": [("Some", 1, None), ("None", 0, None)]}


def app(t):
    args = []
    while "app" in t:
        a = t["app"]
        args.append(a["arg"] if "arg" in a else a["a"])
        t = a["fn"] if "fn" in a else a["f"]
    return t, args[::-1]


def apply(f, args):
    for a in args:
        kind, v = node(f)
        f = put(v["body"], a) if kind == "lam" else {"app": {"fn": f, "arg": a}}
    return f


def name_of(t):
    kind, v = node(t)
    return v["name"] if kind in ("const", "constant") else None


def index(v):
    return v["index"] if "index" in v else v["i"]


def put(t, a, d=0):
    """`t` with its bound variable `d` replaced by `a`, which has no loose ones."""
    kind, v = node(t)
    if kind == "bound":
        i = index(v)
        return a if i == d else {"bound": {"index": i - 1}} if i > d else t
    if kind in ("lam", "pi"):
        return {kind: {"domain": put(v["domain"], a, d), "body": put(v["body"], a, d + 1)}}
    if kind == "app":
        f, x = (v["fn"], v["arg"]) if "fn" in v else (v["f"], v["a"])
        return {"app": {"fn": put(f, a, d), "arg": put(x, a, d)}}
    if kind in ("isBool", "model"):
        return {kind: dict(v, t=put(v["t"], a, d))}
    return t


def mentions(t, i):
    kind, v = node(t)
    if kind == "bound":
        return index(v) == i
    if kind in ("lam", "pi"):
        return mentions(v["domain"], i) or mentions(v["body"], i + 1)
    if kind == "app":
        f, args = app(t)
        return mentions(f, i) or any(mentions(a, i) for a in args)
    return kind in ("isBool", "model") and mentions(v["t"], i)


class Reader:
    def __init__(self, names):
        self.names, self.fresh, self.inside = names, 0, None

    def var(self, hint):
        self.fresh += 1
        return {"var": {"x": f"{hint}{self.fresh}"}}

    def __call__(self, t):
        kind, v = node(t)
        if kind == "app":
            return self.application(*app(t))
        if kind == "pi":
            if not mentions(v["body"], 0):
                if name_of(v["body"]) == "False":
                    return f"(¬ {self(v['domain'])})"
                return f"({self(v['domain'])} → {self(put(v['body'], v['domain']))})"
            x = self.var("h" if self.is_fact(v["domain"]) else "k")
            return f"(∀ {self(x)} : {self(v['domain'])}, {self(put(v['body'], x))})"
        if kind == "lam":
            x = self.var("x")
            return f"(fun {self(x)} : {self(v['domain'])} => {self(put(v['body'], x))})"
        if kind == "isBool":
            return f"({self(v['t'])} = {str(v['value']).lower()})"
        if kind == "model":
            return model_form(v, self)
        return show(t, self.names)

    def is_fact(self, t):
        return name_of(app(t)[0]) in ("Nat.le", "Eq", "And", "Or")

    def application(self, f, args):
        if "lam" in f:
            return self(apply(f, args))
        n = name_of(f)
        if n == "Nat.succ":
            return f"({self(args[0])} + 1)"
        if n == "Nat.le" and name_of(app(args[0])[0]) == "Nat.succ":
            return f"({self(app(args[0])[1][0])} < {self(args[1])})"
        if n in OPS and len(args) == 2:
            return f"({self(args[0])} {OPS[n]} {self(args[1])})"
        if n == "Eq":
            return f"({self(args[1])} = {self(args[2])})"
        if n == "PSigma.fst" and len(args) == 3:
            return f"{self(args[2])}.1"
        if n == "PSigma" and name_of(args[0]) == "Nat" and (name_of(args[1]) or "").endswith(".fits"):
            return name_of(args[1])[:-5].upper()
        if n == "Bool.rec" and len(args) >= 4 and name_of(app(args[3])[0]) == "Nat.beq":
            a, b = app(args[3])[1]
            no, yes = (self(apply(m, args[4:])) for m in args[1:3])
            return f"(if {self(a)} = {self(b)} then {yes} else {no})"
        if n in CASES:
            return self.match(CASES[n], args)
        return "(" + " ".join([self(f)] + [self(a) for a in args]) + ")"

    def match(self, ctors, args):
        minors, major, rest = args[2:2 + len(ctors)], args[2 + len(ctors)], args[3 + len(ctors):]
        arms = []
        for (ctor, fields, again), minor in zip(ctors, minors):
            xs = [self.var("x") for _ in range(fields)]
            given = list(xs)
            if again is not None:
                # what recursion on that field gives: the function itself, on it
                f, before = self.inside
                m = len(rest)
                others = iter({"bound": {"index": m - 1 - i}} for i in range(m))
                on = f
                for a in before:
                    on = {"app": {"fn": on, "arg": xs[again] if a == major else next(others)}}
                for _ in rest:
                    on = {"lam": {"domain": {"constant": {"name": "Nat", "levels": []}}, "body": on}}
                given.append(on)
            pattern = " ".join([f".{ctor}", "_"] + [self(x) for x in xs])
            arms.append(f"| {pattern} => {self(apply(minor, given + rest))}")
        return f"(match {self(major)} with\n      " + "\n      ".join(arms) + ")"

    def equation(self, d, parameters):
        """The defining equation of a logical function, as a Lean theorem with its proof."""
        t, xs, binders = d["type"], [], []

        def bind(domain):
            x = {"var": {"x": parameters[len(xs)] if len(xs) < len(parameters) else f"x{len(xs)}"}}
            binders.append(f"({self(x)} : {self(domain)})")
            xs.append(x)
            return x
        while "pi" in t:
            t = put(t["pi"]["body"], bind(t["pi"]["domain"]))
        _, (_, left, right) = app(t)
        # a recursive function's equation is between functions
        while "lam" in right:
            x = bind(right["lam"]["domain"])
            left, right = {"app": {"fn": left, "arg": x}}, apply(right, [x])
        self.inside = app(left)
        f = constant(name_of(self.inside[0]))
        proof, (head, args) = [f"rw [{f}.unfold]"], app(right)
        if name_of(head) in CASES:
            major = args[2 + len(CASES[name_of(head)])]
            proof.append(f"cases {self(major)} <;> first | rfl | exact Proverb.if_eq ..")
        elif name_of(head) == "Bool.rec":
            proof.append("exact Proverb.if_eq ..")
        else:
            proof = [f"exact {f}.unfold .."]
        return (f"theorem {f}_is {' '.join(binders)} :\n    {self(left)} =\n      {self(right)} := by\n  "
                + "; ".join(proof))


def model_form(v, go):
    """`model t : R`, the logical value a runtime value stands for."""
    head, args = app(v["r"])
    if name_of(head) in ("std::option::Option.model", "foundation::option::Option.model") and name_of(args[0]) == "Nat":
        return f"(OptionModel.map (·.1) {go(v['t'])})"
    raise Unsupported("the logical value of this type")

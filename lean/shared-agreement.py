"""Compare generated source, shared-stage verdicts, and compiler Core."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import json
import os
from pathlib import Path
import random
import re
import runpy
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory, TemporaryFile
import time


LEAN = Path(__file__).resolve().parent
ROOT = LEAN.parent
FIXTURES = LEAN / "Reference" / "finish"
SEED = 1004
DROP = """impl Drop for R {
    type Needs = (); type NeedsMut = (); type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
"""
SWAP = "use std::mem::swap;\n"
NEEDS = "needs(@(i < 4), @(j < 4), @(i !== j))"
NO_CORE_CONTROL = "fifth/loop_drop_local.prvb"
COMPILER_BODIES = (
    ("review/twodrops.prvb", "f"),
    ("fifth/ret_field_drop.prvb", "run"),
    (NO_CORE_CONTROL, "run"),
    ("joins/nested_swap.prvb", "run"),
    ("joins/different.prvb", "run"),
    ("joins/both_lets.prvb", "run"),
    ("fifth/let_call_ok.prvb", "run"),
    ("fifth/ret_field_plain.prvb", "run"),
    ("baseline/core-semantics/typed-integer-boundaries.accept.prvb", "minimum"),
    ("fifth/let_call_moves.prvb", "run"),
    ("fifth/let_call_loop.prvb", "run"),
)


def command(args, cwd=ROOT):
    subprocess.run(args, cwd=cwd, check=True)


def environment():
    env = os.environ.copy()
    env.setdefault("XDG_CACHE_HOME", str(LEAN / ".lake" / "shared-agreement-cache"))
    env["PROVERB_DAEMON_IDLE"] = "0"
    return env


def compiler(args, path, core=False):
    flag = "--core" if core else "--json"
    return subprocess.run(
        [args.proverb, "elab", flag, path], cwd=ROOT, env=environment(), text=True,
        capture_output=True, timeout=60,
    )


def compiler_verdict(args, path):
    try:
        result = compiler(args, path)
    except subprocess.TimeoutExpired:
        return {"verdict": "unavailable", "detail": ["compiler timeout"]}
    if not result.returncode:
        return {"verdict": "accept", "detail": []}
    codes = set()
    for line in (result.stdout + "\n" + result.stderr).splitlines():
        try:
            value = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(value, dict) and value.get("severity", "error") == "error":
            if code := value.get("code"):
                codes.add(code)
    if not codes or any(code.startswith("P09") for code in codes):
        detail = sorted(codes) or result.stderr.splitlines()[:1]
        return {"verdict": "unavailable", "detail": detail}
    return {"verdict": "reject", "detail": sorted(codes)}


def inspect_bodies(args, work):
    candidates, errors = [], {}
    for name, function in COMPILER_BODIES:
        result = compiler(args, FIXTURES / name, core=True)
        if result.returncode:
            errors[name] = {"fixture": name, "name": function, "kernel": "unavailable",
                            "detail": result.stderr.strip()}
            continue
        program = json.loads(result.stdout)["program"]
        names = [full for full, _ in program["bodies"] if full.rsplit("::", 1)[-1] == function]
        if len(names) != 1:
            errors[name] = {"fixture": name, "name": function, "kernel": "unavailable",
                            "detail": f"expected one exported body, found {names}"}
            continue
        candidates.append({"fixture": name, "name": names[0], "program": program})
    lib, selected, report = (work / n for n in ("library.json", "bodies.json", "kernel.json"))
    command([args.xtask, "shared-library", lib])
    selected.write_text(json.dumps(candidates))
    command(["lake", "env", "lean", "--run", "SharedCompilerBodiesMain.lean", lib,
             lib.with_suffix(".terms"), lib.with_suffix(".proof.json"), selected, report], LEAN)
    checks = {row["fixture"]: row for row in json.loads(report.read_text())}
    return [(checks | errors)[name] for name, _ in COMPILER_BODIES]


@dataclass(frozen=True)
class Statement:
    text: str
    arms: tuple = ()

    def lines(self, depth):
        pad = "    " * depth
        if not self.arms:
            return [pad + self.text]
        lines = [pad + self.text + " {"]
        for index, arm in enumerate(self.arms):
            if index:
                lines.append(pad + "} else {")
            for statement in arm:
                lines.extend(statement.lines(depth + 1))
        return lines + [pad + "}"]


class Grow:
    def __init__(self, rng):
        self.rng = rng
        self.scalar = rng.choice(("u32", "u8", "i8", "i16", "i32", "i64"))
        self.result = rng.choice(("()", self.scalar, self.scalar, "bool"))
        self.record = rng.random() < .75
        self.drop = self.record and rng.random() < .55
        self.echo = rng.random() < .8
        self.sink = rng.random() < .7
        self.array = self.scalar == "u32" or rng.random() < .45
        self.distinct = rng.random() < .9
        self.next_local = 0
        self.remaining = rng.randint(4, 11)

    def literal(self, ty):
        if ty == "bool":
            return self.rng.choice(("true", "false"))
        if ty == "()":
            return "()"
        width, signed = int(ty[1:]), ty.startswith("i")
        first = -(1 << (width - 1)) if signed else 0
        last = (1 << (width - signed)) - 1
        return f"{self.rng.choice((first, last, self.rng.randrange(16)))}{ty}"

    def expr(self, ty, live):
        options = [self.literal(ty)]
        options += [x for x, sort in live.items() if sort == ty]
        if ty == self.scalar:
            options += [x + ".n" for x, sort in live.items() if sort == "R"]
        return self.rng.choice(options)

    def bad_expr(self, ty, live):
        moved = [x for x, sort in live.items() if sort is None]
        if moved and self.rng.random() < .5:
            return self.rng.choice(moved)
        if ty.startswith("i") and self.rng.random() < .55:
            limit = 1 << (int(ty[1:]) - 1)
            return f"{self.rng.choice((-limit - 1, limit))}{ty}"
        return self.literal(self.scalar if ty == "bool" else "bool")

    def binding(self, ty, expr, live):
        name = f"v{self.next_local}"
        self.next_local += 1
        live[name] = ty
        return Statement(f"let {name} = {expr};")

    def branch(self, live, depth, in_loop):
        ends = []
        arms = []
        for _ in range(1 + (self.rng.random() < .55)):
            inner = dict(live)
            arms.append(self.block(inner, depth + 1, in_loop, self.rng.randint(1, 4)))
            ends.append(inner)
        for name in live:
            if any(end[name] is None for end in ends):
                live[name] = None
        condition = self.expr("bool", live)
        # The fragment lowers condition names rather than boolean literals.
        if condition in ("true", "false"):
            condition = self.rng.choice(("c", "d"))
        return Statement(f"if {condition}", tuple(arms))

    def loop(self, live, depth, in_loop):
        inner = self.block(dict(live), depth + 1, True, self.rng.randint(1, 4))
        moved = set()

        def leave():
            arm = []
            choices = [x for x, ty in live.items() if ty == "R"]
            if not in_loop and choices and self.rng.random() < .37:
                name = self.rng.choice(choices)
                moved.add(name)
                if self.sink and self.rng.random() < .65:
                    arm.append(Statement(f"consume({name});"))
                else:
                    arm.append(self.binding("R", name, {}))
            return arm + [Statement("break;")]

        if depth < 2 and self.rng.random() < .7:
            right = (
                leave() if self.rng.random() < .45 else
                [self.rng.choice((Statement("continue;"), Statement(f"return {self.expr(self.result, live)};")))]
            )
            ending = [Statement(f"if {self.rng.choice(('c', 'd'))}", (leave(), right))]
        else:
            ending = leave()
        for name in moved:
            live[name] = None
        return Statement("loop", (inner + ending,))

    def block(self, live, depth, in_loop, size):
        statements = []
        while self.remaining and len(statements) < size:
            self.remaining -= 1
            choice = ["bind", "bind"]
            if self.echo and any(t == self.scalar for t in live.values()):
                choice += ["call"]
            owned = [x for x, ty in live.items() if ty == "R" and not in_loop]
            if owned:
                choice += ["move"] + (["consume"] if self.sink else [])
            if self.array:
                choice += ["swap"]
            if depth < 3:
                choice += ["if", "if"] + (["loop"] if self.remaining > 2 else [])
            action = self.rng.choice(choice)
            wrong = self.rng.random() < .095
            if action == "bind":
                ty = self.rng.choice((self.scalar, self.scalar, "bool"))
                if wrong:
                    statements.append(Statement(f"let v{self.next_local}: {ty} = {self.bad_expr(ty, live)};"))
                    live[f"v{self.next_local}"] = ty
                    self.next_local += 1
                else:
                    statements.append(self.binding(ty, self.expr(ty, live), live))
            elif action == "call":
                actual = "c" if wrong else self.rng.choice([x for x, t in live.items() if t == self.scalar])
                statements.append(self.binding(self.scalar, f"echo({actual})", live))
            elif action in ("move", "consume"):
                name = self.rng.choice(owned)
                operand = self.rng.choice([x for x, ty in live.items() if ty is None] or ["c"]) if wrong else name
                live[name] = None
                statements.append(Statement(f"consume({operand});") if action == "consume" else self.binding("R", operand, live))
            elif action == "swap":
                end = "i" if wrong else "j"
                statements.append(Statement(f"swap(&mut xs[i], &mut xs[{end}]);"))
            elif wrong and self.rng.random() < .25:
                statements += [Statement(f"return {self.expr(self.result, live)};"), Statement(f"let v{self.next_local} = false;")]
                break
            else:
                statements.append(self.branch(live, depth, in_loop) if action == "if" else self.loop(live, depth, in_loop))
        return statements

    def program(self):
        live = {"c": "bool", "d": "bool", "a": self.scalar}
        declarations = []
        if self.record:
            declarations.append(f"struct R {{ n: {self.scalar} }}")
            if self.drop:
                declarations.append(DROP)
            live.update(r="R", s="R")
        if self.echo:
            declarations.append(f"fn echo(a: {self.scalar}) -> {self.scalar} {{ a }}")
        if self.record and self.sink:
            declarations.append("fn consume(r: R) {}")
        params = [f"{x}: {t}" for x, t in live.items()]
        needs = ""
        if self.array:
            declarations.append(SWAP)
            params += ["xs: &mut [u32; 4]", "i: usize", "j: usize"]
            needs = NEEDS if self.distinct else "needs(@(i < 4), @(j < 4))"
        body = self.block(live, 0, False, self.rng.randint(2, 8))
        if self.rng.random() < .25:
            arms = tuple([Statement(self.expr(self.result, live))] for _ in range(2))
            body.append(Statement(f"if {self.rng.choice(('c', 'd'))}", arms))
        elif self.result != "()":
            # Scalar calls in tail position are a separate lowering from binding a call.
            value = self.expr(self.result, live)
            if self.echo and self.result == self.scalar and value in live and self.rng.random() < .3:
                value = f"echo({value})"
            body.append(Statement(value))
        if self.rng.random() < .25:
            edit_block(self.rng, body)
        head = f"fn run({', '.join(params)}) -> {self.result} {needs}"
        declarations.extend(Statement(head, (body,)).lines(0))
        return "\n".join(declarations) + "\n"


LOCAL = re.compile(r"\bv\d+\b")


def edit_block(rng, body):
    blocks = [body]
    for block in blocks:
        blocks.extend(arm for stmt in block for arm in stmt.arms if isinstance(arm, list))
    block = rng.choice([block for block in blocks if block])
    index = rng.randrange(len(block))
    op = rng.randrange(4)
    if op == 0:
        del block[index]
    elif op == 1 and block[index].text.endswith(";"):
        block.insert(index, block[index])
    elif op == 2 and index + 1 < len(block) and all(s.text.endswith(";") or s.arms for s in block[index:index + 2]):
        block[index], block[index + 1] = block[index + 1], block[index]
    elif op == 3:
        stmt = block[index]
        head, sep, value = stmt.text.partition(" = ")
        if not sep:
            head, value = "", head
        value = LOCAL.sub(rng.choice(("a", "c", "r")), value, count=1)
        block[index] = Statement(head + sep + value, stmt.arms)


def structural_text(source):
    names = {}
    source = LOCAL.sub(lambda m: names.setdefault(m[0], f"v{len(names)}"), source)
    source = re.sub(r"(?<!\w)-?\d+(?:[ui](?:8|16|32|64|128|size))?\b", "#", source)
    source = re.sub(r"\b[ui](?:8|16|32|64|128|size)\b", "integer", source)
    return "".join(source.split())


UNCOVERED = {
    ("types.primitive", "contract operand types"): "indexed contracts use correctly typed parameters",
    ("types.primitive", "integer type choice"): "generated integers use suffixes or a fixed field or parameter type",
    ("ops.int.neg", "signed negation"): "unsigned literals are nonnegative",
    ("values.element.move", "element can be copied"): "the generator borrows, but does not move array elements",
    ("types.array", "array element type"): "array elements stay u32 through swap",
    ("ops.statement.value", "statement result"): "scalar call results are used or bound",
    ("ops.statement.result", "statement result"): "mutations rarely leave an isolated value in statement position",
    ("types.class.copy", "Copy declaration"): "derived Copy enums only carry scalar payloads",
    ("mod.names.collision", "distinct declarations"): "generated declaration names are fresh",
    ("types.decl.finite", "finite inline records"): "declaration dependencies are acyclic",
    ("values.open.join", "join agreement"): "construction tracks moves and avoids reusing partially moved roots",
    ("values.open.owned", "owned field access"): "generated moves come from owners without a Drop implementation",
    ("values.local", "initialized local"): "each generated let has an initializer",
    ("ops.loop", "loop target"): "generated transfers reside within loops",
}


def aggregate(rng, family):
    """Generate related ownership tests with one varying producer and consumer."""
    pick = rng.choice
    if family == "linear":
        # Keep the enclosing obligation live by returning the owner.
        ty = pick(("u32", "bool", "(u32, bool)"))
        fields = pick(("a: L, b: L", "b: L, a: L"))
        pat = pick(("a: _, ..", "b: _, ..", "..", "a: _, b: _"))
        return (f"#[derive(!Discard)] struct L {{ n: {ty} }}\n"
                f"#[derive(!Discard)] struct Pair {{ {fields} }}\n"
                f"fn f(p: Pair) -> Pair {{ let Pair {{ {pat} }} = p; p }}\n")

    path, other = rng.sample(("a", "b"), 2)
    fields = pick(("a: R, b: R", "b: R, a: R"))
    variants = pick(("A(R, R), B(P), C", "C, B(P), A(R, R)"))
    header = ("struct R { n: u32 }\n" + DROP +
              f"struct P {{ {fields} }}\nstruct Q {{ p: P, c: R }}\nenum E {{ {variants} }}\n"
              "fn eat(_g: R) {}\nfn pair(_p: P) {}\nfn whole(_q: Q) {}\n"
              "fn pass(g: R) -> R { g }\nfn num(x: u32) -> u32 { x }\n")
    arg = pick(("g", "pass(g)", "R { n: num(3) }", "pass(R { n: 4 })"))
    second = pick(("h", "pass(h)", "R { n: 2 }", "g"))
    record = f"P {{ {path}: {arg}, {other}: {second} }}"
    args = "g: R, h: R"
    if family == "borrow_pair":
        left, right = pick(("x", "y")), pick(("x", "y"))
        first, second = pick(("&", "&mut ")), pick(("&", "&mut "))
        return ("struct N { x: u32, y: u32 }\n"
                f"fn call(a: {first}u32, b: {second}u32) {{}}\n"
                f"fn f(n: &mut N) {{ call({first}n.{left}, {second}n.{right}); }}\n")
    if family in ("borrow_refill", "borrow_early"):
        args = "p: &mut P, g: R"
        body = f"eat(p.{path}); "
        if family == "borrow_early":
            args += ", c: bool"
            body += pick(("if c { return; } ", f"if c {{ p.{path} = g; return; }} "))
        body += f"p.{path} = {arg};"
    elif family in ("arm_sibling_overwrite", "loop_sibling_overwrite"):
        args = "p: P, c: bool"
        replace = pick(("R { n: 1 }", "pass(R { n: 2 })"))
        refill = pick(("R { n: 3 }", "R { n: num(4) }"))
        action = f"eat(p.{path}); p.{other} = {replace}; p.{path} = {refill};"
        if family == "arm_sibling_overwrite":
            control = f"if c {{ {action} }} else {{}}"
        else:
            control = f"loop {{ {action} if c {{ break; }} else {{ continue; }} }}"
        body = f"let mut p = p; {control} pair(p);"
    elif family == "build":
        value = pick((record, f"P {{ {path}: {arg} }}", f"P {{ a: {arg}, a: h }}",
                      f"P {{ a: {arg}, extra: h }}"))
        variant = pick((f"E::B({value})", f"E::A({arg}, {second})", f"E::A({arg})"))
        body = f"let e = {variant}; " + pick(("", "eat(g);", "eat(h);"))
    elif family == "nested":
        args += ", q: Q"
        body = f"let mut q = q; eat(q.p.{path}); "
        if rng.getrandbits(1):
            body += f"q.p.{path} = {arg}; "
        body += pick(("whole(q);", "pair(q.p);", "eat(q.c);", f"eat(q.p.{other});",
                      f"eat(q.p.{path});", f"q.p.{other} = {second}; whole(q);"))
    elif family == "assign":
        args += ", p: P"
        body = pick((f"let mut x = h; x = {arg}; eat(x);",
                     f"let mut p = p; p.{path} = {arg}; pair(p);",
                     f"let mut p = p; p = {record}; pair(p);"))
        body += pick(("", " eat(g);", " eat(h);"))
    elif family == "pattern":
        args += ", e: E"
        pat = pick(("a, _", "_, a", "a", "a, _, _"))
        scrutinee = pick(("e", f"E::A({arg}, {second})", f"E::B({record})", "E::C"))
        arms = [f"E::A({pat}) => {{ eat(a); }}", "E::B(p) => { pair(p); }", "E::C => {}"]
        rng.shuffle(arms)
        if rng.randrange(5) == 0:
            arms.pop()
        body = f"match {scrutinee} {{ {', '.join(arms)}, }}"
    elif family in ("arm_build", "loop_build"):
        args += ", c: bool"
        fresh = pick(("R { n: 1 }", "R { n: num(2) }", "pass(R { n: 3 })"))
        action = pick((f"eat(pass({fresh}));", f"let r = {fresh}; eat(r);",
                       f"pair(P {{ {path}: {fresh}, {other}: R {{ n: 4 }} }});",
                       f"let e = E::A({fresh}, R {{ n: 5 }});"))
        if family == "arm_build":
            body = f"if c {{ {action} }} else {{ }}"
        else:
            body = f"loop {{ {action} if c {{ break; }} else {{ }} }}"
    elif family in ("partial_local", "partial_field"):
        local = family == "partial_local"
        root, dest = ("p", "p") if local else ("q", "q.p")
        args += (", p: P" if local else ", q: Q") + ", replacement: P"
        rhs = pick(("replacement", record, f"P {{ {path}: {dest}.{other}, {other}: {arg} }}"))
        body = (f"let mut {root} = {root}; eat({dest}.{path}); {dest} = {rhs}; "
                + ("pair(p);" if local else "whole(q);"))
    elif family == "loop_field":
        header += "struct N { x: u32, y: u32 }\n"
        args += ", c: bool, n: N"
        field = pick(("x", "y"))
        rhs = pick(("1", "num(2)", "n.x", "n.y"))
        leave = pick(("break;", "if c { break; } else { }"))
        body = f"let mut n = n; loop {{ n.{field} = {rhs}; {leave} }} let k = n.{field};"
    elif family == "tuple":
        args += ", t: (R, R)"
        which = rng.randrange(2)
        pat = pick(("x, _", "_, x", "x, _, _"))
        body = pick((f"let ({pat}) = t; eat(x); eat(t.{which});",
                     f"match t {{ ({pat}) => {{ eat(x); }}, }} eat(t.{which});"))
    elif family == "deferred":
        args += ", e: E"
        init = pick(("x = g;", "x = h;", ""))
        again = pick(("", "x = h;"))
        body = ("let x: R; match e { E::A(a, _) => { x = a; }, "
                f"E::B(p) => {{ x = p.{path}; }}, E::C => {{ {init} }}, }} {again} eat(x);")
    elif family == "copy":
        header += "#[derive(Copy)] enum Flag { Off, On(u32) }\n"
        value = pick(("Flag::Off", "Flag::On(num(3))", "Flag::On(g.n)"))
        body = (f"let flag = {value}; match flag {{ Flag::Off => {{}}, Flag::On(x) => {{}}, }} "
                + pick(("let again = flag;", "eat(g);", "eat(h);")))
    elif family == "temporary":
        pat = pick((f"{path}: x, ..", f"{path}: x, {other}: _"))
        body = pick((f"let P {{ {pat} }} = {record}; eat(x);",
                     f"match ({record}) {{ P {{ {pat} }} => {{ eat(x); }}, }}"))
        body += pick(("", " eat(h);", " eat(g);"))
    else:
        args += ", e: E, c: bool"
        use = pick(("eat(g);", "eat(h);", ""))
        alt = pick(("eat(g);", "eat(h);", ""))
        arms = f"E::A(x, _) => {{ eat(x); {use} }}, E::B(_) => {{ {alt} }}, E::C => {{}},"
        if family == "loop":
            body = f"loop {{ match e {{ {arms} }} break; }}"
        else:
            body = f"if c {{ match e {{ {arms} }} }} else {{ {alt} }}"
        body += pick(("", " eat(h);", " eat(g);"))
    return header + f"fn f({args}) {{ {body} }}\n"


def joined_bound(rng, loop, contract):
    length = rng.randint(2, 9)
    initial = rng.randrange(2 * length)
    param = ", k: usize" if contract else ""
    needs = f" needs(@(k < {length}))" if contract else ""
    value = "k" if contract else str(rng.randrange(length + 2))
    assign = f"i = {value};"
    branch = (f"loop {{ {assign} if c {{ break; }} }}" if loop else
              f"if c {{ {assign} }} else {{ {assign} }}")
    return ("fn set(x: &mut u32, v: u32) { *x = v; }\n"
            f"fn f(xs: [u32; {length}], c: bool{param}){needs} {{ "
            f"let mut xs = xs; let mut i = {initial}usize; {branch} set(&mut xs[i], 1); }}\n")


def nested_join(rng, shape):
    initial = rng.randrange(12)
    if shape == "record":
        other = rng.choice([initial, initial + 1])
        return ("struct N { x: u32, y: u32 }\n"
                "fn f(n: N, c: bool, v: u32) { let mut n = n; "
                f"if c {{ n = N {{ x: v, y: {initial} }}; }} "
                f"else {{ n = N {{ x: v, y: {other} }}; }} prove!(n.x === v); }}\n")
    bound = shape.endswith("_bound")
    length = rng.randint(2, 9)
    rhs = "k" if bound else rng.choice(["k", str(rng.randrange(12))])
    assign = f"x = {rhs};"
    inner = f"if d {{ {assign} }} else {{ {assign} }}"
    body = (f"loop {{ {inner} if c {{ break; }} }}" if shape.startswith("loop") else
            f"if c {{ {inner} }} else {{ {assign} }}")
    if bound:
        return ("fn set(x: &mut u32, v: u32) { *x = v; }\n"
                f"fn f(xs: [u32; {length}], c: bool, d: bool, k: usize) needs(@(k < {length})) {{ "
                f"let mut xs = xs; let mut x = {initial}usize; {body} set(&mut xs[x], 1); }}\n")
    return (f"fn f(c: bool, d: bool, k: u32) {{ let mut x = {initial}u32; "
            f"{body} prove!(x === {rhs}); }}\n")


def joined_call(rng, mutable):
    before = "".join(f"set(&mut z, {rng.randrange(10)}); " for _ in range(rng.randrange(1, 4)))
    call = ("let mut y = v; set(&mut y, v);" if mutable else "let y = get(&v);")
    getter = "" if mutable else "fn get(x: &u32) -> u32 { 4 }\n"
    return ("fn set(x: &mut u32, v: u32) { *x = v; }\n" + getter
            + "fn f(c: bool, d: bool, v: u32) { let mut z = 1u32; let mut x = 0u32; "
            + f"if d {{ {before} }} {call} if c {{ x = y; }} else {{ x = y; }} prove!(x === y); }}\n")


def generate(seed, count):
    rng = random.Random(seed)
    cases, seen = [], set()
    families = ("build", "nested", "assign", "pattern", "temporary", "loop", "branch",
                "linear", "tuple", "deferred", "copy", "arm_build", "loop_build",
                "partial_local", "partial_field", "loop_field", "borrow_pair",
                "borrow_refill", "borrow_early", "arm_sibling_overwrite",
                "loop_sibling_overwrite")
    while len(cases) < count:
        # Rotate through every family before sampling further combinations.
        # Small families eventually exhaust their distinct shapes.
        if len(cases) % 4 == 0:
            index = len(cases) // 4
            family = families[index % len(families)]
            source = aggregate(rng, family)
            for _ in range(8):
                if structural_text(source) not in seen:
                    break
                source = aggregate(rng, rng.choice(("nested", "pattern", "build", "temporary")))
            else:
                source = Grow(rng).program()
        else:
            source = Grow(rng).program()
        shape = structural_text(source)
        if shape not in seen:
            cases.append(source)
            seen.add(shape)
    # An independent stream preserves the numbering of earlier regressions.
    bounds = random.Random(seed)
    for index in (30, 31, 62, 63):
        if index < count:
            cases[index] = joined_bound(bounds, loop=index % 2, contract=index >= 62)
    shapes = ("branch_eq", "loop_eq", "branch_bound", "loop_bound", "record")
    for index, shape in enumerate(shapes, 64):
        if index < count:
            cases[index] = nested_join(bounds, shape)
    for index in (69, 70):
        if index < count:
            cases[index] = joined_call(bounds, mutable=index == 69)
    return cases


def export_inputs(args, directory, trees):
    command([args.xtask, "shared-input", trees, "--directory", directory])


def model_verdicts(trees, output, phase):
    command(["lake", "env", "lean", "--run", "FinishVerdictMain.lean", phase, trees, output], LEAN)
    return json.loads(output.read_text())


def category(source, core, actual):
    if source["verdict"] == "accept" and core["verdict"] == "model-error":
        return "core-refusal"
    if core["verdict"] in ("accept", "reject") and actual["verdict"] in ("accept", "reject"):
        return "agree" if core["verdict"] == actual["verdict"] else "different"
    if core["verdict"] in ("gap", "unsupported"):
        return core["verdict"]
    return actual["verdict"] if actual["verdict"] == "unavailable" else core["verdict"]


# These accepted programs need borrowed pattern semantics. Pin the blocking
# rule and reason so a different gap or newly supported case needs review.
BORROW_GAPS = {
    "borrowed_tail.prvb": ("values.match.move", "match pattern on borrowed place"),
    "shared_enum_match.prvb": ("values.match.move", "match pattern on borrowed place"),
    "mut_enum_match.prvb": ("values.match.move", "match pattern on borrowed place"),
}


# Distinguish a move through &, a missing Deref implementation and a non-boolean condition.
STAR_REJECTIONS = {
    "star_shared.prvb": "values.modes.meaning",
    "star_plain.prvb": "ops.deref.star",
    "star_if_plain.prvb": "ops.deref.star",
    "star_if_type.prvb": "types.primitive",
}


def check_borrows(rows):
    missing = (BORROW_GAPS.keys() | STAR_REJECTIONS.keys()) - {row["fixture"] for row in rows}
    if missing:
        print("Missing borrow fixtures:", sorted(missing))
    passed = not missing
    for row in rows:
        expected = BORROW_GAPS.get(row["fixture"])
        rejection = STAR_REJECTIONS.get(row["fixture"])
        if rejection:
            matches = (row["result"] == "agree" and row["model"] == "reject"
                       and row["detail"] == [rejection])
        elif expected is None:
            matches = row["result"] == "agree"
        else:
            rule, reason = expected
            matches = (row["result"] == "gap" and row["gapRules"] == [rule]
                       and row["detail"] == [reason] and row["compiler"]["verdict"] == "accept")
        if not matches:
            print(f'{row["fixture"]}: expected {expected or rejection or "agree"}, got {row["result"]} '
                  f'{row["gapRules"]} {row["detail"]}, compiler {row["compiler"]["verdict"]}')
            passed = False
    return passed


def recognize_split_breaks(trees, work, rows):
    candidates = {
        row["name"]: row for row in rows if row["result"] == "different"
        and row["model"] == "accept" and row["compiler"]["driver"]["detail"] == ["P0305"]
    }
    if not candidates:
        return
    exported = json.loads(trees.read_text())
    exported["cases"] = [case for case in exported["cases"] if case["name"] in candidates]
    input_path = work / "break-input.json"
    input_path.write_text(json.dumps(exported))
    result = model_verdicts(input_path, work / "break-result.json", "break-plan")
    for row in result["cases"]:
        if row.get("split"):
            candidates[row["name"]]["result"] = "known-difference"
            candidates[row["name"]]["reason"] = "Drop value split across break exits"


def recognize_contradictory_holes(trees, work, rows):
    candidates = {
        row["name"]: row for row in rows if row["result"] == "different"
        and row["model"] == "reject" and row["detail"] == ["elab.hole"]
        and row["compiler"]["driver"]["verdict"] == "accept"
    }
    if not candidates:
        return
    exported = json.loads(trees.read_text())
    exported["cases"] = [case for case in exported["cases"] if case["name"] in candidates]
    input_path = work / "contradiction-input.json"
    input_path.write_text(json.dumps(exported))
    result = model_verdicts(input_path, work / "contradiction-result.json", "contradiction-plan")
    for row in result["cases"]:
        if row.get("contradictory"):
            candidates[row["name"]]["result"] = "known-difference"
            candidates[row["name"]]["reason"] = "Opposite facts for one guard at a rejected hole"


def evaluate(args, work, cases):
    directory = work / "cases"
    directory.mkdir(exist_ok=True)
    paths = []
    for i, case in enumerate(cases):
        path = directory / f"case_{i:05d}.prvb"
        path.write_text(case)
        paths.append(path)
    trees = work / "trees.json"
    export_inputs(args, directory, trees)
    paths_file, rust = work / "paths.json", work / "rust.json"
    paths_file.write_text(json.dumps([str(path) for path in paths]))
    command([args.xtask, "shared-check", paths_file, rust, "--jobs", str(args.jobs)])
    actual = json.loads(rust.read_text())
    source = {row["name"]: row for row in model_verdicts(trees, work / "source.json", "source")["cases"]}
    outcome = model_verdicts(trees, work / "core.json", "core")
    core = {row["name"]: row for row in outcome["cases"]}
    rows = []
    for path, case, seen in zip(paths, cases, actual, strict=True):
        front, verdict = source[path.name], core[path.name]
        failed = [check for check in verdict.get("checks", []) if not check["passed"]]
        isolated = [(failed[0]["rule"], failed[0]["part"])] if (
            len(failed) == 1 and verdict["verdict"] == "reject" and verdict["detail"] == [failed[0]["rule"]]
        ) else []
        comparison = category(front, verdict, seen)
        if comparison == "different":
            # Keep the driver diagnostic on disagreements with the testkit path.
            seen["driver"] = compiler_verdict(args, path)
        rows.append({
            "name": path.name,
            "source": front["verdict"], "model": verdict["verdict"], "detail": verdict["detail"],
            "gapRules": verdict.get("gapRules", []),
            "compiler": seen, "result": category(front, verdict, seen), "isolated": isolated,
        })
    recognize_split_breaks(trees, work, rows)
    recognize_contradictory_holes(trees, work, rows)
    return directory, rows, outcome["checkParts"]


def heartbeat_timeout(detail):
    return detail.startswith("(deterministic) timeout at ") and "maximum number of heartbeats" in detail


CERTIFICATE_MEMORY_MIB = 4096
CERTIFICATE_RESIDENT_MIB = 5120


def is_memory_failure(detail):
    detail = detail.lower()
    return any(message in detail for message in
               ("out of memory", "maximum memory", "memory limit", "bad_alloc"))


def certificate_environment():
    script = ("import json,os; keys=('LEAN','LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','PATH'); "
              "print(json.dumps({k:os.environ[k] for k in keys if k in os.environ}))")
    result = subprocess.run(["lake", "env", sys.executable, "-c", script], cwd=LEAN,
                            text=True, capture_output=True, check=True)
    return dict(os.environ, **json.loads(result.stdout))


def process_resident_kib(pid):
    try:
        status = (Path("/proc") / str(pid) / "status").read_text()
        return next((int(line.split()[1]) for line in status.splitlines()
                     if line.startswith("VmRSS:")), 0)
    except (FileNotFoundError, ProcessLookupError):
        return 0


def run_certificate(file, env):
    lean = env.get("LEAN", "lean")
    command = [lean, "-j1", f"-M{CERTIFICATE_MEMORY_MIB}", "--json", file]
    if not sys.platform.startswith("linux"):
        result = subprocess.run(command, cwd=LEAN, env=env, text=True, capture_output=True)
        return result, None
    # Lean's heap budget does not include all kernel allocations.
    with TemporaryFile() as stdout, TemporaryFile() as stderr:
        with subprocess.Popen(command, cwd=LEAN, env=env, stdout=stdout, stderr=stderr,
                              start_new_session=True) as process:
            exceeded = None
            while process.poll() is None:
                used_kib = process_resident_kib(process.pid)
                if used_kib > CERTIFICATE_RESIDENT_MIB * 1024:
                    exceeded = f"Lean used {used_kib // 1024} MiB, above the {CERTIFICATE_RESIDENT_MIB} MiB limit"
                    try:
                        os.killpg(process.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    break
                time.sleep(0.05)
            returncode = process.wait()
        stdout.seek(0)
        stderr.seek(0)
        return subprocess.CompletedProcess(command, returncode, stdout.read().decode(errors="replace"),
                                           stderr.read().decode(errors="replace")), exceeded


def certify(rows, work, seed, limit, jobs):
    pool = [row["name"] for row in rows if row["model"] == "accept"]
    names = random.Random(seed).sample(pool, min(limit, len(pool)))
    if not names:
        return [], {}, {}, {}
    exported = json.loads((work / "trees.json").read_text())
    by_name = {case["name"]: case for case in exported["cases"]}
    exported["cases"] = [by_name[name] for name in names]
    (work / "certified.json").write_text(json.dumps(exported))
    imports = [
        "import Reference.FinishTestSupport", "",
        "namespace Reference.Shared.Sample", "set_option maxHeartbeats 1200000",
        "set_option maxRecDepth 8000", "",
    ]

    env = certificate_environment()

    def check(pair):
        index, name = pair
        file = work / f"GeneratedAgreement{index}.lean"
        witness = f'agreementWitness generated_{index} from compilerFixture% "certified.json" {index}'
        file.write_text("\n".join(imports + [witness, "end Reference.Shared.Sample"]) + "\n")
        result, memory_limit = run_certificate(file, env)
        if memory_limit is not None:
            return name, "memory", memory_limit
        errors = []
        for line in result.stdout.splitlines():
            try:
                message = json.loads(line)
            except json.JSONDecodeError:
                continue
            if message.get("severity") == "error":
                errors.append(str(message.get("data", "Lean certificate failed")))
        if result.returncode and result.stderr.strip():
            errors.append(result.stderr.strip())
        memory = next((detail for detail in errors if is_memory_failure(detail)), None)
        if memory is not None:
            return name, "memory", memory
        if not result.returncode and not errors:
            return name, "verified", ""
        for detail in errors:
            if not heartbeat_timeout(detail):
                return name, "failure", detail
        if errors:
            return name, "timeout", errors[0]
        return name, "failure", f"Lean exited with status {result.returncode}"

    # Each worker can reach the Lean heap limit independently.
    with ThreadPoolExecutor(max_workers=min(jobs, 2)) as pool:
        verified, timeouts, memories, failures = [], {}, {}, {}
        for name, result, detail in pool.map(check, enumerate(names)):
            if result == "verified":
                verified.append(name)
            elif result == "timeout":
                timeouts[name] = detail
            elif result == "memory":
                memories[name] = detail
            else:
                failures[name] = detail
    return verified, timeouts, memories, failures


def difference(row):
    return row["result"], row["model"], tuple(row["detail"]), row["compiler"]["verdict"], row.get("reason")


def format_source(args, source):
    result = subprocess.run(
        [args.proverb, "fmt", "--stdin-filename", "case.prvb", "-"],
        cwd=ROOT, input=source, capture_output=True, text=True, check=True,
    )
    return result.stdout


def shrink(args, work, case, wanted):
    """Delete chunks of lines while the two verdicts still disagree in the same way."""
    lines = case.splitlines(keepends=True)
    chunks = 2
    while len(lines) >= 2:
        size = (len(lines) + chunks - 1) // chunks
        options = [lines[:i] + lines[i + size:] for i in range(0, len(lines), size)]
        options = [candidate for candidate in options if candidate]
        candidates = ["".join(candidate) for candidate in options]
        # A fresh directory ensures every exported path belongs to this round.
        with TemporaryDirectory(prefix="shrink-", dir=work) as round_dir:
            _, observed, _ = evaluate(args, Path(round_dir), candidates)
        smaller = next((s for s, row in zip(options, observed, strict=True) if difference(row) == wanted), None)
        if smaller is not None:
            lines, chunks = smaller, max(2, chunks - 1)
        elif chunks >= len(lines):
            break
        else:
            chunks = min(len(lines), chunks * 2)
    return "".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--xtask", type=Path, default=ROOT / "compiler/target/debug/xtask")
    parser.add_argument("--proverb", type=Path, default=ROOT / "compiler/target/debug/proverb")
    parser.add_argument("--logic-only", action="store_true", help="only compare pure logic functions")
    parser.add_argument("--bodies", action="store_true", help="run Lean checkFn on the ten preselected compiler bodies")
    parser.add_argument("--seed", type=int, default=SEED)
    parser.add_argument("--cases", type=int, default=2000)
    parser.add_argument("--certificates", type=int, default=50)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--no-shrink", action="store_true")
    parser.add_argument("--mutations", action="store_true", help="replay the generated inputs against the known bugs")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if args.bodies and args.logic_only:
        parser.error("choose either bodies or logic functions")
    if args.cases < 1 or args.jobs < 1 or args.certificates < 0:
        parser.error("provide positive case and job counts and a nonnegative certificate count")
    args.xtask, args.proverb = args.xtask.resolve(), args.proverb.resolve()
    targets = ["Proverb.CoreSpec.Export", "Proverb.ProofLibrary"] if args.bodies else [
        "Reference.FinishGenerated", "Reference.FinishTestSupport",
    ]
    command(["lake", "build", *targets], LEAN)
    with TemporaryDirectory(prefix="proverb-agreement-") as temp:
        work = Path(temp)
        if args.bodies:
            rows = inspect_bodies(args, work)
            summary = {"bodies": rows}
            print(json.dumps(rows, indent=2))
            failed = any(
                "error[P0305]" not in row["detail"] if row["fixture"] == NO_CORE_CONTROL
                else row["kernel"] != "accept"
                for row in rows
            )
        elif not args.logic_only:
            print(f"seed {args.seed}, {args.cases} generated programs", flush=True)
            cases = generate(args.seed, args.cases)
            # Compare directed borrow programs through the very same compiler
            # and model paths, without perturbing the seeded sample below.
            borrows = sorted((LEAN / "Reference/finish/borrows").glob("*.prvb"))
            cases.extend(path.read_text() for path in borrows)
            start = time.monotonic()
            _, rows, checks = evaluate(args, work, cases)
            directed = rows[args.cases:]
            for path, row in zip(borrows, directed, strict=True):
                row["fixture"] = path.name
            print("Borrow fixtures:", dict(Counter(row["result"] for row in directed)), flush=True)
            counts = dict(Counter(row["result"] for row in rows))
            elapsed = round(time.monotonic() - start, 2)
            print(f"{len(rows)} comparisons in {elapsed}s: {counts}", flush=True)
            shapes = len({structural_text(case) for case in cases})
            accepted = sum(row["model"] == "accept" for row in rows)
            isolated = Counter(tuple(check) for row in rows for check in row["isolated"])
            check_counts = [{"rule": rule, "part": part, "isolated": isolated[(rule, part)]}
                            for rule, part in checks]
            print(f"{shapes} distinct structures, {accepted} model accepts", flush=True)
            for check in check_counts:
                if check["isolated"] < 5:
                    check["reason"] = UNCOVERED.get((check["rule"], check["part"]), "no further isolated case generated")
                    print(f'{check["rule"]} / {check["part"]}: {check["isolated"]} isolated failures ({check["reason"]})')
            variants = model_verdicts(work / "trees.json", work / "experiment.json", "experiment")
            alternates = Counter((kind, verdict)
                                 for row in variants["cases"] if row["verdict"] == "experiment"
                                 for kind, verdict in row["detail"][1])
            alternate_counts = [{"name": kind, "verdict": verdict, "count": n}
                                for (kind, verdict), n in sorted(alternates.items())]
            for check in alternate_counts:
                print(f'{check["name"]} alternate: {check["count"]} {check["verdict"]}', flush=True)
            examples = {}
            for case, row in zip(cases, rows, strict=True):
                if row["result"] in ("different", "core-refusal", "known-difference"):
                    examples.setdefault(difference(row), (case, row))
            for signature, (case, row) in examples.items():
                formatted = format_source(args, case)
                source = formatted
                if not args.no_shrink:
                    source = format_source(args, shrink(args, work, formatted, signature))
                row["example"] = source
                print(f"\n{row['name']} ({row['result']})\n{source}", end="", flush=True)
            summary = {"seed": args.seed, "seconds": elapsed, "counts": counts, "structures": shapes,
                       "accepted": accepted, "checks": check_counts,
                       "alternates": alternate_counts, "cases": rows}
            first = {}
            for n, row in enumerate(rows, 1):
                if row["result"] == "known-difference":
                    first.setdefault(row["reason"], n)
            for reason, n in first.items():
                print(f"{reason}: found at program {n}", flush=True)
            summary["first_known_difference"] = min(first.values(), default=None)
            summary["first_known_difference_by_cause"] = first
            failed = any(key not in {"agree", "known-difference", "gap", "unsupported"} for key in counts)
            failed |= not check_borrows(directed)
            # A conflict or silent site must fail even if another stage masks it.
            failed |= any(row[phase] in {"conflict", "silent"} for row in rows for phase in ("source", "model"))
            failed |= any(verdict in ("core-refusal", "rewrite-error") for _, verdict in alternates)
            if args.mutations:
                mutations = runpy.run_path(str(LEAN / "shared-mutations.py"))["generated"](work)
                summary["mutations"] = mutations
                for label, result in mutations.items():
                    print(f'{label}: {result["outcome"]} at {result.get("first", "-")}', flush=True)
                failed |= any(result["outcome"] != "detected" for result in mutations.values())
            cert_start = time.monotonic()
            try:
                verified, timeouts, memories, refusals = certify(rows[:args.cases], work, args.seed, args.certificates, args.jobs)
            except subprocess.CalledProcessError as error:
                summary["certificate_error"] = str(error)
                failed = True
            else:
                cert_seconds = round(time.monotonic() - cert_start, 2)
                print(f"{len(verified)} Core certificates, {len(timeouts)} heartbeat timeouts, "
                      f"{len(memories)} memory-limit failures, {len(refusals)} other failures in {cert_seconds}s",
                      flush=True)
                summary["certificates"] = verified
                summary["certificate_seconds"] = cert_seconds
                summary["certificate_timeouts"] = timeouts
                summary["certificate_memory_failures"] = memories
                summary["certificate_failures"] = refusals
                for name, why in timeouts.items():
                    print(f'{name}: heartbeat timeout: {why.splitlines()[0]}', flush=True)
                for name, why in memories.items():
                    print(f'{name}: memory-limit failure: {why.splitlines()[0]}', flush=True)
                for name, why in refusals.items():
                    print(f'{name}: {why.splitlines()[0]}', flush=True)
                failed |= bool(memories or refusals)
        if not args.bodies:
            compare_logic = runpy.run_path(str(LEAN / "logic-functions.py"))["compare"]
            logic, logic_failed = compare_logic(args, work / "logic", evaluate)
            if args.logic_only:
                summary, failed = logic, logic_failed
            else:
                summary["logic"] = logic
                failed |= logic_failed
    if args.out:
        args.out.write_text(json.dumps(summary, indent=2) + "\n")
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())

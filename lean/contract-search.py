"""Bounded independent oracle for the scalar contracts in the shared model.

From lean/, after building Reference.FinishGenerated, use a fresh directory:

    python3 contract-search.py generate ../compiler/target/contracts
    cd ../compiler
    qcargo xtask shared-input target/contracts/input.json --directory target/contracts/cases
    qcargo xtask shared-check target/contracts/list.json target/contracts/rust.json --jobs 2
    cd ../lean
    qlake env lean --run FinishVerdictMain.lean core ../compiler/target/contracts/input.json ../compiler/target/contracts/lean.json
    python3 contract-search.py check ../compiler/target/contracts
    qlake env python3 contract-mutations.py ../compiler/target/contracts

The oracle checks the selected postcondition or strict call precondition. A true postcondition does
not imply that a written proof is correct or even that an assertion holds.
"""
import argparse
from collections import Counter
from dataclasses import dataclass
from itertools import product
import json
from pathlib import Path


KEEP = """fn keep(x: u32) -> (r: u32) needs(p: @(x > 0)) gives(pos: @(r > 0)) { x }
"""


@dataclass(frozen=True)
class Case:
    shape: str
    left: int
    right: int
    refreshed: tuple[bool, bool]
    goal: str

    def source(self):
        def write(n, refresh):
            return f"x = {n};" + (" h = _;" if refresh else "")

        a = write(self.left, self.refreshed[0])
        b = write(self.right, self.refreshed[1])
        start = "let mut x = keep(n) # (p);"
        use = ""
        if self.shape == "arms":
            a += " prove!(x > 0);"
            b += " prove!(x > 0);"
        elif self.shape not in ("equation", "exit"):
            start += " let mut h: @(x > 0) = _;"
            use = " prove!(x > 0) by h;"
        if self.shape == "loop":
            # Exactly one back edge if the initial flag is false.
            body = f"let mut stop = c; loop {{ if stop {{ break; }} {b} stop = true; }}"
        elif self.shape in ("break", "exit"):
            body = f"loop {{ if c {{ {a} break; }} {b} break; }}"
        elif self.shape == "write":
            body = a
        else:
            body = f"if c {{ {a} }} else {{ {b} }}"
        return (KEEP + "fn f(n: u32, c: bool) -> (r: u32) needs(p: @(n > 0)) "
                + f"gives(post: @({self.goal})) {{ {start} {body}{use} x }}\n")

    def run(self, n, c):
        # Interpret the generated fragment without consulting either checker.
        # Proof statements are erased. All runs start with keep(n) returning n.
        x = n
        if self.shape == "loop":
            for _ in range(2):
                if c:
                    break
                x, c = self.right, True
            else:
                return None
        elif self.shape == "write" or c:
            x = self.left
        else:
            x = self.right
        return x, {"r > 0": x > 0, "r === n": x == n, "r === 1": x == 1}[self.goal]


@dataclass(frozen=True)
class Contradictory:
    """No runtime witness exists. Check an unrelated goal against both verdicts."""
    assumptions: str
    goal: str
    expected: str
    shape = "contradictory"

    def source(self):
        return (KEEP + f"fn f(n: u32, a: u32, b: u32) -> u32 needs({self.assumptions}) "
                + "{ " + self.goal + " }\n")


@dataclass(frozen=True)
class Conditional:
    guard: str
    yes: str
    no: str
    shape = "condition"
    goal = "r > 0"

    def source(self):
        return ("fn f(x: u32, y: u32) -> (r: u32) gives(@(r > 0)) "
                + f"{{ if {self.guard} > 0 {{ {self.yes} }} else {{ {self.no} }} }}\n")

    def run(self, x, y):
        values = {"x": x, "y": y, "1": 1}
        result = values[self.yes if values[self.guard] > 0 else self.no]
        return result, result > 0


@dataclass(frozen=True)
class Connective:
    assumption: str
    result: str
    shape = "connective"
    goal = "r > 0"

    def source(self):
        return ("fn f(x: u32, y: u32) -> (r: u32) "
                + f"needs({self.assumption}) gives(@(r > 0)) {{ {self.result} }}\n")

    def run(self, x, y):
        value = x if self.result == "x" else y
        return value, value > 0


# Enumerate only inputs satisfying the written precondition.
CONNECTIVES = {
    "@((x > 0) && (y > 0))": lambda x, y: x > 0 and y > 0,
    "@((x > 0) || (y > 0)), @(!(x > 0))": lambda x, y: x == 0 and y > 0,
    "@((x > 0) ==> (y > 0)), @(x > 0)": lambda x, y: x > 0 and y > 0,
    "@(!(!(x > 0)))": lambda x, y: x > 0,
    "@(x === 2)": lambda x, y: x == 2,
}


@dataclass(frozen=True)
class OrderCase:
    """The call must have its strict precondition even on the equality boundary."""
    operator: str
    position: str
    literal: bool
    shape = "inclusive"
    goal = "strict precondition at call"

    def source(self):
        threshold = "0" if self.literal else "m"
        guard = f"n {self.operator} {threshold}"
        if self.literal:
            callee = "fn g(x: u32) needs(@(x > 0)) {}"
            call = "g(n);"
        else:
            callee = "fn l(x: u32, y: u32) needs(@(x < y)) {}"
            call = "l(m, n);" if self.operator == ">=" else "l(n, m);"
        needs = ""
        if self.position == "needs":
            needs = f" needs(@({guard}))"
            body = call
        elif self.position == "else":
            body = f"if {guard} {{ }} else {{ l(m, n); }}"
        else:
            body = f"if {guard} {{ {call} }}"
        return f"{callee}\nfn f(n: u32, m: u32) -> u32{needs} {{ {body} n }}\n"

    def guard(self, n, m):
        rhs = 0 if self.literal else m
        return n >= rhs if self.operator == ">=" else n <= rhs

    def run(self, n, m):
        if self.position == "else":
            return n, self.guard(n, m) or m < n
        rhs = 0 if self.literal else m
        strict = n > rhs if self.operator == ">=" else n < rhs
        return n, not self.guard(n, m) or strict


@dataclass(frozen=True)
class ExitFact:
    shape: str
    goal = "r > 0"

    def source(self):
        body = {
            "both_edges": "if y > 0 { if x > 0 {} else { return 1; } } else { if x > 0 {} else { return 1; } }",
            "one_edge": "if y > 0 { if x > 0 {} else { return 1; } }",
            "written": "if x > 0 { x = y; } else { return 1; }",
            "break_fact": "loop { if x > 0 { break; } else { return 1; } }",
        }[self.shape]
        return ("fn f(mut x: u32, y: u32) -> (r: u32) gives(@(r > 0)) "
                + f"{{ {body} x }}\n")

    def run(self, x, y):
        if self.shape == "written":
            result = y if x else 1
        elif self.shape == "one_edge" and not y:
            result = x
        else:
            result = x if x else 1
        return result, result > 0


@dataclass(frozen=True)
class Tail:
    shape: str
    binding: str
    goal = "r > 0"

    def source(self):
        right = {"tail": "other(n)", "missing_tail": "0u32",
                 "different_tail": "identity(0u32)", "return_tail": "return n;"}[self.shape]
        proof = " by h" if self.binding else ""
        return (
            "fn keep(n: u32) -> (r: u32) needs(@(n > 0)) gives(pos: @(r > 0)) { n }\n"
            "fn other(n: u32) -> (r: u32) needs(@(n > 0)) gives(second: @(r > 0)) { n }\n"
            "fn identity(n: u32) -> (r: u32) gives(@(r === n)) { n }\n"
            "fn f(n: u32, c: bool) -> (r: u32) needs(@(n > 0)) gives(@(r > 0)) { "
            f"let y{self.binding} = if c {{ keep(n) }} else {{ {right} }}; "
            f"prove!(y > 0){proof}; y }}\n")

    def run(self, n, c):
        result = n if c or self.shape in ("tail", "return_tail") else 0
        return result, result > 0


@dataclass(frozen=True)
class BooleanGuard:
    op: str
    form: str
    positive: bool
    shape = "boolean_guard"

    @property
    def goal(self):
        return "r === y" if self.positive else "r !== y"

    def source(self):
        test = f"x {self.op} y"
        prefix = ""
        if self.form == "local":
            prefix, test = f"let b = {test}; ", "b"
        elif self.form == "negated":
            test = f"!({test})"
        # Only the selected arm passes x through. The other arm
        # returns y for equality and a distinct z otherwise.
        fallback = "y" if self.positive else "z"
        needs = "" if self.positive else "needs(@(z !== y)) "
        return (f"fn f(x: u32, y: u32, z: u32) -> (r: u32) {needs}gives(@({self.goal})) "
                + f"{{ {prefix}if {test} {{ x }} else {{ {fallback} }} }}\n")

    def run(self, x, y):
        take = (x == y) if self.op == "==" else (x != y)
        if self.form == "negated":
            take = not take
        # Choose a witness z different from y for each pair.
        z = (y + 1) % 4
        result = x if take else y if self.positive else z
        return result, (result == y) == self.positive


@dataclass(frozen=True)
class ExitPolarity:
    shape: str
    goal = "r < 3"

    def source(self):
        yes = "if n < 3 {} else { return 0; }"
        no = "if n >= 3 { return 0; }"
        left = no if self.shape == "negative_exits" else yes
        right = yes if self.shape == "positive_exits" else no
        return ("fn f(n: u32, c: bool) -> (r: u32) gives(@(r < 3)) "
                + f"{{ if c {{ {left} }} else {{ {right} }} n }}\n")

    def run(self, n, c):
        result = n if n < 3 else 0
        return result, result < 3


@dataclass(frozen=True)
class PlaceExit:
    shape: str
    call: bool
    stale: bool
    goal = "r > 0"

    def source(self):
        left, right = ("id(n)", "id(m)") if self.call else ("n", "m")
        if self.shape == "place_arm":
            body = (f"if c {{ y = {left}; if y > 0 {{}} else {{ return 1; }} }} "
                    f"else {{ y = {right}; if y > 0 {{}} else {{ return 1; }} }}")
        else:
            body = (f"loop {{ y = {right}; if y > 0 {{ break; }} "
                    f"y = {left}; if y > 0 {{ break; }} return 1; }}")
        reset = "y = 0;" if self.stale else ""
        return ("fn id(x: u32) -> u32 { x }\n"
                "fn f(n: u32, m: u32, c: bool) -> (r: u32) gives(@(r > 0)) "
                + f"{{ let mut y: u32 = 0; {body} {reset} y }}\n")

    def run(self, pair, c):
        n, m = pair
        selected = (n if c else m) if self.shape == "place_arm" else (m or n)
        result = (0 if self.stale else selected) if selected else 1
        return result, result > 0


def inputs(case):
    if isinstance(case, PlaceExit):
        return product(product(range(3), repeat=2), (False, True))
    if isinstance(case, BooleanGuard):
        return product(range(4), repeat=2)
    if isinstance(case, OrderCase):
        return ((n, m) for n, m in product(range(4), repeat=2)
                if case.position != "needs" or case.guard(n, m))
    if isinstance(case, Connective):
        return ((x, y) for x, y in product(range(4), repeat=2)
                if CONNECTIVES[case.assumption](x, y))
    if isinstance(case, (Conditional, ExitFact)):
        return product(range(4), repeat=2)
    return product(range(1, 4), (False, True))


def cases():
    for shape in ("write", "branch", "break", "loop", "arms", "equation", "exit"):
        for a, b, l, r in product(range(3), range(3), (False, True), (False, True)):
            if shape == "write" and (b or r):
                continue
            if shape == "loop" and (a or l):
                continue
            if shape in ("arms", "equation", "exit") and (l or r):
                continue
            goals = ("r === n", "r === 1") if shape in ("equation", "exit") else ("r > 0",)
            for goal in goals:
                yield Case(shape, a, b, (l, r), goal)


    for assumptions in ("@(n > 0), @(n === 0)", "@(n === 1), @(n === 2)"):
        for goal in ("keep(a)", "prove!(a === b); a", "prove!(b > 0); b"):
            yield Contradictory(assumptions, goal, "reject")
    # Direct rewriting of the first fact still proves the goal.
    yield Contradictory("@(n > 0), @(n === 0)", "keep(0)", "accept")


    for guard, yes, no in product(("x", "y"), ("x", "y", "1"), ("x", "y", "1")):
        yield Conditional(guard, yes, no)


    for assumption, result in product(CONNECTIVES, ("x", "y")):
        yield Connective(assumption, result)


    for position in ("if", "needs"):
        yield OrderCase(">=", position, True)
        yield OrderCase(">=", position, False)
        yield OrderCase("<=", position, False)
    yield OrderCase("<=", "else", False)


    for shape in ("both_edges", "one_edge", "written", "break_fact"):
        yield ExitFact(shape)
    for shape, binding in product(("tail", "missing_tail", "different_tail", "return_tail"),
                                  ("", " # h", " # {pos: h}")):
        yield Tail(shape, binding)
    for op, form, positive in product(("==", "!="), ("direct", "local", "negated"), (False, True)):
        yield BooleanGuard(op, form, positive)
    for shape in ("positive_exits", "negative_exits", "mixed_exits"):
        yield ExitPolarity(shape)
    for shape, call, stale in product(("place_arm", "place_loop"), (False, True), (False, True)):
        yield PlaceExit(shape, call, stale)


def programs():
    return {f"{case.shape}_{i:03}.prvb": case for i, case in enumerate(cases())}


def generate(root):
    folder = root / "cases"
    folder.mkdir(parents=True)
    paths = []
    for name, case in programs().items():
        path = folder / name
        path.write_text(case.source())
        paths.append(str(path.resolve()))
    (root / "list.json").write_text(json.dumps(paths))


def check(root):
    def read(name):
        return json.loads((root / name).read_text())

    corpus = programs()
    paths, rows = read("list.json"), read("rust.json")
    if len(paths) != len(rows):
        raise ValueError("incomplete compiler verdicts")
    rust = {Path(path).name: row["verdict"] for path, row in zip(paths, rows)}
    lean = {row["name"]: row["verdict"] for row in read("lean.json")["cases"]}
    if corpus.keys() != rust.keys() or corpus.keys() != lean.keys():
        raise ValueError("incomplete verdicts")
    totals = Counter()
    for name, case in corpus.items():
        source = case.source()
        if (root / "cases" / name).read_text() != source:
            raise ValueError(f"stale program {name}")
        totals[lean[name]] += 1
        # The compiler currently misses facts about copies at joins.
        # Still test every accepted result against the independent run.
        if isinstance(case, PlaceExit) and not case.call and not case.stale and (
                lean[name], rust[name]) == ("accept", "reject"):
            print("known compiler difference", name, source)
            totals["copy differences"] += 1
        elif isinstance(case, PlaceExit) and case.call and case.stale and (
                lean[name], rust[name]) == ("gap", "reject"):
            print("missing counterexample after call", name, source)
            totals["call gaps"] += 1
        elif lean[name] != rust[name]:
            print("difference", name, lean[name], rust[name])
            totals["differences"] += 1
        if isinstance(case, Contradictory):
            totals["intentionally vacuous"] += 1
            print("inconsistent needs", name, lean[name], source)
            if lean[name] != case.expected:
                totals["wrong contract verdict"] += 1
            continue
        samples = failures = timeouts = 0
        for n, c in inputs(case):
            samples += 1
            outcome = case.run(n, c)
            if outcome is None:
                timeouts += 1
                continue
            result, holds = outcome
            if not holds:
                failures += 1
                for checker, verdict in (("Lean", lean[name]), ("Rust", rust[name])):
                    if verdict == "accept":
                        print("counterexample", checker, name, n, c, result, case.goal, source)
                        totals["counterexamples"] += 1
        print("sample", name, samples, "false", failures, "timeouts", timeouts)
        totals["timeouts"] += timeouts
        totals["vacuous"] += int(not samples)
        totals["runs"] += samples - timeouts
        if samples and not failures and not timeouts and lean[name] == "reject":
            print("true on sample but rejected", name, source)
            totals["true but rejected"] += 1
    print(dict(totals))
    if (totals["wrong contract verdict"] or totals["counterexamples"] or totals["vacuous"] or totals["timeouts"]
            or totals["differences"] or totals["accept"] + totals["reject"] + totals["call gaps"] != len(corpus)):
        raise SystemExit(1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("generate", "check"))
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    (generate if args.action == "generate" else check)(args.directory)

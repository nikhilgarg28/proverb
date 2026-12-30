"""Compare generated source, shared-stage verdicts, and compiler Core."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import json
import os
from pathlib import Path
import random
import subprocess
from tempfile import TemporaryDirectory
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
COMPILER_BODIES = (
    ("review/twodrops.prvb", "f"),
    ("fifth/ret_field_drop.prvb", "run"),
    ("fifth/loop_drop_local.prvb", "run"),
    ("joins/nested_swap.prvb", "run"),
    ("joins/different.prvb", "run"),
    ("joins/both_lets.prvb", "run"),
    ("fifth/let_call_ok.prvb", "run"),
    ("fifth/ret_field_plain.prvb", "run"),
    ("baseline/core-semantics/typed-integer-boundaries.accept.prvb", "minimum"),
    ("fifth/let_call_moves.prvb", "run"),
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
    command(["lake", "env", "lean", "--run", "SharedCompilerBodiesMain.lean", lib, selected, report], LEAN)
    checks = {row["fixture"]: row for row in json.loads(report.read_text())}
    return [(checks | errors)[name] for name, _ in COMPILER_BODIES]


@dataclass(frozen=True)
class Case:
    family: str
    source: str
    broken: bool


def integer(rng):
    width = rng.choice((8, 16, 32, 64))
    signed = rng.choice((True, False))
    lower, upper = (-(1 << (width - 1)), (1 << (width - 1)) - 1) if signed else (0, (1 << width) - 1)
    low = rng.choice((True, False))
    good, bad = (lower, lower - 1) if low else (upper, upper + 1)
    suffix = f"{'i' if signed else 'u'}{width}"

    def render(value):
        return f"fn run() -> {suffix} {{ {value}{suffix} }}\n"

    return render(good), render(bad)


def calls(rng):
    callee = rng.choice(("apply", "invoke", "read_back"))
    seed = rng.randrange(7)
    pre = f"fn {callee}(a: u32) -> u32 {{ a }}\nfn keep(a: u32) {{}}\n"
    end = rng.choice((f"let b = {callee}(a); b", f"{callee}(a)"))
    valid = pre + f"fn run() -> u32 {{ let a = {seed}u32; keep(a); {end} }}\n"
    return valid, valid.replace(f"{seed}u32", "true", 1)


def fields(rng):
    if rng.choice((True, False)):
        good = ("struct Item { n: u32 }\nstruct R { item: Item }\n"
                "fn run(r: R) -> Item { r.item }\n")
        return good, good.replace("fn run", DROP + "fn run")
    n = rng.randrange(20)
    pre = "struct R { n: u32 }\n" + (DROP if rng.choice((True, False)) else "")
    good = pre + f"fn run(r: R) -> u32 {{ let n = r.n; let marker = {n}u32; n }}\n"
    return good, good.replace("r.n", "r.missing")


def branches(rng):
    name = rng.choice(("a", "item", "owned"))
    pre = "struct R { n: u32 }\n" + DROP + "\nfn consume(r: R) {}\n"
    arm = rng.choice(("if c { consume(r); }", "if c {} else { consume(r); }"))
    good = pre + f"fn run(c: bool, r: R) {{ let {name} = r.n; {arm} }}\n"
    return good, good[:good.rindex("}")] + " let after = r.n; }\n"


def loops(rng):
    head = "fn run(c: bool) { loop { if c { break; } else { continue; } } }\n"
    if rng.choice((True, False)):
        head = head.replace("if c", "let one = true; if c")
    return head, head.replace("break;", "break; let unreachable = true;")


def indexes(rng):
    call = "swap(&mut xs[i], &mut xs[j]);"
    region = rng.choice((call, f"if c {{ {call} }}", f"loop {{ {call} break; }}"))
    good = SWAP + f"fn run(c: bool, xs: &mut [u32; 4], i: usize, j: usize) {NEEDS} {{ {region} }}\n"
    return good, good.replace("xs[j]", "xs[i]")


def conditional_returns(rng):
    a, b = (rng.randrange(16) for _ in range(2))
    left = f"fn run(c: bool) -> u32 {{ if c {{ {a}u32 }} else"
    return f"{left} {{ {b}u32 }} }}\n", f"{left} {{ false }} }}\n"


FAMILIES = (integer, calls, fields, branches, loops, indexes, conditional_returns)


def generate(seed, count):
    rng = random.Random(seed)
    cases = []
    while len(cases) < count:
        family = rng.choice(FAMILIES)
        good, broken = family(rng)
        cases += [Case(family.__name__, good, False), Case(family.__name__, broken, True)]
    return cases[:count]


def export_inputs(args, directory, trees):
    command([args.xtask, "shared-input", trees, "--directory", directory])


def model_verdicts(trees, output, phase):
    command(["lake", "env", "lean", "--run", "FinishVerdictMain.lean", phase, trees, output], LEAN)
    return {row["name"]: row for row in json.loads(output.read_text())["cases"]}


def category(source, core, actual):
    if source["verdict"] == "accept" and core["verdict"] == "model-error":
        return "core-refusal"
    if core["verdict"] in ("accept", "reject") and actual["verdict"] in ("accept", "reject"):
        return "agree" if core["verdict"] == actual["verdict"] else "different"
    if core["verdict"] in ("gap", "unsupported"):
        return core["verdict"]
    return actual["verdict"] if actual["verdict"] == "unavailable" else core["verdict"]


def evaluate(args, work, cases, pool):
    directory = work / "cases"
    directory.mkdir(exist_ok=True)
    paths = []
    for i, case in enumerate(cases):
        path = directory / f"case_{i:05d}.prvb"
        path.write_text(case.source)
        paths.append(path)
    trees = work / "trees.json"
    export_inputs(args, directory, trees)
    actual = pool.map(lambda path: compiler_verdict(args, path), paths)
    source = model_verdicts(trees, work / "source.json", "source")
    core = model_verdicts(trees, work / "core.json", "core")
    rows = []
    for path, case, seen in zip(paths, cases, actual, strict=True):
        front, verdict = source[path.name], core[path.name]
        rows.append({
            "name": path.name, "family": case.family, "broken": case.broken,
            "source": front["verdict"], "model": verdict["verdict"], "detail": verdict["detail"],
            "compiler": seen, "result": category(front, verdict, seen),
        })
    return directory, rows


def certify(directory, rows, work, seed, limit):
    pool = [row["name"] for row in rows if row["model"] == "accept"]
    names = random.Random(seed).sample(pool, min(limit, len(pool)))
    if not names:
        return names
    tests = [
        "import Reference.FinishTestSupport", "",
        "namespace Reference.Shared.Sample", "set_option maxHeartbeats 1200000",
        "set_option maxRecDepth 8000", "",
    ]
    for index, name in enumerate(names):
        filename = os.path.relpath(directory / name, work)
        tests.append(f'witness generated_{index} from fixture% {json.dumps(filename)} expect none')
    tests.append("end Reference.Shared.Sample")
    file = work / "GeneratedAgreement.lean"
    file.write_text("\n".join(tests) + "\n")
    command(["lake", "env", "lean", file], LEAN)
    return names


def difference(row):
    return row["result"], row["model"], tuple(row["detail"]), row["compiler"]["verdict"]


def format_source(args, source):
    result = subprocess.run(
        [args.proverb, "fmt", "--stdin-filename", "case.prvb", "-"],
        cwd=ROOT, input=source, capture_output=True, text=True, check=True,
    )
    return result.stdout


def shrink(args, work, case, wanted, pool):
    """Delete chunks of lines while the two verdicts still disagree in the same way."""
    lines = case.source.splitlines(keepends=True)
    chunks = 2
    while len(lines) >= 2:
        size = (len(lines) + chunks - 1) // chunks
        options = [lines[:i] + lines[i + size:] for i in range(0, len(lines), size)]
        options = [candidate for candidate in options if candidate]
        candidates = [Case(case.family, "".join(candidate), case.broken) for candidate in options]
        # A fresh directory ensures every exported path belongs to this round.
        with TemporaryDirectory(prefix="shrink-", dir=work) as round_dir:
            _, observed = evaluate(args, Path(round_dir), candidates, pool)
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
    parser.add_argument("--bodies", action="store_true", help="run Lean checkFn on the ten preselected compiler bodies")
    parser.add_argument("--seed", type=int, default=SEED)
    parser.add_argument("--cases", type=int, default=2000)
    parser.add_argument("--certificates", type=int, default=50)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--no-shrink", action="store_true")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    if args.cases < 1 or args.jobs < 1 or args.certificates < 0:
        parser.error("provide positive case and job counts and a nonnegative certificate count")
    args.xtask, args.proverb = args.xtask.resolve(), args.proverb.resolve()
    targets = ["Proverb.CoreSpec.Export"] if args.bodies else ["Reference.FinishImport", "Reference.FinishTestSupport"]
    command(["lake", "build", *targets], LEAN)
    with TemporaryDirectory(prefix="proverb-agreement-") as temp:
        work = Path(temp)
        if args.bodies:
            rows = inspect_bodies(args, work)
            summary = {"bodies": rows}
            print(json.dumps(rows, indent=2))
            failed = any(row["kernel"] != "accept" for row in rows)
        else:
            print(f"seed {args.seed}, {args.cases} generated programs", flush=True)
            cases = generate(args.seed, args.cases)
            start = time.monotonic()
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                directory, rows = evaluate(args, work, cases, pool)
                counts = dict(Counter(row["result"] for row in rows))
                elapsed = round(time.monotonic() - start, 2)
                print(f"{len(rows)} comparisons in {elapsed}s: {counts}", flush=True)
                verified = certify(directory, rows, work, args.seed, args.certificates)
                print(f"{len(verified)} Core certificates", flush=True)
                examples = {}
                for case, row in zip(cases, rows, strict=True):
                    if row["result"] in ("different", "core-refusal"):
                        examples.setdefault(difference(row), (case, row))
                for signature, (case, row) in examples.items():
                    formatted = Case(case.family, format_source(args, case.source), case.broken)
                    source = formatted.source
                    if not args.no_shrink:
                        source = format_source(args, shrink(args, work, formatted, signature, pool))
                    row["example"] = source
                    print(f"\n{row['name']} ({row['result']})\n{source}", end="", flush=True)
                summary = {"seed": args.seed, "seconds": elapsed, "counts": counts,
                           "certificates": verified, "cases": rows}
                failed = any(counts.get(k, 0) for k in ("different", "core-refusal", "unavailable"))
    if args.out:
        args.out.write_text(json.dumps(summary, indent=2) + "\n")
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())

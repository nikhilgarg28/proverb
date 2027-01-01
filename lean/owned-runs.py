"""Compare destructor observations with dev and release C executions."""

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
WORK = HERE / ".lake" / "owned"


def instrument(source, runs):
    # A different byte for every (guard type, number). Unrecognized values
    # print !, which can never equal a model observation.
    numbers = {}
    expected = []
    calls = []
    for i, run in enumerate(runs):
        events = [(name, int(n)) for name, [n] in run["out"]["drops"]]
        if len(events) != len(set(events)):
            raise ValueError("indistinguishable guards in one trace")
        expected.append(bytes(numbers.setdefault(key, 65 + len(numbers)) for key in events))
        # End the observation before the caller cleans up an exported result.
        name = f"answer{i}"
        cleanup = ""
        if "#[derive(!Discard)]" in source:
            if "-> Pair" in source and re.search(r"\ba:\s*L\b", source):
                cleanup = f"let Pair {{ a, b }} = {name}; let L {{ .. }} = a; let L {{ .. }} = b;"
            elif "-> Pair" in source:
                cleanup = f"let Pair {{ b, .. }} = {name}; let L {{ n: _ }} = b;"
            elif "-> E" in source:
                cleanup = f"match {name} {{ E::A(t) => {{ let L {{ n: _ }} = t; }} }}"
            else:
                raise ValueError("unrecognized linear return")
        calls.append(f"""{{ let _ = putchar(60i32);
            {run.get("setup", "")}let {name} = {run['call']};
            let _ = putchar(62i32); {cleanup} }}""")

    def log(match):
        checks = "".join(
            f"if self.n == {n} {{ let _ = putchar({byte}i32); }} else "
            for (guard, n), byte in numbers.items() if guard == match[1]
        )
        return match[0][:-1] + checks + "{ let _ = putchar(33i32); } }"

    source, edits = re.subn(
        r"impl\s+Drop\s+for\s+(\w+)\s*\{[^{}]*?fn\s+drop\b[^{}]*\{\s*\}", log, source
    )
    if edits != len(re.findall(r"impl\s+Drop\s+for\b", source)):
        raise ValueError("unrecognized destructor")
    return source + "\npub fn exercise() {\n" + "\n".join(calls) + "\n}", expected


def batch(rows, profile, driver):
    code = ['import c "stdio.h" { trusted "C standard" fn putchar(c: i32) -> i32; }']
    main = []
    expected = []
    for i, (name, src, trace) in enumerate(rows):
        code.append(f"mod m{i} {{ use crate::putchar;\n{src}\n}}")
        main.append(f"m{i}::exercise();")
        expected.extend((name, t) for t in trace)
    code.append("fn main() -> u32 {\n" + "\n".join(main) + "\n0 }")
    path = WORK / "observe.prvb"
    path.write_text("\n".join(code))
    p = subprocess.run(driver + ["run", "--backend", "c", "--profile", profile, str(path)],
                       cwd=ROOT / "compiler", capture_output=True, timeout=900)
    if p.returncode:
        (WORK / "compile.log").write_bytes(p.stderr)
        raise RuntimeError(p.stderr.decode(errors="replace")[-1600:])
    actual = re.findall(b"<([^<>]*)>", p.stdout)
    if len(actual) != len(expected):
        raise RuntimeError(f"expected {len(expected)} traces, got {len(actual)}")
    errors = 0
    for (name, want), got in zip(expected, actual):
        if got != want:
            print(f"MISMATCH {profile} {name} expected {want!r}, observed {got!r}", flush=True)
            errors += 1
    return errors


CI_CASES = (6, 8, 10, 12, 14, 17, 18, 28)
CI_FIXTURES = ("enum_drop", "field_reinitialize", "let_record_keeps_drop", "partial_same")


def prepare(cargo, lake, work, ci):
    """Regenerate the corpora and select inputs accepted by the shared checker."""
    generator = runpy.run_path(str(HERE / "shared-agreement.py"))
    directory = work / "cases"
    directory.mkdir(parents=True, exist_ok=True)
    count = max(CI_CASES) + 1 if ci else 2000
    for i, src in enumerate(generator["generate"](generator["SEED"], count)):
        if not ci or i in CI_CASES:
            (directory / f"case_{i:05d}.prvb").write_text(src)
    if ci:
        for name in CI_FIXTURES:
            path = HERE / "Reference" / "finish" / "owned" / f"{name}.prvb"
            (directory / path.name).write_text(path.read_text())
    subprocess.run([lake, "build", "Reference.FinishGenerated", "Reference.OwnedMutations",
                    "Proverb.CoreSpec.Shares", "Proverb.CoreSpec.Exact"], cwd=HERE, check=True)
    subprocess.run([lake, "env", "lean", "--run", "OwnedTests.lean"], cwd=HERE, check=True)
    for corpus, flags in [("fixtures", ["--fixtures"]), ("generated", ["--directory", directory]),
                          ("directed", ["--directory", HERE / "owned"])]:
        if ci and corpus == "fixtures":
            continue
        trees = work / f"{corpus}.json"
        verdicts = work / f"{corpus}-core.json"
        runs = work / f"{corpus}-run.json"
        subprocess.run([cargo, "xtask", "shared-input", trees, *flags],
                       cwd=ROOT / "compiler", check=True)
        subprocess.run([lake, "env", "lean", "--run", "FinishVerdictMain.lean", "core", trees, verdicts],
                       cwd=HERE, check=True)
        subprocess.run([lake, "env", "lean", "--run", "OwnedMain.lean", trees, verdicts, runs,
                        *(["mutate"] if corpus == "directed" else [])],
                       cwd=HERE, check=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--batch", type=int, default=25)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--limit", type=int)
    parser.add_argument("--cargo", default="cargo")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--reuse", action="store_true", help="reuse previous corpus outputs")
    parser.add_argument("--ci", action="store_true", help="require the fixed sample and directed cases")
    args = parser.parse_args()
    if args.ci:
        if args.start or args.limit is not None or args.reuse:
            parser.error("--ci always regenerates and runs the entire sample")
        WORK.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            compare(args, Path(tmp))
    else:
        compare(args, WORK)


def compare(args, work):
    if not args.reuse:
        prepare(args.cargo, args.lake, work, args.ci)
    driver = [args.cargo, "run", "--quiet", "-p", "proverb-driver", "--"]
    rows = []
    for corpus in ["fixtures", "generated", "directed"]:
        if args.ci and corpus == "fixtures":
            continue
        data = json.loads((work / f"{corpus}-run.json").read_text())
        print(corpus, Counter(r.get("gap", "complete") for r in data), flush=True)
        for row in data:
            if "mutation" in row:
                print(row["mutation"], flush=True)
            if row.get("gap", "").startswith(("FAULT", "MISMATCH", "Run:")):
                raise RuntimeError(row)
            if "runs" in row:
                root = ROOT if corpus == "fixtures" else HERE / "owned" if corpus == "directed" else work / "cases"
                rows.append((row["name"], *instrument((root / row["name"]).read_text(), row["runs"])))
    if args.ci and len(rows) != len(CI_CASES) + len(CI_FIXTURES) + 3:
        raise RuntimeError("a required owned execution was rejected or hit a coverage gap")
    rows = rows[args.start:]
    if args.limit:
        rows = rows[:args.limit]
    errors = 0
    for i in range(0, len(rows), args.batch):
        chunk = rows[i:i + args.batch]
        for profile in ("dev", "release"):
            errors += batch(chunk, profile, driver)
            print(profile, args.start+i, len(chunk), sum(len(t) for _,_,t in chunk), flush=True)

    if errors:
        raise SystemExit(f"{errors} mismatches")


if __name__ == "__main__":
    main()

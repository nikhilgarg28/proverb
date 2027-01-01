"""Compare return values, loaned storage and destructor observations with dev and release C executions."""

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
WORK = HERE / ".lake" / "owned"


def instrument(source, runs, compiler=False, scalar_result=False):
    # A different byte for every (guard type, number). Unrecognized values
    # print !, which can never equal a model observation.
    numbers = {}
    expected = []
    calls = []
    for i, run in enumerate(runs):
        events = [(name, int(n)) for name, [n] in run["out"]["drops"]]
        if len(events) != len(set(events)):
            raise ValueError("indistinguishable guards in one trace")
        trace = bytes(numbers.setdefault(key, 65 + len(numbers)) for key in events)
        values = b"".join(f"{v:08x}".encode() for v in run["out"]["leaves"])
        expected.append((trace, values))
        # End the observation before the caller cleans up an exported result.
        name = f"answer{i}"
        cleanup = ""
        if "#[derive(!Discard)]" in source and not scalar_result:
            if "-> Pair" in source and re.search(r"\ba:\s*L\b", source):
                cleanup = f"let Pair {{ a, b }} = {name}; let L {{ .. }} = a; let L {{ .. }} = b;"
            elif "-> Pair" in source:
                cleanup = f"let Pair {{ b, .. }} = {name}; let L {{ n: _ }} = b;"
            elif "-> E" in source:
                cleanup = f"match {name} {{ E::A(t) => {{ let L {{ n: _ }} = t; }} }}"
            else:
                raise ValueError("unrecognized linear return")
        if compiler:
            calls.append(f"{{ {run.get('setup', '')}let {name} = {run['call']}; {cleanup} }}")
            continue
        calls.append(f"""{{ let _ = putchar(60i32);
            {run.get("setup", "")}let {name} = {run['call']};
            let _ = putchar(62i32); {run["out"]["print"].replace("ANSWER", name)}
            let _ = putchar(59i32); {cleanup} }}""")

    if compiler:
        return source + "\npub fn exercise() {\n" + "\n".join(calls) + "\n}"

    caller = source + "\npub fn exercise() {\n" + "\n".join(calls) + "\n}"
    return log_drops(caller, numbers), expected


def log_drops(source, numbers):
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
    return source


def batch(rows, profile, driver, work, whole=False):
    code = ['import c "stdio.h" { trusted "C standard" fn putchar(c: i32) -> i32; }']
    code.append("fn emit_u32(x: u32) {" + "".join(
        f"let _ = putchar(65i32 + (((x >> {k}u32) & 15u32) as i32));" for k in range(28, -1, -4)
    ) + "}")
    main = []
    expected = []
    for i, (name, src, trace) in enumerate(rows):
        code.append(f"mod m{i} {{ use crate::putchar; use crate::emit_u32;\n{src}\n}}")
        call = f"m{i}::exercise();"
        if whole:
            call = "let _ = putchar(60i32);" + call + "let _ = putchar(62i32); let _ = putchar(59i32);"
        main.append(call)
        expected.extend((name, t) for t in trace)
    code.append("fn main() -> u32 {\n" + "\n".join(main) + "\n0 }")
    path = work / ("whole.prvb" if whole else "observe.prvb")
    path.write_text("\n".join(code))
    p = subprocess.run(driver + ["run", "--backend", "c", "--profile", profile, str(path)],
                       cwd=ROOT / "compiler", capture_output=True, timeout=900)
    if p.returncode:
        (work / "compile.log").write_bytes(p.stderr)
        raise RuntimeError(p.stderr.decode(errors="replace")[-1600:])
    digits = bytes.maketrans(b"ABCDEFGHIJKLMNOP", b"0123456789abcdef")
    actual = [(drops, values.translate(digits))
              for drops, values in re.findall(b"<([^<>]*)>([^;]*);", p.stdout)]
    if len(actual) != len(expected):
        raise RuntimeError(f"expected {len(expected)} traces, got {len(actual)}")
    errors = 0
    for (name, want), got in zip(expected, actual):
        if got != want:
            print(f"MISMATCH {profile} {name} expected {want!r}, observed {got!r}", flush=True)
            errors += 1
    return errors


CI_CASES = (6, 8, 10, 11, 12, 14, 17, 18, 28)
CI_EXTRA = ("n01", "partial_enum", "n03", "n05", "b04", "b12", "b13", "b15")
CI_FIXTURES = ("enum_drop", "field_reinitialize", "let_record_keeps_drop", "partial_same")


def linear_rejections(cargo, lake, work, cases):
    directory = work / "reject"
    directory.mkdir(exist_ok=True)
    for name, source in cases.items():
        path = directory / name
        path.write_text(source)
        driver = [cargo, "run", "--quiet", "-p", "proverb-driver", "--", "check", path]
        result = subprocess.run(driver, cwd=ROOT / "compiler", capture_output=True)
        if result.returncode == 0 or not re.search(rb"error\[P[0-9]{4}\]", result.stderr):
            raise RuntimeError((name, result.returncode, result.stderr[-900:]))
    trees, verdicts = work / "reject.json", work / "reject-core.json"
    subprocess.run([cargo, "xtask", "shared-input", trees, "--directory", directory],
                   cwd=ROOT / "compiler", check=True)
    subprocess.run([lake, "env", "lean", "--run", "FinishVerdictMain.lean", "core", trees, verdicts],
                   cwd=HERE, check=True)
    rows = json.loads(verdicts.read_text())["cases"]
    if {row["name"] for row in rows} != cases.keys():
        raise RuntimeError("missing rejection fixture")
    for row in rows:
        if row["name"] == "mixed.prvb" and row["verdict"] == "gap" and row["detail"] == [
                "copy payload without consuming a mixed enum"]:
            print("mixed.prvb", row["detail"][0], flush=True)
        elif row["verdict"] != "reject":
            raise RuntimeError((row["name"], row["verdict"], row["detail"]))


def prepare(cargo, lake, work, ci, linear):
    """Regenerate the corpora and select inputs accepted by the shared checker."""
    generator = runpy.run_path(str(HERE / "shared-agreement.py"))
    directory = work / "cases"
    directory.mkdir(parents=True, exist_ok=True)
    count = max(CI_CASES) + 1 if ci else 2000
    if linear:
        generator = runpy.run_path(str(HERE / "owned-linear.py"))
    for i, src in enumerate(generator["generate"](generator["SEED"], count)):
        if not ci or i in CI_CASES:
            (directory / f"case_{i:05d}.prvb").write_text(src)
    if ci:
        for name in CI_EXTRA:
            path = HERE / "owned-extra" / f"{name}.prvb"
            (directory / path.name).write_text(path.read_text())
        for name in CI_FIXTURES:
            path = HERE / "Reference" / "finish" / "owned" / f"{name}.prvb"
            (directory / path.name).write_text(path.read_text())
    subprocess.run([lake, "build", "Reference.FinishGenerated", "Reference.OwnedMutations",
                    "Proverb.CoreSpec.Shares", "Proverb.CoreSpec.Exact"], cwd=HERE, check=True)
    subprocess.run([lake, "env", "lean", "--run", "OwnedTests.lean"], cwd=HERE, check=True)
    if linear:
        linear_rejections(cargo, lake, work, generator["rejection_cases"]())
    for corpus, flags in [("fixtures", ["--fixtures"]), ("generated", ["--directory", directory]),
                          ("directed", ["--directory", HERE / "owned"])]:
        if linear and corpus != "generated":
            continue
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


def compiler_runs(args, work, driver, rows):
    # Compile the same samples, with original destructor bodies and no I/O.
    subprocess.run([args.lake, "build", "Reference.Owned", "Proverb.CoreSpec.Export"], cwd=HERE, check=True)
    files = []
    names = {}
    for i in range(0, len(rows), args.batch):
        src = work / f"batch{i}.prvb"
        code = []
        for j, (name, caller) in enumerate(rows[i:i + args.batch]):
            code.append(f"mod m{j} {{\n{caller}\n}}")
            names[f"batch{i}::m{j}::exercise"] = name, caller
        src.write_text("\n".join(code))
        path = src.with_suffix(".json")
        with path.open("wb") as out:
            result = subprocess.run(driver + ["elab", "--core", str(src)], stdout=out,
                                    stderr=subprocess.PIPE, cwd=ROOT / "compiler", timeout=900)
        if result.returncode:
            (work / "elab.log").write_bytes(result.stderr)
            raise RuntimeError(result.stderr.decode(errors="replace")[-1000:])
        files.append(str(path))
    manifest = work / "manifest.json"
    manifest.write_text(json.dumps(files))
    output = work / "compiler.json"
    subprocess.run([args.lake, "env", "lean", "--run", "OwnedCompilerMain.lean", manifest, output],
                   cwd=HERE, check=True)
    results = json.loads(output.read_text())
    if len(results) != len(rows) or {n for n, _ in results} != names.keys():
        raise RuntimeError("compiler caller list does not match input")
    print("compiler Core", Counter(status for _, (status, _) in results), flush=True)
    completed = []
    for key, (status, events) in results:
        name, caller = names[key]
        if status != "complete":
            if args.ci or args.linear or status.startswith("FAULT"):
                raise RuntimeError((name, status))
            continue
        numbers = {}
        trace = bytes(numbers.setdefault((ty.split("::")[-1], value), 65 + len(numbers))
                      for ty, value in events)
        completed.append((name, log_drops(caller, numbers), [(trace, b"")]))
    compare_batches(args, completed, driver, work, whole=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--batch", type=int, default=25)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--limit", type=int)
    parser.add_argument("--cargo", default="cargo")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--reuse", action="store_true", help="reuse previous corpus outputs")
    parser.add_argument("--compiler-core", action="store_true", help="compare compiler Core drops against C")
    parser.add_argument("--ci", action="store_true", help="require the fixed sample and directed cases")
    parser.add_argument("--linear", action="store_true", help="exercise the linear enum corpus")
    args = parser.parse_args()
    if args.linear and args.ci:
        parser.error("--linear uses a separate corpus")
    if args.ci:
        if args.compiler_core or args.start or args.limit is not None or args.reuse:
            parser.error("--ci always regenerates and runs the entire sample")
        WORK.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            compare(args, Path(tmp))
    else:
        compare(args, WORK.with_name("owned-linear") if args.linear else WORK)


def compare(args, work):
    if not args.reuse:
        prepare(args.cargo, args.lake, work, args.ci, args.linear)
    driver = [args.cargo, "run", "--quiet", "-p", "proverb-driver", "--"]
    rows = []
    callers = []
    for corpus in ["fixtures", "generated", "directed"]:
        if args.linear and corpus != "generated":
            continue
        if args.ci and corpus == "fixtures":
            continue
        data = json.loads((work / f"{corpus}-run.json").read_text())
        skipped = sum(r.get("fuel", 0) for r in data)
        print(corpus, Counter(r.get("gap", "ran") for r in data), "fuel exclusions", skipped, flush=True)
        if args.linear and (len(data) != 2000 or skipped or any(not r.get("runs") for r in data)):
            raise RuntimeError("all 2000 linear cases must run")
        if args.ci and skipped:
            raise RuntimeError("a required owned call exhausted its fuel")
        for row in data:
            if "mutation" in row:
                print(row["mutation"], flush=True)
            if row.get("gap", "").startswith(("FAULT", "MISMATCH", "Run:")):
                raise RuntimeError(row)
            if "runs" in row:
                root = ROOT if corpus == "fixtures" else HERE / "owned" if corpus == "directed" else work / "cases"
                source = (root / row["name"]).read_text()
                if args.compiler_core or args.ci:
                    callers.append((row["name"], instrument(source, row["runs"], True, args.linear)))
                if not args.compiler_core:
                    rows.append((row["name"], *instrument(source, row["runs"], scalar_result=args.linear)))
    if args.ci and len(rows) != len(CI_CASES) + len(CI_FIXTURES) + len(CI_EXTRA) + 3:
        raise RuntimeError("a required owned execution was rejected or hit a coverage gap")
    if args.compiler_core or args.ci:
        callers.append(("counter", (HERE / "owned-compiler" / "counter.prvb").read_text()))
        compiler_runs(args, work, driver, callers[args.start:][:args.limit])
        if args.ci:
            subprocess.run([sys.executable, HERE / "owned-mutants.py", "--ci", "--work", work,
                            "--cargo", args.cargo, "--lake", args.lake], check=True)
    if not args.compiler_core:
        compare_batches(args, rows[args.start:][:args.limit], driver, work)


def compare_batches(args, rows, driver, work, whole=False):
    errors = 0
    for i in range(0, len(rows), args.batch):
        chunk = rows[i:i + args.batch]
        for profile in ("dev", "release"):
            errors += batch(chunk, profile, driver, work, whole)
            print(profile, args.start+i, len(chunk), sum(len(t) for _,_,t in chunk), flush=True)

    if errors:
        raise SystemExit(f"{errors} mismatches")


if __name__ == "__main__":
    main()

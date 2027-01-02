"""Run from any directory with Lean, Lake and the repository's proverb on PATH."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = ("Companies", "Machine", "Heap", "Arena", "Fields", "Integration", "Locks", "Context")


def run(args, cwd, expected=0, contains="", env=None):
    result = subprocess.run(args, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode != expected or contains not in result.stdout:
        raise RuntimeError(f"{args} returned {result.returncode}, expected {expected} "
                           f"with {contains!r}\n{result.stdout[:2000]}")
    return result.stdout


def theorems(source):
    namespaces = []
    for line in source.splitlines():
        if line.startswith("namespace "):
            namespaces.append(line.split()[1])
        elif line.startswith("end "):
            namespaces.pop()
        elif line.startswith("theorem "):
            yield ".".join(namespaces + [line.split()[1]])


def proofs(tmp):
    project = tmp / "lean"
    shutil.copytree(HERE.parents[1] / "lean", project, ignore=shutil.ignore_patterns(".lake"))
    run(["lake", "build", "Proverb.Memory"], project)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [project / ".lake/build/lib/lean", tmp])))
    lean = ["lean", "-DwarningAsError=true"]
    names = []
    for m in MODULES:
        source = HERE / (m + ".lean")
        names.extend(theorems(source.read_text()))
        shutil.copy(source, project)
        run(lean + ["-o", tmp / (m + ".olean"), source.name], project, env=env)
    shutil.copy(HERE / "Tests.lean", project)
    print(run(lean + ["--run", "Tests.lean"], project, env=env).strip())
    audit = "import Integration\nimport Context\nimport Heap\nimport Fields\n"
    audit += "".join("#print axioms " + n + "\n" for n in names)
    (project / "Audit.lean").write_text(audit)
    out = run(lean + ["Audit.lean"], project, env=env)
    if not names or not all(f"'{n}'" in out for n in names):
        raise RuntimeError("Incomplete proof audit")
    deps = {a for group in re.findall(r"depends on axioms:\s*\[([^\]]+)\]", out)
            for a in group.replace("\n", " ").split(", ") if a}
    if not deps or deps - {"propext", "Classical.choice", "Quot.sound"} or "sorryAx" in out:
        raise RuntimeError(f"Unexpected axiom dependencies {deps}")
    print(f"Checked {len(names)} public theorems. Dependencies: {sorted(deps)}", flush=True)

    # Change one definition at a time. Require the named proof itself to fail.
    for m, old, new, proof in (
        ("Machine", "some (none, some v)", "some (some v, some v)", "movePreserves"),
        ("Arena", "h = ⟨i,g⟩", "h.cell = i", "stale"),
        ("Companies", "p live + p mustReturn = Q", "p live = Q", "noRetireDuringEdit"),
        ("Context", "rank k < rank l", "rank k ≤ rank l", "block"),
    ):
        src = (HERE / (m + ".lean")).read_text()
        if old not in src:
            raise RuntimeError(f"Mutation did not match {m}")
        src = src.replace(old, new, 1)
        (project / "Mutant.lean").write_text(src)
        out = run(["lean", "Mutant.lean"], project, 1, "error:", env=env)
        start = src.index("theorem " + proof + " ")
        end = src.find("\ntheorem ", start)
        lo = src.count("\n", 0, start) + 1
        hi = src.count("\n", 0, end if end >= 0 else len(src)) + 1
        errors = re.findall(r"Mutant.lean:(\d+):\d+: error:", out)
        if not any(lo <= int(n) <= hi for n in errors):
            raise RuntimeError(f"{proof} missed mutation\n{out[:1000]}")
        print(f"Mutation caught by {proof}", flush=True)


def source_checks(tmp, binary):
    def probe(name, source, expected, diagnostic="", backend=None):
        case = tmp / name
        case.mkdir()
        (case / "main.prvb").write_text(source)
        cmd = [binary, "run" if backend else "check", "--chapter13", "--loose", "."]
        if backend:
            cmd += ["--backend", backend]
        run(cmd, case, expected, diagnostic)
        print(f"{name} -> {diagnostic or expected}", flush=True)

    order = (HERE / "order.prvb").read_text()
    for backend in ("c", "cranelift"):
        probe(backend, order, 42, backend=backend)
    probe("descending", order.replace("< 20", "< 5"), 1, "P0312")
    equal = order.replace("< 20", "< 10")
    probe("equal", equal, 1, "P0312")
    probe("weakened", equal.replace("< 10", "<= 10"), 0)
    probe("custom-perm", (HERE / "context.prvb").read_text(), 1, "P0900")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean-only", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        if not args.lean_only:
            compiler = shutil.which("proverb")
            if not compiler:
                parser.error("build proverb-driver and put proverb on PATH, or use --lean-only")
            source_checks(root, Path(compiler).resolve())
        print(run(["python3", HERE / "explore.py"], root).strip(), flush=True)
        proofs(root)

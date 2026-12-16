"""Check everything in a fresh temporary build. Requires Python 3 and Lean/Lake."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = ("Machine", "Corp", "Stake", "Heap", "Examples", "Total", "Negative", "Bridge")


def theorem_names(text):
    scope = []
    for line in text.splitlines():
        if line.startswith("namespace "):
            scope.append(line.split()[1])
        elif line.startswith("end "):
            scope.pop()
        elif line.startswith("theorem "):
            yield ".".join(scope + [line.split()[1]])


def check(work):
    src = work / "lean"
    shutil.copytree(HERE.parents[1] / "lean", src, ignore=shutil.ignore_patterns(".lake"))
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    build = subprocess.run(["lake", "build", "Proverb.Ledger", "Proverb.Dyn"],
                           cwd=src, env=env, capture_output=True, text=True)
    if build.returncode:
        raise RuntimeError(build.stdout + build.stderr)
    print("Built Proverb.Ledger and Proverb.Dyn", flush=True)
    env["LEAN_PATH"] = os.pathsep.join(map(str, (src / ".lake/build/lib/lean", src)))

    def lean(*args, expected=0):
        proc = subprocess.run(["lean", "-DwarningAsError=true", *args], cwd=src, env=env,
                              text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if proc.returncode != expected:
            raise RuntimeError(f"lean {args} returned {proc.returncode}\n{proc.stdout[:4000]}")
        return proc.stdout

    theorems = []
    for module in MODULES:
        file = module + ".lean"
        shutil.copy(HERE / file, src)
        theorems.extend(theorem_names((src / file).read_text()))
        lean("-o", module + ".olean", file)
        print(f"Checked {module}", flush=True)

    shutil.copy(HERE / "Tests.lean", src)
    print(lean("--run", "Tests.lean").strip())
    audit = "".join(f"import {module}\n" for module in MODULES)
    audit += "".join(f"#print axioms {name}\n" for name in theorems)
    (src / "Audit.lean").write_text(audit)
    output = lean("Audit.lean")
    if not all(f"'{name}'" in output for name in theorems):
        raise RuntimeError("incomplete axiom audit")
    deps = {name.strip() for names in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
            for name in names.split(",")}
    if not deps or deps - {"propext", "Classical.choice", "Quot.sound"}:
        raise RuntimeError(f"unexpected proof dependencies {deps}")
    print(f"{len(theorems)} theorems, dependencies {sorted(deps)}", flush=True)

    def mutate(module, old, new, proof):
        original = (src / (module + ".lean")).read_text()
        if original.count(old) != 1:
            raise RuntimeError("mutation target changed")
        text = original.replace(old, new)
        (src / "Mutant.lean").write_text(text)
        out = lean("Mutant.lean", expected=1)
        start = text.index(f"theorem {proof} ")
        end = text.find("\ntheorem ", start)
        first = 1 + text.count("\n", 0, start)
        last = 1 + text.count("\n", 0, end if end != -1 else len(text))
        errors = re.findall(r"Mutant.lean:(\d+):\d+: error:", out)
        if not any(first <= int(line) <= last for line in errors):
            raise RuntimeError(f"{proof} missed mutation\n{out[:1000]}")
        print(f"Mutation caught by {proof}")

    mutate("Stake", "| .half _ => a = .read", "| .half _ => a = .read ∨ a = .exclusive",
           "compatible")
    mutate("Stake", "if x = y then .full x else .clash", ".full x", "differentValues")
    mutate("Heap", "t = Ticket p (credit + d)", "t = Ticket p d", "fetchAdd")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        check(Path(temp))

"""Prints every accepted program of `litmus/` as C both ways, and compares
what the two programs do.

    python3 corpus.py <proverb built with compiler.patch> <work folder> [release|dev]
"""
import collections, glob, json, os, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
LITMUS = os.path.normpath(f"{HERE}/../../litmus")
TOOL, OUT = sys.argv[1], sys.argv[2]
PROFILE = sys.argv[3] if len(sys.argv) > 3 else "release"
os.makedirs(OUT, exist_ok=True)


def run(*command, env={}):
    try:
        return subprocess.run(command, capture_output=True, text=True, errors="replace", timeout=20, env=dict(os.environ, PROVERB_DAEMON_IDLE="0", **env))
    except subprocess.TimeoutExpired:
        return subprocess.CompletedProcess(command, 99, "", "too slow")


def attempt(path):
    base = OUT + "/" + os.path.relpath(path, LITMUS).replace("/", "__").replace(".accept.prvb", "")
    shutil.rmtree(base, ignore_errors=True)
    made = run(TOOL, "build", path, "--no-cache", "--profile", PROFILE, "--backend", "c", "--emit", "c", "-o", base + ".c", env={"PROVERB_C_NAMES": base + ".json"})
    if made.returncode:
        return "no C from the compiler", (re.findall(r"error.*", made.stderr) or ["?"])[0][:110]
    printed = run(sys.executable, f"{HERE}/readable.py", base + ".c", base + ".json", base)
    if printed.returncode:
        return "NOT PRINTED", printed.stderr.strip().split("\n")[-1][:140]
    files = glob.glob(f"{base}/**/*.c", recursive=True)
    flags = ["-std=c11", "-Wno-everything", "-O1", "-pthread"]
    kind = [] if re.search(r"^int main\(", open(base + ".c").read(), re.M) else ["-c"]
    # a program for C has no `main` of its own: call the one it prints
    main = next((i for i, f in enumerate(json.load(open(base + ".json"))["functions"]) if f["name"].endswith("::main") and not f["name"].startswith("std")), None)
    text = open(base + ".c").read()
    head = re.search(rf"^static inline (\w+) pv_f{main}\(void\);$", text, re.M) if kind else None
    if head:
        type = re.search(rf"^typedef (.*) {head.group(1)};$", text, re.M).group(1)
        plain = type in ("void", "bool") or type.endswith("int32_t") or type.endswith("int64_t") or type.endswith("int8_t") or type.endswith("int16_t")
        own = next((m.group(1) for f in glob.glob(f"{base}/*.h") for m in [re.search(r"\b(\w+_main|main_\w+|main)\(void\);", open(f).read())] if m), None)
        if plain and own:
            kind = []
            say = lambda f: f"int main(void) {{ {f}(); return 0; }}" if type == "void" else f'int main(void) {{ printf("%lld\\n", (long long){f}()); return 0; }}'
            with open(base + ".c", "a") as f:
                f.write("\n#include <stdio.h>\n" + say(f"pv_f{main}") + "\n")
            with open(base + "/start.c", "w") as f:
                f.write(f'#include <stdio.h>\n#include <stdint.h>\n#include <stdbool.h>\n{type} {own}(void);\n' + say(own) + "\n")
            files.append(base + "/start.c")
    if kind:
        usual, new = run("cc", *flags, "-c", base + ".c", "-o", "/dev/null"), None
        if usual.returncode:
            return "the usual C does not build", usual.stderr[:100]
        for f in files:
            new = run("cc", *flags, "-c", f, "-o", "/dev/null")
            if new.returncode:
                break
    else:
        usual = run("cc", *flags, base + ".c", "-o", base + ".usual")
        if usual.returncode:
            return "the usual C does not build", usual.stderr[:100]
        new = run("cc", *flags, *files, "-o", base + ".new")
    if new and new.returncode:
        return "NOT C", (re.findall(r"error: .*|symbol.*", new.stderr) or [new.stderr[:150]])[0]
    if kind:
        return "builds, has no main", ""
    a, b = run(base + ".usual"), run(base + ".new")
    same = (a.returncode, a.stdout, a.stderr) == (b.returncode, b.stdout, b.stderr)
    return ("does the same" if same else "DOES ANOTHER THING"), "" if same else f"{a.returncode} {a.stderr[:60]} / {b.returncode} {b.stderr[:60]}"


programs = sorted(glob.glob(f"{LITMUS}/*/*.accept.prvb"))
if os.environ.get("ONLY"):
    n, of = map(int, os.environ["ONLY"].split("/"))
    programs = programs[n::of]
steps, reasons, where = collections.Counter(), collections.Counter(), {}
with ThreadPoolExecutor(6) as pool:
    for path, (step, why) in zip(programs, pool.map(attempt, programs)):
        steps[step] += 1
        reasons[step, re.sub(r"\d+", "N", why)] += 1
        where.setdefault((step, re.sub(r"\d+", "N", why)), os.path.relpath(path, LITMUS) + ": " + why)
for step, n in steps.most_common():
    print(f"{n:5} {step}")
for (step, why), n in reasons.most_common(60):
    if why:
        print(f"{n:5} {step}: {where[step, why]}")

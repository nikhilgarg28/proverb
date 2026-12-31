"""Compare the original C backend with the two forms of the readable printer."""
import collections
import concurrent.futures
import os
import pathlib
import re
import shlex
import statistics
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path.cwd()
HERE = pathlib.Path(__file__).resolve().parent
BEFORE, AFTER = map(pathlib.Path, sys.argv[1:3])
ENV = dict(os.environ, PROVERB_DAEMON_IDLE="0")
CC = shlex.split(os.getenv("CC", "cc"))
STANDARD = ["-std=c11", "-pthread", "-fstack-clash-protection"]
DEAD_CODE = ["-ffunction-sections", "-fdata-sections", "-Wl,--gc-sections"]
SANITIZE = ["-O1", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-pie", "-no-pie"]


def run(*args, timeout=60):
    start = time.monotonic()
    try:
        p = subprocess.run(args, capture_output=True, timeout=timeout, env=ENV, text=True, errors="replace")
    except subprocess.TimeoutExpired:
        p = subprocess.CompletedProcess(args, 124, "", "timeout")
    return p, 1000 * (time.monotonic() - start)


def emit(tool, path, profile, output, kind="c", *args):
    return run(tool, "build", path, "--no-cache", "--threads", "1", "--profile", profile,
               "--backend", "c", "--emit", kind, "-o", output, *args)


def checked(result):
    p, ms = result
    if p.returncode:
        raise RuntimeError(f"{p.args}: status {p.returncode}\n{p.stdout}\n{p.stderr}")
    return p, ms


def leveldb(profile):
    package = ROOT / "spikes/leveldb-migration/leveldb"
    work = HERE / f"leveldb-{profile}"
    work.mkdir(exist_ok=True)
    for name, tool in [("before", BEFORE), ("one", AFTER), ("modules", AFTER)]:
        include = work / f"include-{name}"
        include.mkdir(exist_ok=True)
        checked(emit(tool, package, profile, include / "leveldb.h", "header"))
        out = work / (name if name == "modules" else f"{name}.c")
        src = [out] if name != "modules" else None
        if name != "modules":
            seen = collections.defaultdict(list)
            for _ in range(3):
                report, _ = checked(emit(tool, package, profile, out, "c", "--timings"))
                for stage in ("codegen-c", "c-compile"):
                    for match in re.findall(rf"{stage}\s+(\d+(?:\.\d+)?)\s*ms", report.stderr):
                        seen[stage].append(float(match))
            print(f"LevelDB {profile} {name} stages {dict(seen)}", flush=True)
        else:
            checked(emit(tool, package, profile, out))
            src = sorted(out.glob("*.c"))
            builder = next(f for f in src if "block_builder" in f.name)
            text = builder.read_text()
            sample = re.search(r"(?m)^static inline [^\n]+block_builder_reset[^\n]+ \{\n.*?^\}", text, re.S | re.M)
            if sample:
                ident = re.search(r"pv_fn(\d+)_", sample.group()).group(1)
                previous = (work / "before.c").read_text()
                old = re.search(rf"^static inline [^\n]+ pv_f{ident}\([^\n]+ \{{\n.*?^\}}", previous, re.S | re.M)
                if old:
                    print("Original block_builder_reset:\n" + old.group(), flush=True)
                print("Readable block_builder_reset:\n" + sample.group(), flush=True)
        for sanitized in (False, True):
            flags = SANITIZE if sanitized else (["-O2"] if profile == "release" else ["-O0"])
            binary = work / (name + ("-san" if sanitized else ""))
            times = [
                checked(run(*CC, *STANDARD, *DEAD_CODE, *flags, f"-I{include}", *src, HERE / "leveldb.c", "-o", binary))[1]
                for _ in range(1 if sanitized else 3)
            ]
            runs = [checked(run(binary)) for _ in range(1 if sanitized else 5)]
            output = {p.stdout.strip() for p, _ in runs}
            assert len(output) == 1
            value = output.pop()
            if name == "before" and not sanitized:
                expected = value
            assert value == expected and value.startswith("right"), value
            print(f"LevelDB {profile} {name} sanitizers={sanitized} {value}; cc {statistics.median(times):.2f} ms; run {statistics.median(ms for _, ms in runs):.2f} ms", flush=True)


def corpus_one(path, profile):
    with tempfile.TemporaryDirectory(dir=HERE) as temp:
        work = pathlib.Path(temp)
        before, after, modules = work / "before.c", work / "after.c", work / "modules"
        a, _ = emit(BEFORE, path, profile, before)
        b, _ = emit(AFTER, path, profile, after)
        if a.returncode and b.returncode:
            return ["no C from either compiler"]
        if a.returncode or b.returncode:
            return [f"EMISSION DIFFERENCE: {path}: OLD {a.stderr[-400:]} NEW {b.stderr[-400:]}"]
        c, _ = emit(AFTER, path, profile, modules)
        if c.returncode:
            return [f"MODULE EMISSION FAILED: {path}: {c.stderr[-700:]}"]
        files = sorted(modules.glob("*.c"))
        main = re.search(r"^static inline (void|bool|u?int(?:8|16|32|64)_t) (pv_fn(\d+)_(?:\w+_)?main)\(void\) \{", after.read_text(), re.M)
        if main:
            ty, name, slot = main.groups()
            old_name = f"pv_f{slot}"
            module = next((f for f in files if re.search(rf"\b{name}\(void\) \{{", f.read_text())), None)
            if not module or not re.search(rf"^static inline \w+ {old_name}\(void\) \{{", before.read_text(), re.M):
                return [f"ENTRY DIFFERENCE: {path}"]
            for file, function in [(before, old_name), (after, name), (module, name)]:
                body = f"{function}(); return 0;" if ty == "void" else f'printf("%llu\\n", (unsigned long long){function}()); return 0;'
                with file.open("a") as f:
                    f.write(f"\n#include <stdio.h>\nint main(void) {{ {body} }}\n")
        outputs = []
        for sanitized in (False, True):
            flags = SANITIZE if sanitized else ["-O1"]
            results = []
            for label, sources in [("before", [before]), ("one", [after]), ("modules", files)]:
                binary = work / label
                if main:
                    build, _ = run(*CC, *STANDARD, *flags, *sources, "-o", binary)
                else:
                    build = next((p for f in sources if (p := run(*CC, *STANDARD, *flags, "-c", f, "-o", binary)[0]).returncode), None)
                if build and build.returncode:
                    if label == "before":
                        outputs.append(f"baseline C did not build (sanitizers={sanitized})")
                    else:
                        outputs.append(f"C BUILD FAILED {label} (sanitizers={sanitized}): {path}: {build.stderr[-700:]}")
                    break
                if main:
                    p, _ = run(binary, timeout=20)
                    results.append((p.returncode, p.stdout, p.stderr))
            else:
                prefix = f"sanitizers={sanitized}"
                if not main:
                    outputs.append(f"build-only OK {prefix}")
                elif any("Sanitizer" in err or "runtime error:" in err for _, _, err in results):
                    outputs.append(f"SANITIZER REPORT {prefix}: {path}: {str(results)[:900]}")
                elif len(set(results)) != 1 or results[0][0] == 124:
                    outputs.append(f"RUNTIME DIFFERENCE {prefix}: {path}: {str(results)[:900]}")
                else:
                    outputs.append(f"runtime OK {prefix}")
        return outputs


if sys.argv[3] == "leveldb":
    for profile in ["dev", "release"]:
        leveldb(profile)
else:
    failing = False
    paths = sorted((ROOT / "litmus").glob("*/*.accept.prvb"))
    for profile in ["dev", "release"]:
        counts = collections.Counter()
        with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
            for steps in pool.map(lambda path: corpus_one(path, profile), paths):
                for step in steps:
                    if ": " in step:
                        print(profile, step, flush=True)
                    counts[step.split(": ", 1)[0]] += 1
        print(profile, len(paths), dict(counts), flush=True)
        if any(step.split(" ")[0].isupper() for step in counts):
            failing = True
    sys.exit(failing)

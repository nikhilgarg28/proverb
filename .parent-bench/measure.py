#!/usr/bin/env python3
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
versions = {"main": here / "main/proverb", "1166": here / "1166/proverb", "follow-up": Path(sys.argv[1]).resolve()}
env = dict(os.environ, PROVERB_DAEMON_WATCH="0", PROVERB_DAEMON_IDLE="3")

def measure(binary, source):
    report = source.with_suffix(".json")
    result = subprocess.run([binary, "check", source.name, "--threads", "1", "--timings-json", report.name],
                            cwd=source.parent, env=env, capture_output=True, text=True)
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    data = json.loads(report.read_text())
    typed = next(s for s in data["stages"] if s["stage"] == "typed-body")
    return {"typecheck_ms": next(s["ms"] for s in data["stages"] if s["stage"] == "typecheck"),
            "request_ms": data["total_ms"], "reused": typed["reused"], "rechecked": typed["recomputed"]}

def scenario(binary, n, reverse):
    lines = [f"fn f{i}<T>(x: T) -> T {{ let y = {{ let z = x; z }}; y }}\n" for i in range(n)]
    result = {}
    with tempfile.TemporaryDirectory(prefix="sample-", dir=here) as tmp:
        source = Path(tmp) / "main.prvb"
        source.write_text("".join(lines))
        result["initial"] = measure(binary, source)
        edits = [("first edit", 0), ("last edit", n - 1)]
        for label, i in (reversed(edits) if reverse else edits):
            lines[i] = lines[i].replace("{ let z = x; z }", "{ { let z = x; z } }")
            source.write_text("".join(lines))
            sample = measure(binary, source)
            assert (sample["reused"], sample["rechecked"]) == (n - 1, 1), sample
            result[label] = sample
    return result

versions_list = list(versions)
results = {}
for n in (900, 3600):
    for i in range(9):
        order = versions_list[i % 3:] + versions_list[:i % 3]
        for name in order:
            for trial, sample in scenario(versions[name], n, bool(i % 2)).items():
                results.setdefault(f"{n} {name} {trial}", []).append(sample)
    for key, rows in results.items():
        if key.startswith(f"{n} "):
            print(key, {k: round(statistics.median(s[k] for s in rows), 4) for k in rows[0]}, flush=True)
(here / "samples.json").write_text(json.dumps(results, indent=2) + "\n")

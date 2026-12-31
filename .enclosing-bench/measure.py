#!/usr/bin/env python3
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

binary = Path(sys.argv[1]).resolve()
env = dict(os.environ, PROVERB_DAEMON_WATCH="0", PROVERB_DAEMON_IDLE="120")
def invoke(*args, cwd, check=True):
    result = subprocess.run([binary, *args], cwd=cwd, env=env, capture_output=True, text=True)
    if check and result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    return result

def source(n):
    return "".join(f"fn f{i}<T>(x: T) -> T {{ let y = {{ let z = x; z }}; y }}\n" for i in range(n))

def measure(path):
    report = path.parent / "timings.json"
    start = time.monotonic()
    invoke("check", path.name, "--threads", "1", "--timings-json", report.name, cwd=path.parent)
    wall = 1000 * (time.monotonic() - start)
    data = json.loads(report.read_text())
    return {**{s["stage"]: s["ms"] for s in data["stages"] if s["ms"]}, "wall": wall, "total": data["total_ms"], "reuse": {s["stage"]: [s["reused"],s["recomputed"]] for s in data["stages"] if "reused" in s}}

for n in (900, 3600):
    cold = []
    edit = []
    content = source(n)
    for _ in range(5):
        with tempfile.TemporaryDirectory(prefix="run-", dir=Path(__file__).resolve().parent) as tmp:
            workspace = Path(tmp)
            path = workspace / "main.prvb"
            path.write_text(content)
            try:
                cold.append(measure(path))
                edited = content.replace("let y = { let z = x; z }; y", "let y = { { let z = x; z } }; y", 1)
                path.write_text(edited)
                update = measure(path)
                reuse = update["reuse"]
                assert any(reused >= n - 1 and recomputed == 1 for reused, recomputed in reuse.values()), reuse
                edit.append(update)
            finally:
                invoke("daemon", "stop", cwd=workspace, check=False)
    for label, rows in (("initial", cold), ("edit", edit)):
        print(n, label, "median ms", {k: round(statistics.median(s.get(k, 0) for s in rows), 3) for k in ("typecheck", "total", "wall")})
        print(json.dumps(rows), flush=True)

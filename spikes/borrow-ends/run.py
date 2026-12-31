#!/usr/bin/env python3
"""Run every case with the pass on. Usage: run.py PROVERB [CASE ..]"""
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from desugar import desugar

here = Path(__file__).parent
proverb = sys.argv[1]
names = sys.argv[2:] or sorted(p.stem for p in (here / "cases").glob("*.prvb"))
env = dict(os.environ, PVX_ENDS="1", PROVERB_DAEMON_IDLE="0")


def one(name):
    source = (here / "cases" / f"{name}.prvb").read_text()
    expect = source.split("\n", 1)[0].removeprefix("// expect: ")
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / f"{name}.prvb"
        file.write_text(desugar(source))
        try:
            r = subprocess.run(
                [proverb, "run", str(file)],
                env=env,
                capture_output=True,
                text=True,
                timeout=60,
            )
        except subprocess.TimeoutExpired:
            return name, False, expect, "timed out"
    out = r.stdout + r.stderr
    codes = re.findall(r"P0\d+", out)
    got = str(r.returncode) if not codes else codes[0]
    # warnings are about the cases' shared imports
    parts = re.split(r"(?m)^(?=error|warning)", out)
    out = "".join(p for p in parts if not p.startswith("warning"))
    return name, got == expect, expect, got + "\n" + out


bad = 0
with ThreadPoolExecutor(4) as pool:
    for name, ok, expect, out in pool.map(one, names):
        bad += not ok
        got = out.split("\n", 1)[0]
        print(f"{'ok  ' if ok else 'FAIL'} {name}: expected {expect}, got {got}")
        if not ok or len(sys.argv) > 2:
            print("\n".join("     " + x[:170] for x in out.split("\n")[1:14] if x.strip()))
print(f"{len(names) - bad} of {len(names)} as expected")

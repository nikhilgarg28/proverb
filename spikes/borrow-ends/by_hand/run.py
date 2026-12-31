#!/usr/bin/env python3
"""Run every program here with the pass on. Usage: run.py PROVERB"""
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

here = Path(__file__).parent
sys.path.insert(0, str(here.parent))
from desugar import desugar

env = dict(os.environ, PVX_ENDS="1", PROVERB_DAEMON_IDLE="0")


def one(path):
    source = path.read_text()
    expect = source.split("\n", 1)[0].removeprefix("// expect: ")
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / path.name
        file.write_text(desugar(source))
        r = subprocess.run([sys.argv[1], "run", str(file)], env=env, capture_output=True, text=True)
    codes = re.findall(r"error\[(P0\d+)\]", r.stdout + r.stderr)
    got = codes[0] if codes else str(r.returncode)
    return path.stem, expect, got


with ThreadPoolExecutor(6) as pool:
    results = list(pool.map(one, sorted(here.glob("*.prvb"))))
for name, expect, got in results:
    print("ok  " if expect == got else "FAIL", name, got)
sys.exit(any(e != g for _, e, g in results))

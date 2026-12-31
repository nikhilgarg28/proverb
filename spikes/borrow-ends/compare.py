#!/usr/bin/env python3
"""Run the repository's own programs that say `using`, with the pass off and
on, and list those whose outcome differs. Usage: compare.py PROVERB"""
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

root = Path(__file__).resolve().parents[2]
proverb = str(Path(sys.argv[1]).resolve())
files = [p for p in root.glob("litmus/*/*.prvb") if re.search(r"\busing\b", p.read_text())]


def outcome(file, on):
    env = dict(os.environ, PROVERB_DAEMON_IDLE="0")
    if on:
        env["PVX_ENDS"] = "1"
    try:
        r = subprocess.run(
            [proverb, "run", str(file)], env=env, capture_output=True, text=True, timeout=60
        )
    except subprocess.TimeoutExpired:
        return "timed out"
    out = r.stdout + r.stderr
    code = re.findall(r"error\[(P0\d+)\]", out)
    return code[0] if code else f"exit {r.returncode}"


with ThreadPoolExecutor(6) as pool:
    off = list(pool.map(lambda f: outcome(f, False), files))
    on = list(pool.map(lambda f: outcome(f, True), files))
differ = 0
for f, a, b in zip(files, off, on):
    if a != b:
        differ += 1
        print(f"{f.relative_to(root)}: off {a}, on {b}")
print(f"{len(files)} programs, {differ} differ")

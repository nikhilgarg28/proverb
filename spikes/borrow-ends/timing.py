#!/usr/bin/env python3
"""Time the checker without the pass, with it, and with it run many more times.
Usage: timing.py PROVERB N"""
import os
import re
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

proverb, n = sys.argv[1], int(sys.argv[2])
STAGES = ["chapter13-frontend", "chapter13-check", "total"]
RUNS, MORE = 7, 200
WAYS = {
    "off": {},
    "on": {"PVX_ENDS": "1"},
    f"on, pass run {MORE} more times": {"PVX_ENDS": "1", "PVX_REPEAT": str(MORE)},
}
with tempfile.TemporaryDirectory() as tmp:
    subprocess.run([sys.executable, Path(__file__).parent / "gen.py", str(n), tmp], check=True)
    times = {}
    for _ in range(RUNS):
        for kind in ("amp", "ref"):
            for way, more in WAYS.items():
                env = dict(os.environ, PROVERB_DAEMON_IDLE="0", **more)
                args = ["check", "--no-cache", "--threads", "1", "--timings"]
                r = subprocess.run(
                    [proverb, *args, f"{tmp}/{kind}{n}.prvb"],
                    env=env,
                    capture_output=True,
                    text=True,
                )
                out = r.stdout + r.stderr
                assert r.returncode == 0, out[-2000:]
                found = [float(re.search(rf"{s}\s+([\d.]+) ms", out)[1]) for s in STAGES]
                times.setdefault((kind, way), []).append(found)
for kind in ("amp", "ref"):
    mid = {w: [statistics.median(c) for c in zip(*times[kind, w])] for w in WAYS}
    for w, m in mid.items():
        print(f"{kind} {w}: " + ", ".join(f"{s} {t:.0f} ms" for s, t in zip(STAGES, m)))
    more = list(mid.values())
    per = (more[2][0] - more[1][0]) / MORE / (3 * n) * 1000
    print(f"{kind}: the pass takes {per:.2f} us a function, {per * 3 * n / 1000:.2f} ms in all")

"""Cold `proverb check` stage times for each kind, median of <runs>.

Usage: run.py <proverb> <workdir> <runs> <libs> <items> <users> <calls> <kind>...
"""
import json
import shutil
import statistics
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).parent
STAGES = ["resolve", "typecheck", "elaborate"]


def measure(proverb, pkg):
    shutil.rmtree(pkg / "target", ignore_errors=True)
    out = pkg / "t.json"
    p = subprocess.run([proverb, "check", "--timings-json", str(out)], cwd=pkg,
                       capture_output=True, text=True)
    if p.returncode != 0:
        raise SystemExit(p.stdout + p.stderr)
    r = json.loads(out.read_text())
    d = {}
    for s in r["stages"]:
        d[s["stage"]] = d.get(s["stage"], 0.0) + s.get("ms", 0.0)
    return {"total": r["total_ms"], **{k: d.get(k, 0.0) for k in STAGES}}


def main():
    proverb, work, runs = sys.argv[1], Path(sys.argv[2]).resolve(), int(sys.argv[3])
    shape = sys.argv[4:8]
    for kind in sys.argv[8:]:
        pkg = work / kind
        shutil.rmtree(pkg, ignore_errors=True)
        subprocess.run([sys.executable, str(HERE / "gen.py"), str(pkg), kind, *shape], check=True)
        rows = [measure(proverb, pkg) for _ in range(runs)]
        med = {k: round(statistics.median(r[k] for r in rows), 1) for k in rows[0]}
        print(kind, med, flush=True)


if __name__ == "__main__":
    main()

"""Measure cold `proverb check` stage times for each proof kind.

Usage: python3 run.py <proverb> <workdir> <out.json> <runs> <spec>...
A spec is kind:modules:fns:obligations:facts. Packages are written under
<workdir>; each run deletes the package's cache first, so every check is cold.
"""
import json
import shutil
import statistics
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).parent
STAGES = ["typecheck", "elaborate", "source-proof-scopes", "core-check+erase-prepare"]


def measure(proverb: str, pkg: Path) -> dict:
    shutil.rmtree(pkg / "target", ignore_errors=True)
    out = pkg / "t.json"
    proc = subprocess.run([proverb, "check", "--timings-json", str(out)], cwd=pkg,
                          capture_output=True, text=True)
    if proc.returncode != 0:
        raise SystemExit(proc.stdout + proc.stderr)
    report = json.loads(out.read_text())
    stages = {}
    for s in report["stages"]:
        if "reused" not in s and "work_ms" not in s:
            stages[s["stage"]] = stages.get(s["stage"], 0.0) + s.get("ms", 0.0)
    return {"total": report["total_ms"], **{k: stages.get(k, 0.0) for k in STAGES}}


def main() -> None:
    proverb, work = sys.argv[1], Path(sys.argv[2]).resolve()
    out, runs = Path(sys.argv[3]), int(sys.argv[4])
    results = {}
    for spec in sys.argv[5:]:
        kind, modules, fns, obligations, facts = spec.split(":")
        pkg = work / f"pkg-{spec.replace(':', '-')}"
        shutil.rmtree(pkg, ignore_errors=True)
        subprocess.run([sys.executable, str(HERE / "gen.py"), str(pkg), kind, modules, fns,
                        obligations, facts], check=True)
        samples = [measure(proverb, pkg) for _ in range(runs)]
        results[spec] = {k: round(statistics.median(s[k] for s in samples), 1)
                         for k in samples[0]}
        print(spec, results[spec], flush=True)
    out.write_text(json.dumps(results, indent=1))


if __name__ == "__main__":
    main()

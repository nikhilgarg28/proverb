"""Warm rebuild after adding one public function to lib0 (or to S's last trait).

Usage: edit.py <proverb> <workdir> <libs> <items> <users> <calls> <kind>...
Reports the rebuild's total, resolve and typecheck times, and how many typed
bodies and core checks were recomputed.
"""
import json
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).parent


def check(proverb, pkg):
    out = pkg / "t.json"
    p = subprocess.run([proverb, "check", "--timings-json", str(out)], cwd=pkg,
                       capture_output=True, text=True)
    if p.returncode != 0:
        raise SystemExit(p.stdout + p.stderr)
    r = json.loads(out.read_text())
    d, rec = {}, {}
    for s in r["stages"]:
        d[s["stage"]] = d.get(s["stage"], 0.0) + s.get("ms", 0.0)
        if "recomputed" in s:
            rec[s["stage"]] = (s["recomputed"], s["reused"])
    return round(r["total_ms"], 1), {k: round(d.get(k, 0), 1) for k in ("resolve", "typecheck")}, rec


def main():
    proverb, work = sys.argv[1], Path(sys.argv[2]).resolve()
    shape = sys.argv[3:7]
    for kind in sys.argv[7:]:
        pkg = work / kind
        shutil.rmtree(pkg, ignore_errors=True)
        subprocess.run([sys.executable, str(HERE / "gen.py"), str(pkg), kind, *shape], check=True)
        check(proverb, pkg)
        lib0 = pkg / "src/lib0.prvb"
        lib0.write_text(lib0.read_text() + "pub fn added(x: u32) -> u32 { x }\n")
        total, stages, rec = check(proverb, pkg)
        print(kind, total, stages, {k: rec[k] for k in ("typed-body", "lowered-body", "core-check") if k in rec})


if __name__ == "__main__":
    main()

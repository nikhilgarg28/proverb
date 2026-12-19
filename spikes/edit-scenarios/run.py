"""Run the edit scenarios against a generated package and summarize timings.

Usage: python3 run.py <proverb-binary> <package-dir> <out.json>

Each edit is applied to a warm cache and measured, then reverted and measured
again as `<scenario>-revert`, so the next scenario starts from the same source.
"""
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).parent
SCENARIOS = ["body", "helper", "struct", "signature", "shift", "rename", "move"]


def build(proverb: str, pkg: Path, label: str) -> dict:
    out = pkg / f"time-{label}.json"
    cmd = [proverb, "build", "--backend", "cranelift", "--timings-json", str(out)]
    proc = subprocess.run(cmd, cwd=pkg, capture_output=True, text=True)
    if proc.returncode != 0:
        raise SystemExit(f"{label} failed:\n{proc.stdout}\n{proc.stderr}")
    return json.loads(out.read_text())


def summarize(report: dict) -> dict:
    stages, reuse = {}, {}
    for s in report["stages"]:
        if "reused" in s:
            reuse[s["stage"]] = (s["reused"], s["recomputed"])
        elif "work_ms" not in s:
            stages[s["stage"]] = stages.get(s["stage"], 0.0) + s.get("ms", 0.0)
    return {
        "total_ms": round(report["total_ms"], 1),
        "stages": {k: round(v, 1) for k, v in stages.items()},
        "reuse": reuse,
    }


def edit(pkg: Path, scenario: str) -> None:
    subprocess.run(
        [sys.executable, str(HERE / "gen.py"), str(pkg), "--edit", scenario], check=True
    )


def main() -> None:
    proverb, pkg, out = sys.argv[1], Path(sys.argv[2]).resolve(), Path(sys.argv[3])
    results = {
        "cold": summarize(build(proverb, pkg, "cold")),
        "noop": summarize(build(proverb, pkg, "noop")),
    }
    for scenario in SCENARIOS:
        edit(pkg, scenario)
        results[scenario] = summarize(build(proverb, pkg, scenario))
        edit(pkg, "reset")
        results[f"{scenario}-revert"] = summarize(build(proverb, pkg, f"{scenario}-revert"))
    out.write_text(json.dumps(results, indent=1))
    print(json.dumps(results, indent=1))


if __name__ == "__main__":
    main()

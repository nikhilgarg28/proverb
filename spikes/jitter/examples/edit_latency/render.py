"""Combine the raw edit trials and render the standalone comparison."""

import json
import sys
from pathlib import Path

src = Path(__file__).parent
out = Path(sys.argv[1])
out.mkdir(parents=True, exist_ok=True)
runs = {}
for file in sys.argv[2:]:
    data = json.loads(Path(file).read_text())
    assert len(data["samples"]) == data["trials"] * len(data["summary_ms"])
    assert len({s["tag"] for s in data["samples"]}) == len(data["samples"])
    for s in data["samples"]:
        assert s["entry_ns"] <= s["edited_ns"] <= s["done_ns"] <= s["exit_ns"]
        if s["mode"].removeprefix("previous-") in ("lazy", "prefetch"):
            assert (
                s["emits"] == 1 and s["private"] == s["promoted"] == data["depth"] + 2
            )
    runs[data["size"]] = data
assert sorted(runs) == [1000, 10000, 30000]
compare = "previous-lazy" in runs[10000]["summary_ms"]
assert all(("previous-lazy" in r["summary_ms"]) == compare for r in runs.values())
if runs[10000].get("factory_ns"):
    name = "Jitter-Revisions"
else:
    name = "Jitter-Registration" if compare else "Jitter-Edit-Latency"
(out / f"{name}.json").write_text(json.dumps(runs, indent=2) + "\n")
(out / f"{name}.html").write_text(
    (src / "report.html")
    .read_text()
    .replace("__SAMPLES__", json.dumps(runs).replace("<", r"\u003c"))
)

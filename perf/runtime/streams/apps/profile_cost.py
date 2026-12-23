"""Separate checker work from erasure in the release driver."""
import csv
import json
import resource
from pathlib import Path
import subprocess
import sys

from search import HERE, programs


def stages(driver, root, previous):
    root.mkdir(parents=True, exist_ok=True)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["app", "version", "round", "source_bytes", "core_bytes", "total_ms", "cpu_ms",
                     "chapter13-frontend", "chapter13-check", "erase", "std-prefix"])
    for name, old, new in programs():
        path = root / f"{name}.prvb"
        log = root / "times.json"
        compact = new
        word = (HERE / "word.prvb").read_text()
        assert new.count(word) == 1
        new = new.replace(word, previous)
        old = old.replace(word, previous)
        # Same search with dynamic caller checks instead of result proofs.
        control = new.replace("-> (r: usize)", "-> usize").replace(
            " gives(@(start <= r), @(r <= end))", "")
        control = "".join(line for line in control.splitlines(True)
                          if not any(s in line for s in ("let mut bound:", "let mut lower:",
                              "bound = _;", "lower = _;", "let mut valid:", "valid = _;")))
        control = control.replace("            let len = next - (p as usize);",
                                  "            if next > upper { return 4294967295; }\n"
                                  "            let len = next - (p as usize);")
        control = control.replace("            out = transfer(&x, &mut y, start, out, i - start);",
                                  "            if i < start { return 4294967295; }\n"
                                  "            out = transfer(&x, &mut y, start, out, i - start);")
        variants = [("original", old), ("guarded", control), ("contract", new), ("compact", compact)]
        for r in range(len(variants)):
            for key, source in variants[r:] + variants[:r]:
                path.write_text(source)
                start = resource.getrusage(resource.RUSAGE_CHILDREN)
                subprocess.run([driver, "check", path, "--profile", "release",
                                "--timings-json", log], stdout=subprocess.DEVNULL, check=True)
                stop = resource.getrusage(resource.RUSAGE_CHILDREN)
                cpu = (stop.ru_utime - start.ru_utime + stop.ru_stime - start.ru_stime) * 1000
                data = json.loads(log.read_text())
                ms = {s["stage"]: s["ms"] for s in data["stages"]}
                size = len(subprocess.check_output([driver, "elab", path, "--core"])) if r == 0 else ""
                writer.writerow([name, key, r, len(source.encode()), size, data["total_ms"], cpu,
                                 *(ms[k] for k in ("chapter13-frontend", "chapter13-check",
                                                   "erase", "std-prefix"))])
                sys.stdout.flush()


if __name__ == "__main__":
    stages(sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3]).read_text())

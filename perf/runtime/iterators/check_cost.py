"""Profile release checking once per source, outside the two-CLI ABI harness."""
import csv
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from compare import CASES, modes, source


def profile(driver, root, names):
    path = root / "kernel.prvb"
    log = root / "time.json"
    write = csv.writer(sys.stdout, lineterminator="\n").writerow
    stages = ["chapter13-frontend", "chapter13-check", "erase", "std-prefix"]
    write(["case", "source", "round", "total_ms", *stages])
    for name in names:
        variants = sorted({mode.split("-")[0] for mode in modes(name)})
        for r in range(3):
            for key in variants[r:] + variants[:r]:
                path.write_text(source(name, key))
                subprocess.run([driver, "check", path, "--profile", "release", "--timings-json", log],
                               stdout=subprocess.DEVNULL, check=True)
                data = json.loads(log.read_text())
                ms = {s["stage"]: s["ms"] for s in data["stages"]}
                write([name, key, r, data["total_ms"], *(ms[k] for k in stages)])
                sys.stdout.flush()


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        profile(sys.argv[1], Path(directory), sys.argv[2:] or CASES)

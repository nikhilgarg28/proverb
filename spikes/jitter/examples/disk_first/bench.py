"""Fresh-process test latency with the same compiler and artifact store."""

import argparse
import json
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "edit_latency"))
from bench import FLAGS, ROOT, RUSTC, leaf, markers, now, test_sources

HOST = ROOT / "target/release/examples/disk_first"
WORKER = ROOT / "target/release/jitter"


def run(folder, engine, mode, tag=None, misses=None):
    if tag is not None:
        (folder / "leaf.rs").write_text(leaf(tag))
    start = now()
    result = subprocess.run(
        [HOST, WORKER, RUSTC, engine, mode],
        cwd=folder,
        capture_output=True,
        check=False,
        timeout=120,
    )
    end = now()
    if result.returncode:
        raise RuntimeError(result.stderr[-1200:])
    row = json.loads(result.stdout)
    row.update(engine=engine, wall_ns=end - start)
    if tag is not None:
        assert row["value"] == tag + 143 and row["errors"] == 0, row
        assert row["promoted"] == row["private"] == 18 and row["emits"] == misses, row
        assert row["hits"] in (18 - misses, 19 - misses), row
        row.update(tag=tag, **markers(result.stderr, start, tag))
        assert row["done_ns"] <= row["wall_ns"]
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--trials", type=int, default=20)
    args = parser.parse_args()
    assert args.trials > 0
    version = subprocess.check_output([RUSTC, "-vV"])
    modes = ["lmdb", "files"]
    sources, _ = test_sources(10000, 16)
    data = {
        "rustc": version.decode(),
        "functions": 10000,
        "index": [],
        "samples": [],
        "trace": {},
    }
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        for engine in modes:
            folder = root / engine
            folder.mkdir()
            (folder / "manifest.json").write_text(json.dumps(sources))
            (folder / "version.txt").write_bytes(version)
            (folder / "flags.json").write_text(json.dumps(FLAGS))
            index = run(folder, engine, "index")
            assert index["count"] == 9999
            index["files"] = sum(p.is_file() for p in (folder / "cache").rglob("*"))
            data["index"].append(index)
            # Timed invocations have no access to the original full manifest.
            (folder / "manifest.json").rename(folder / "manifest.offline")
            run(folder, engine, "run", 501000, 18)
        for i in range(args.trials + 2):
            for case in ("edit", "repeat"):
                for engine in modes if i % 2 == 0 else reversed(modes):
                    row = run(
                        root / engine, engine, "run", 510000 + i, int(case == "edit")
                    )
                    assert not row.pop("trace")
                    if i >= 2:
                        data["samples"].append(dict(case=case, **row))
        for j, case in enumerate(("edit", "repeat")):
            data["trace"][case] = run(root / "lmdb", "lmdb", "trace", 810000, 1 - j)[
                "trace"
            ]
    for case in ("edit", "repeat"):
        for engine in modes:
            rows = [
                r
                for r in data["samples"]
                if r["engine"] == engine and r["case"] == case
            ]
            print(
                case,
                engine,
                {
                    k: round(statistics.median(r[k] for r in rows) / 1e6, 3)
                    for k in ("entry_ns", "edited_ns", "wall_ns", "open_ns")
                },
            )
    args.output.write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    main()

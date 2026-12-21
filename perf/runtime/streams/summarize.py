"""Read bench.py CSV from stdin. Each file contributes once to a corpus pass."""
import csv
from statistics import median
import sys


def summarize(stream, out):
    tasks = {}
    for row in csv.DictReader(stream):
        files = tasks.setdefault(row["task"], {})
        sizes, samples = files.setdefault(row["file"], ({}, {}))
        peer = row["peer"]
        size = int(row["bytes"]), int(row["output"])
        if sizes.setdefault(peer, size) != size:
            raise ValueError("size changed")
        by_round = samples.setdefault(peer, {})
        r = int(row["round"])
        if r in by_round:
            raise ValueError("duplicate round")
        by_round[r] = int(row["elapsed_ns"]) / int(row["calls"])

    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(["task", "file", "peer", "rounds", "bytes", "output", "MiB/s",
                     "peer_ns/proverb_ns"])
    for task, files in tasks.items():
        first = next(iter(files.values()))[1]
        rounds = sorted(first["proverb"])
        groups = list(files.items())
        if task in ("inflate", "deflate", "zlib_read", "zlib_write"):
            groups.append(("Canterbury", None))
        for name, item in groups:
            selected = ([v for k, v in files.items() if not k.startswith("extra/")]
                        if item is None else [item])
            if any(first.keys() != group.keys() or any(sorted(t) != rounds for t in group.values())
                   for _, group in selected):
                raise ValueError("missing peer or round")
            total = sum(sizes["proverb"][0] for sizes, _ in selected)
            for peer in first:
                produced = sum(sizes[peer][1] for sizes, _ in selected)
                elapsed = [sum(group[peer][r] for _, group in selected) for r in rounds]
                base = [sum(group["proverb"][r] for _, group in selected) for r in rounds]
                throughput = total * 1e9 / 2**20 / median(elapsed)
                paired = median(t/b for t, b in zip(elapsed, base))
                writer.writerow([task, name, peer, len(rounds), total,
                                 "reject" if produced == 0xffffffff else produced,
                                 f"{throughput:.1f}", f"{paired:.3f}"])


if __name__ == "__main__":
    summarize(sys.stdin, sys.stdout)

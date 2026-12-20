"""Compare complete release objects from two drivers using the same LLVM installation."""
import argparse
import csv
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

from compare import SUITE


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("driver", type=Path)
    parser.add_argument("--cpus", nargs="+", default=["native", "x86-64"])
    args = parser.parse_args()
    sources = sorted([*SUITE.glob("*/idiomatic.prvb"), *(SUITE / "broad").glob("*.prvb")])
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["source", "cpu", "before_sha256", "after_sha256"])
    changed = []
    with tempfile.TemporaryDirectory() as tmp:
        for cpu in args.cpus:
            for source in sources:
                objects = []
                for i, driver in enumerate([args.before, args.driver]):
                    obj = Path(tmp) / f"{i}.o"
                    subprocess.run([driver, "build", source, "--backend=llvm", "--profile=release",
                                    f"--target-cpu={cpu}", "--emit=obj", "-o", obj],
                                   check=True, stdout=subprocess.DEVNULL)
                    objects.append(obj.read_bytes())
                    obj.unlink()
                name = source.relative_to(SUITE)
                writer.writerow([name, cpu, *(hashlib.sha256(o).hexdigest() for o in objects)])
                sys.stdout.flush()
                if objects[0] != objects[1]:
                    changed.append(f"{name} on {cpu}")
    if changed:
        sys.exit("Inspect changed objects for " + ", ".join(changed))
    print(f"Identical objects for {len(sources)} programs on {len(args.cpus)} targets", file=sys.stderr)


if __name__ == "__main__":
    main()

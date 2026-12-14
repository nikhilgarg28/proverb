#!/usr/bin/env python3
"""Time the generic record array cases from the release instruction comparison."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import statistics

from compare_backends import measure
from run import BUILD, HERE, command


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def expected(x):
    return (x - (x ^ 0xA55A1234)) & 0xFFFFFFFF


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    driver = args.driver.resolve()
    source = HERE.parent / "partial" / "forward.prvb"
    out = BUILD / "partial-rows"
    out.mkdir(parents=True, exist_ok=True)
    cc = os.environ.get("CC", "cc")
    adapter = out / "adapter.c"
    adapter.write_text("""#include <stdint.h>
extern uint32_t F(uint32_t, uint32_t);
uint32_t bench(uint32_t x) { return F(x, x ^ 0xa55a1234u); }
""")
    n = 123456789
    jobs = {}
    objects = {}
    for backend in ("llvm", "cranelift"):
        obj = out / f"{backend}.o"
        command([driver, "build", source, "--chapter13", "--profile", "release",
                 "--backend", backend, "--emit=obj", "-o", obj], timeout=600)
        objects[backend] = digest(obj)
        for conversion in ("open_only_rows", "finish_only_rows", "rows"):
            for suffix in ("", "_direct"):
                symbol = conversion + suffix
                name = f"{backend}-{symbol}"
                exe = out / name
                command([cc, "-O3", f"-DF={symbol}", HERE / "harness.c", adapter, obj, "-o", exe])
                for x in (0, 1, 65535, 65536, 2**32 - 1):
                    got = int(command([exe, "--one", x]).stdout)
                    if got != expected(x):
                        raise ValueError((name, x, got, expected(x)))
                jobs[name] = {"argv": ["taskset", "-c", args.cpu, exe, 4, n,
                                       *(expected(n - j) for j in range(4))], "ns": []}
    measure(jobs)
    for key, job in jobs.items():
        job["calls"] = job.pop("argv")[4]
        print(key, round(statistics.median(job["ns"]), 3), "ns/call")
    result = {"cpu": args.cpu, "driver": digest(driver), "source": digest(source),
              "objects": objects, "jobs": jobs}
    with args.output.open("x") as report:
        json.dump(result, report, indent=2)
        report.write("\n")


if __name__ == "__main__":
    main()

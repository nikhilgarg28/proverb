#!/usr/bin/env python3
"""Compare two checked pushes with the same arithmetic on two input registers."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import statistics
import sys

from compare_backends import measure
from run import BUILD, HERE, command

sys.path.insert(0, str(HERE.parent / "partial"))
from prefix import builder as quantified_builder


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def expected(n):
    return (10 * n + (n >> 16)) % 2**32


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    parser.add_argument("--cpu", required=True, type=int)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    out = BUILD / "filling"
    out.mkdir(parents=True, exist_ok=True)
    cc = os.environ.get("CC", "cc")
    entry = "pub extern fn pair(first: u32, second: u32) -> u32 {"
    # Use the tested builder with a two-argument ABI. Keep input
    # generation outside the Proverb functions, in a separate object.
    builder = (HERE.parent / "partial/in_place.prvb").read_text()
    for original, replacement in [("fn main() -> u32 {", entry),
                                  ("b.push(2);", "b.push(first);"),
                                  ("b.push(7);", "b.push(second);")]:
        if builder.count(original) != 1:
            raise ValueError(f"Expected one occurrence of {original!r}")
        builder = builder.replace(original, replacement)
    quantified = quantified_builder(2) + "\n" + entry + builder.split(entry)[1]
    direct = entry + " first.wrapping_mul(10).wrapping_add(second) }\n"
    adapter = out / "inputs.c"
    adapter.write_text("""#include <stdint.h>
extern uint32_t pair(uint32_t, uint32_t);
uint32_t bench(uint32_t n) { return pair(n, n >> 16); }
""")
    jobs = {}
    n = 123456789
    for label, program in [("direct", direct), ("push", builder), ("quantified", quantified)]:
        source = out / f"{label}.prvb"
        source.write_text(program)
        for backend in ("llvm", "cranelift"):
            name = f"{label}-{backend}"
            exe = out / name
            obj = exe.with_suffix(".o")
            code = exe.with_suffix(".text")
            command([args.driver, "build", source, "--chapter13", "--profile", "release",
                     "--backend", backend, "--emit=obj", "-o", obj], timeout=600)
            command(["objcopy", "-O", "binary", "--only-section=.text", obj, code])
            if code.stat().st_size == 0:
                raise ValueError(f"Missing .text in {obj}")
            command([cc, "-O3", HERE / "harness.c", adapter, obj, "-o", exe])
            for v in (0, 1, 65535, 65536, 2**32 - 1):
                if int(command([exe, "--one", v]).stdout) != expected(v):
                    raise ValueError((name, v))
            jobs[name] = {"argv": ["taskset", "-c", args.cpu, exe, 4, n,
                                    *(expected(n - j) for j in range(4))],
                          "ns": [], "source_sha256": sha(source), "object_sha256": sha(obj),
                          "text_bytes": code.stat().st_size, "text_sha256": sha(code)}
    measure(jobs)
    for name, job in jobs.items():
        job["calls"] = job.pop("argv")[4]
        print(name, round(statistics.median(job["ns"]), 2), job["text_sha256"][:12])
    with args.output.open("x") as f:
        json.dump({"driver": sha(args.driver), "cpu": args.cpu, "jobs": jobs}, f, indent=2)
        f.write("\n")


if __name__ == "__main__":
    main()

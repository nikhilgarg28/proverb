#!/usr/bin/env python3
"""Compare two checked pushes with the same arithmetic on two input registers."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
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


def direct_calls(obj):
    # The Cranelift object also contains unrelated library functions.
    # Follow the x86-64 PLT32 relocations from the exported entry only.
    asm = command(["objdump", "-dr", "-j", ".text", obj]).stdout
    sections = re.split(r"^[0-9a-f]+ <([^>]+)>:$", asm, flags=re.MULTILINE)
    bodies = dict(zip(sections[1::2], sections[2::2]))
    if "pair" not in bodies:
        raise ValueError(f"Missing exported entry in {obj}")
    pending = ["pair"]
    result = {}
    while pending:
        name = pending.pop()
        if name in result or name not in bodies:
            continue
        calls = re.findall(r"R_X86_64_PLT32\s+([^+\s-]+)", bodies[name])
        result[name] = calls
        pending.extend(calls)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("driver", type=Path)
    parser.add_argument("--before", type=Path,
                        help="Include the previous compiler in the same shuffled rounds")
    parser.add_argument("--public", action="store_true",
                        help="Compare the standard Filling<u32, 2> with direct arithmetic")
    parser.add_argument("--codegen-rounds", type=int, default=0,
                        help="Alternate extra Cranelift builds of the selected builder")
    parser.add_argument("--cpu", required=True, type=int)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    if args.codegen_rounds < 0:
        parser.error("Use a nonnegative round count")
    if args.output.exists():
        parser.error("Choose a new output file")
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
    programs = [("direct", direct)]
    repeated = "public" if args.public else "quantified"
    if args.public:
        # Use the same pushes, completion and arithmetic as both local
        # examples, changing only which type provides the operations.
        public = "use std::partial::Filling;\n" + entry + builder.split(entry)[1]
        programs.append(("public", public.replace("Filling<u32>", "Filling<u32, 2>")))
    else:
        programs.extend([("push", builder), ("quantified", quantified)])
    adapter = out / "inputs.c"
    adapter.write_text("""#include <stdint.h>
extern uint32_t pair(uint32_t, uint32_t);
uint32_t bench(uint32_t n) { return pair(n, n >> 16); }
""")
    compilers = [("", args.driver)]
    if args.before:
        compilers.append(("before-", args.before))
    targets = [(prefix, compiler, backend) for prefix, compiler in compilers
               for backend in ("llvm", "cranelift")]
    jobs = {}
    n = 123456789
    for label, program in programs:
        source = out / f"{label}.prvb"
        source.write_text(program)
        for prefix, compiler, backend in targets:
            name = f"{prefix}{label}-{backend}"
            exe = out / name
            obj = exe.with_suffix(".o")
            code = exe.with_suffix(".text")
            timing = obj.with_suffix(".timings.json")
            command([compiler, "build", source, "--chapter13", "--profile", "release",
                     "--backend", backend, "--emit=obj", "--timings-json", timing,
                     "-o", obj], timeout=600)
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
                          "build": json.loads(timing.read_text()),
                          "direct_calls": direct_calls(obj),
                          "text_bytes": code.stat().st_size, "text_sha256": sha(code)}
    # The timed executable was already linked. Measure lowering again
    # with warm libraries, reversing order each round. Keep compilation
    # out of the runtime samples and verify that the emitted code matches.
    for i in range(args.codegen_rounds):
        for prefix, compiler in compilers[::1 if i % 2 == 0 else -1]:
            name = f"{prefix}{repeated}-cranelift"
            timing = out / f"{name}.timings.json"
            obj = out / f"{name}-repeat.o"
            command([compiler, "build", out / f"{repeated}.prvb", "--chapter13",
                     "--profile", "release", "--backend", "cranelift", "--emit=obj",
                     "--timings-json", timing, "-o", obj], timeout=600)
            code = obj.with_suffix(".text")
            command(["objcopy", "-O", "binary", "--only-section=.text", obj, code])
            if sha(code) != jobs[name]["text_sha256"]:
                raise ValueError(f"Repeated build changed the code in {name}")
            report = json.loads(timing.read_text())
            stages = {s["stage"]: s["ms"] for s in report["stages"]}
            jobs[name].setdefault("total_ms", []).append(report["total_ms"])
            jobs[name].setdefault("codegen_ms", []).append(stages["codegen-cranelift"])
    measure(jobs)
    for name, job in jobs.items():
        job["calls"] = job.pop("argv")[4]
        print(name, round(statistics.median(job["ns"]), 2), job["text_sha256"][:12])
        if "codegen_ms" in job:
            print(name, round(statistics.median(job["codegen_ms"]), 2), "ms in codegen")
    results = {"driver": sha(args.driver), "cpu": args.cpu, "jobs": jobs}
    if args.before:
        results["before"] = sha(args.before)
    with args.output.open("x") as f:
        json.dump(results, f, indent=2)
        f.write("\n")


if __name__ == "__main__":
    main()

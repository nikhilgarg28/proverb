#!/usr/bin/env python3
"""Measure stack allocations in the release builder probe on x86-64 Linux.

Only inspect the code reachable from grow. A Cranelift export can be
just an ABI adapter and an object can also contain unrelated helpers.
"""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile


def inspect(obj):
    dump = subprocess.check_output(["objdump", "-dr", obj], text=True)
    bodies = {}
    current = None
    for line in dump.splitlines():
        symbol = re.match(r"^[0-9a-f]+ <([^>]+)>:$", line)
        if symbol:
            current = symbol[1]
            bodies[current] = []
        elif current:
            bodies[current].append(line)

    todo = ["grow"]
    frames = {}
    while todo:
        name = todo.pop()
        if name in frames:
            continue
        if name not in bodies:
            raise ValueError(f"missing implementation for {name}")
        frames[name] = 0
        for line in bodies[name]:
            # Follow relocations even when the call operand is still zero
            # in the relocatable object. Reject unknown or bulk helpers.
            reloc = re.search(r"R_X86_64_\w+\s+(\S+)", line)
            if reloc:
                target = re.fullmatch(r"(pv_f[0-9]+)-0x0*4", reloc[1])
                if not target:
                    raise ValueError(f"{name} has unexpected relocation {reloc[1]}")
                todo.append(target[1])
            alloc = re.search(r"\bsub\s+\$(0x[0-9a-f]+),%rsp", line)
            if alloc:
                frames[name] += int(alloc[1], 16)
            if re.search(r"\brep[ z]*\s+(movs|stos)", line):
                raise ValueError(f"{name} emits a bulk move or fill")
    # There is room for one real 8 KiB buffer plus small frames. Counting
    # each helper once is a structural test, not a peak stack measurement.
    if sum(frames.values()) >= 2 * 8192:
        raise ValueError(f"more than one buffer reserved in {frames}")
    print(obj.stem, "stack adjustments in bytes", frames)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    args = parser.parse_args()
    source = Path(__file__).with_suffix(".prvb")
    with tempfile.TemporaryDirectory() as tmp:
        for backend in ("cranelift", "llvm"):
            obj = Path(tmp) / (backend + ".o")
            subprocess.run([args.compiler.resolve(), "build", source, "--chapter13",
                            "--profile", "release", "--backend", backend,
                            "--emit", "obj", "-o", obj], check=True)
            inspect(obj)


if __name__ == "__main__":
    main()

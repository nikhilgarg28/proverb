"""Compare actual release instructions with direct controls on x86-64 ELF.

An exported Cranelift symbol is an ABI adapter. Follow its single call and
check both pieces. Comparing only the adapters hides all conversion costs.
LLVM emits the implementation in the exported symbol.
"""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile


def output(*cmd):
    return subprocess.check_output(cmd, text=True)


def read_bodies(obj):
    # Use the ELF symbol sizes to exclude alignment between functions.
    symbols = {}
    for line in output("nm", "-S", obj).splitlines():
        parts = line.split()
        if len(parts) == 4 and parts[2] in ("t", "T"):
            symbols[parts[3]] = (int(parts[0], 16), int(parts[1], 16))
    raw = obj.with_suffix(".text")
    subprocess.run(["objcopy", "-O", "binary", "-j", ".text", obj, raw], check=True)
    code = raw.read_bytes()
    relocs = []
    for line in output("objdump", "-r", "-j", ".text", obj).splitlines():
        m = re.match(r"^([0-9a-f]+)\s+(\S+)\s+(.+)", line)
        if m:
            relocs.append((int(m[1], 16), m[2], m[3]))

    def body(name):
        start, size = symbols[name]
        fixes = [(off - start, kind, dest) for off, kind, dest in relocs if start <= off < start + size]
        data = code[start:start + size]
        if not size or len(data) != size:
            raise ValueError(f"missing instructions for {name}")
        return data, fixes

    return body


def implementations(obj):
    body = read_bodies(obj)

    def implementation(name):
        data, fixes = body(name)
        if not fixes:
            return (data,), []
        if len(fixes) == 1 and fixes[0][1] == "R_X86_64_PLT32":
            m = re.fullmatch(r"(pv_f[0-9]+)-0x0*4", fixes[0][2])
            if m:
                core, more = body(m[1])
                # At 128 bytes even the direct Cranelift control uses
                # memmove. Keep its exact offset, kind and destination
                # in the comparison, and reject any conversion call.
                bulk_copy = (name in ("thirty_two", "thirty_two_direct")
                             and len(more) == 1 and more[0][1] == "R_X86_64_GOTPCREL"
                             and re.fullmatch(r"memmove-0x0*4", more[0][2]))
                # These controls call a shared payload consumer. The
                # direct version must call the very same symbol at
                # the same offset. Never ignore the relocation.
                consumer = (name.startswith("open_only")
                            or re.fullmatch(r"(open_|finish_)?associated(_direct)?", name))
                if not more or bulk_copy or (consumer and len(more) == 1):
                    return (data, core), more
        raise ValueError(f"unexpected relocation or surviving call in {name}")

    return implementation


STRUCTURAL = (
    "leaf", "record", "array", "open_only", "finish_only",
    "prefix", "arithmetic_prefix", "generic", "vacant", "wider",
    "thirty_two", "open_only_pair", "finish_only_pair",
    "rows", "open_only_rows", "finish_only_rows",
    "associated", "open_associated", "finish_associated",
    "symbolic", "open_only_symbolic", "finish_only_symbolic",
    "saved_model",
)


def inspect(obj, controls=STRUCTURAL):
    implementation = implementations(obj)
    for name in controls:
        direct = implementation(name + "_direct")
        actual = implementation(name)
        if direct != actual:
            raise ValueError(f"{obj.stem} {name} differs from its direct control")
        print(obj.stem, name, "+".join(str(len(part)) for part in actual[0]), "bytes identical")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    args = parser.parse_args()
    source = Path(__file__).with_suffix(".prvb")
    with tempfile.TemporaryDirectory() as tmp:
        for backend in ("cranelift", "llvm"):
            for stem, suite, controls in (
                (backend, source, STRUCTURAL),
                (backend + "-steps", source.with_name("steps.prvb"), ("erased_step",)),
            ):
                target = Path(tmp) / (stem + ".o")
                subprocess.run([args.compiler.resolve(), "build", suite, "--chapter13",
                                "--profile", "release", "--backend", backend,
                                "--emit", "obj", "-o", target], check=True)
                inspect(target, controls)


if __name__ == "__main__":
    main()

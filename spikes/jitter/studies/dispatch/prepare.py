"""Fixture generator for Proverb's Cranelift dev ELF on Linux x86-64.
Change call relocation targets only. The experiment never writes executable memory.
"""

import os, struct, subprocess, sys
from pathlib import Path


def run(*args):
    subprocess.run(args, check=True)


def build(src, out):
    Path("in").mkdir(exist_ok=True)
    Path("in/a.prvb").write_text(src)
    run(
        sys.argv[1],
        "build",
        "--loose",
        "in",
        "--backend",
        "cranelift",
        "--emit",
        "obj",
        "-o",
        out,
    )


p = "pub extern fn bench(x: u32) -> u32 { f1(x) }\n"
p += "".join(f"fn f{i}(x: u32) -> u32 {{ f{i + 1}(x + 1) }}\n" for i in range(1, 99))
p += "fn f99(x: u32) -> u32 { x + 1 }\n"
build(p, "one.o")
Path("a.prvb").write_text(p + "fn main() -> u32 { bench(0) }\n")
Path("b.prvb").write_text(Path("a.prvb").read_text().replace("{ x + 1 }", "{ x + 2 }"))
build("pub extern fn replacement(x: u32) -> u32 { x + 2 }\n", "leaf.o")
with open("jump.S", "w") as f:
    for i in range(100):
        f.write(f""".section .text.stubs,"ax",@progbits
.balign 8
.globl gate{i}
gate{i}:
    jmp *slot{i}(%rip)
.data
.balign 8
.globl slot{i}
slot{i}:
    .quad pv_f{i}
""")
    f.write('.section .note.GNU-stack,"",@progbits\n')
run("as", "-o", "jump.o", "jump.S")
run(
    "objcopy", *[f"--globalize-symbol=pv_f{i}" for i in range(100)], "one.o", "public.o"
)
run("ld", "-r", "-o", "direct.o", "public.o", "jump.o")
data = bytearray(Path("direct.o").read_bytes())
assert data[:6] == b"\x7fELF\2\1"
off = struct.unpack_from("<Q", data, 40)[0]
count, stridx = struct.unpack_from("<HH", data, 60)
sections = [struct.unpack_from("<IIQQQQIIQQ", data, off + 64 * i) for i in range(count)]


def name(tab, index):
    pos = sections[tab][4] + index
    return data[pos : data.index(0, pos)].decode()


byname = {name(stridx, sec[0]): sec for sec in sections}
rel = byname[".rela.text"]
table = sections[rel[6]]
symbols = [
    name(table[6], struct.unpack_from("<I", data, at)[0])
    for at in range(table[4], table[4] + table[5], table[9])
]
calls = {}
leaf_only = bytearray(data)
for at in range(rel[4], rel[4] + rel[5], rel[9]):
    pc, kind, index = struct.unpack_from("<QII", data, at)
    if kind != 4:
        continue  # R_X86_64_PLT32
    assert symbols[index].startswith("pv_f")
    i = int(symbols[index][4:])
    calls[pc] = i
    struct.pack_into("<I", data, at + 12, symbols.index(f"gate{i}"))
    if i == 99:
        struct.pack_into("<I", leaf_only, at + 12, symbols.index("gate99"))
assert sorted(calls.values()) == list(range(100))
Path("indirect.o").write_bytes(data)
Path("boundary.o").write_bytes(leaf_only)
Path("calls.txt").write_text("".join(f"{pc} {i}\n" for pc, i in calls.items()))
for form in ["direct", "indirect", "boundary"]:
    run("objcopy", "-O", "binary", "-j", ".text", form + ".o", form + ".text")
    assert Path(form + ".text").read_bytes() == Path("direct.text").read_bytes()
other = []
for at in range(rel[4], rel[4] + rel[5], rel[9]):
    pc, kind, index = struct.unpack_from("<QII", data, at)
    if kind != 4:
        assert kind == 9, kind
        other.append(pc)
Path("got.txt").write_text("".join(f"{pc}\n" for pc in other))
run("gcc", "-O2", "-fPIC", "-shared", "timing.c", "-o", "timing.so")
for name, extra in [("regular", []), ("fixed", ["-Wl,--no-relax"])]:
    run("gcc", "-shared", "-Wl,-Bsymbolic", *extra, "-o", name + ".so", "direct.o")

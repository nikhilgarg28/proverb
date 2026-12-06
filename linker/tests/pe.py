"""Compare AMD64 PE linking with lld-link and export one native execution fixture."""
import argparse
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile


def run(*cmd):
    return subprocess.run(cmd, check=True, stdout=subprocess.PIPE)


def sections(image):
    data = image.read_bytes()
    header, = struct.unpack_from("<I", data, 60)
    assert data[header:header + 4] == b"PE\0\0"
    machine, count, _, _, _, optional, _ = struct.unpack_from("<HHIIIHH", data, header + 4)
    assert machine == 0x8664
    entry, = struct.unpack_from("<I", data, header + 40)
    result = {}
    for i in range(count):
        name, length, rva, raw, pos = struct.unpack_from("<8sIIII", data, header + 24 + optional + 40*i)
        assert length <= raw and pos + raw <= len(data)
        result[name.rstrip(b"\0")] = (rva, data[pos:pos + length])
    return entry, result


def check(linker, root, output):
    def assemble(name, asm):
        source = root / f"{name}.s"
        source.write_text(asm)
        elf = source.with_suffix(".o")
        obj = source.with_suffix(".obj")
        run("as", "-o", elf, source)
        run("objcopy", "-O", "pe-x86-64", elf, obj)
        return obj

    start = assemble("start", ".text\n.globl entry\nentry: jmp answer\n")
    answer = assemble("answer", ".text\n.globl answer\nanswer: mov datum@PLT(%rip), %eax\nret\n")
    data = assemble("data", '.section .rdata,"a"\n.globl datum\ndatum: .long 42\n')
    image = root / "image.exe"
    args = [linker, "--target", "x86_64-pc-windows-msvc", "--entry", "entry", "-o", image]
    rust = run("rustc", "-vV").stdout.decode()
    host = next(s.split()[1] for s in rust.splitlines() if s.startswith("host:"))
    sysroot = Path(run("rustc", "--print", "sysroot").stdout.decode().strip())
    lld = sysroot / "lib/rustlib" / host / "bin/rust-lld"
    reference = root / "reference.exe"
    def compare():
        run(*args, start, answer, data)
        run(lld, "-flavor", "link", "/entry:entry", "/subsystem:console", "/nodefaultlib",
            "/fixed", f"/out:{reference}", start, answer, data)
        assert sections(image) == sections(reference)
    compare()
    if output:
        shutil.copyfile(image, output)

    # COFF stores the signed addend in the source bytes. Exercise REL32 and
    # every biased REL32_n variant, independently of the assembler's choice.
    raw = bytearray(answer.read_bytes())
    reloc, = struct.unpack_from("<I", raw, 20 + 24)
    data_at, = struct.unpack_from("<I", raw, 20 + 20)
    site, = struct.unpack_from("<I", raw, reloc)
    assert struct.unpack_from("<H", raw, reloc + 8) == (4,)
    for bias in range(6):
        struct.pack_into("<H", raw, reloc + 8, 4 + bias)
        struct.pack_into("<i", raw, data_at + site, -15 + bias)
        answer.write_bytes(raw)
        compare()
    good = image.read_bytes()
    for mutation in ("unsupported", "truncated", "unresolved"):
        bad = bytearray(raw)
        if mutation == "unsupported":
            struct.pack_into("<H", bad, reloc + 8, 1)
        elif mutation == "truncated":
            struct.pack_into("<I", bad, 20 + 24, len(bad) + 16)
        else:
            bad = bad.replace(b"datum\x00", b"other\x00")
        answer.write_bytes(bad)
        failed = subprocess.run([*args, start, answer, data], capture_output=True)
        assert failed.returncode == 2, (mutation, failed.stderr)
        assert image.read_bytes() == good


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("linker")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        check(args.linker, Path(directory), args.output)

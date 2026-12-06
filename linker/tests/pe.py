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
        assert pos + raw <= len(data)
        result[name.rstrip(b"\0")] = (rva, data[pos:pos + min(raw, length)].ljust(length, b"\0"))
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
    zero = assemble("zero", ".bss\n.balign 32\n.globl zeros\nzeros: .space 65536\n")
    read_zero = assemble("read-zero", ".text\n.globl entry\nentry: mov zeros@PLT(%rip),%eax\nret\n")
    target_data = assemble("init", ".data\n.long 17\n")
    for objects in ([read_zero, zero], [read_zero, zero, target_data]):
        run(*args, *objects)
        run(lld, "-flavor", "link", "/entry:entry", "/subsystem:console", "/nodefaultlib",
            "/fixed", f"/out:{reference}", *objects)
        assert sections(image) == sections(reference)
        assert len(image.read_bytes()) < 4096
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

    # Two framed functions with genuinely different stack allocations. Put
    # the input rows in reverse order. Compare the unwind data the OS sees
    # after resolving RVAs (lld merges .xdata into its .rdata section).
    frame = assemble("frames", """.text
.globl entry, first_end, second, second_end
entry: sub $40,%rsp
call second
add $40,%rsp
ret
first_end:
second: sub $136,%rsp
mov slot@PLT(%rip),%rax
mov (%rax),%eax
add zero_tail@PLT(%rip),%eax
add $136,%rsp
ret
second_end:
.section .xdata,"a"
.balign 4
.globl small,large
small: .byte 1,7,2,0,7,1,17,0
.space 4
large: .byte 1,4,1,0,4,0x42,0,0
""")
    table = assemble("table", """.section .pdata,"a"
.balign 4
.long second, second_end, small
.long entry, first_end, large
""")
    pointers = assemble("pointers", """.data
.balign 8
.globl slot
slot: .quad datum
.space 4096
.quad datum
.long 42
""")
    target = assemble("target", ".data\n.globl datum\ndatum: .long 42\n.bss\n.balign 8\n.space 65528\n.globl zero_tail\nzero_tail: .space 8\n")
    raw = bytearray(table.read_bytes())
    section_count, = struct.unpack_from("<H", raw, 2)
    pdata = next(20+40*i for i in range(section_count) if raw[20+40*i:26+40*i] == b".pdata")
    reloc, = struct.unpack_from("<I", raw, pdata + 24)
    # GNU objcopy emits ADDR32 for .long. PE runtime function rows use ADDR32NB.
    for i in range(6):
        struct.pack_into("<H", raw, reloc + 10*i + 8, 3)
    table.write_bytes(raw)
    run(*args, frame, table, pointers, target)
    run(lld, "-flavor", "link", "/entry:entry", "/subsystem:console", "/nodefaultlib",
        "/dynamicbase", f"/out:{reference}", frame, table, pointers, target)

    def exception_rows(exe):
        content = exe.read_bytes()
        pe, = struct.unpack_from("<I", content, 60)
        base, length = struct.unpack_from("<II", content, pe + 24 + 112 + 3*8)
        entry_rva, mapped = sections(exe)
        def at(rva, size):
            for origin, contents in mapped.values():
                if origin <= rva and rva + size <= origin + len(contents):
                    return contents[rva-origin:rva-origin+size]
            raise AssertionError("unmapped unwind RVA")
        assert length == 24
        def unwind(info):
            slots = at(info, 4)[2]
            return at(info, 4 + 4*((slots+1)//2))
        return [(begin - entry_rva, end - entry_rva, unwind(info))
                for begin, end, info in struct.iter_unpack("<III", at(base, length))]
    def base_relocations(exe):
        content = exe.read_bytes()
        header, = struct.unpack_from("<I", content, 60)
        optional = header + 24
        image_base, = struct.unpack_from("<Q", content, optional + 24)
        dll_flags, = struct.unpack_from("<H", content, optional + 70)
        assert dll_flags & 0x40
        _, mapped = sections(exe)
        address, size = struct.unpack_from("<II", content, optional + 112 + 5*8)
        assert mapped[b".reloc"][0] == address
        directory = mapped[b".reloc"][1]
        assert len(directory) == size
        data_rva, payload = mapped[b".data"]
        pos = 0
        sites = []
        while pos < size:
            page, length = struct.unpack_from("<II", directory, pos)
            assert page % 4096 == 0 and 8 < length <= size-pos and length % 4 == 0
            for (fixup,) in struct.iter_unpack("<H", directory[pos+8:pos+length]):
                if fixup == 0:
                    continue
                assert fixup >> 12 == 10
                offset = page + (fixup & 4095) - data_rva
                pointer, = struct.unpack_from("<Q", payload, offset)
                dest = pointer - image_base - data_rva
                assert struct.unpack_from("<I", payload, dest) == (42,)
                sites.append((offset, dest))
            pos += length
        return sites
    fixups = base_relocations(image)
    assert fixups == base_relocations(reference) and [offset for offset, _ in fixups] == [0, 4104]
    rows = exception_rows(image)
    assert rows == exception_rows(reference)
    assert rows[0][0] == 0 and rows[0][1] == rows[1][0] and rows[0][2][5] == 0x42
    if output:
        shutil.copyfile(image, output)
    good = image.read_bytes()
    valid_frame = frame.read_bytes()
    count, = struct.unpack_from("<H", valid_frame, 2)
    xdata = next(20+40*i for i in range(count) if valid_frame[20+40*i:26+40*i] == b".xdata")
    at, = struct.unpack_from("<I", valid_frame, xdata + 20)
    for offset, change in ((0, 9), (1, 127), (2, 250), (4, 8), (5, 15), (5, 0x11), (5, 0x21), (6, 0)):
        damaged = bytearray(valid_frame)
        damaged[at + offset] = change
        frame.write_bytes(damaged)
        rejected = subprocess.run([*args, frame, table, pointers, target], capture_output=True)
        assert rejected.returncode == 2 and image.read_bytes() == good
    # Exercise the unscaled 32-bit encoding with the same effective size.
    # Its two operand slots count toward CountOfCodes and require padding.
    alternate = bytearray(valid_frame)
    alternate[at:at+12] = bytes([1, 7, 3, 0, 7, 0x11, 136, 0, 0, 0, 0, 0])
    frame.write_bytes(alternate)
    run(*args, frame, table, pointers, target)
    run(lld, "-flavor", "link", "/entry:entry", "/subsystem:console", "/nodefaultlib",
        "/dynamicbase", f"/out:{reference}", frame, table, pointers, target)
    assert exception_rows(image) == exception_rows(reference)
    alternate[at+6] = 137
    frame.write_bytes(alternate)
    assert subprocess.run([*args, frame, table, pointers, target], capture_output=True).returncode == 2
    frame.write_bytes(valid_frame)
    run(*args, frame, table, pointers, target)
    assert image.read_bytes() == good
    # Duplicate the first row's three relocation targets.
    for i in range(3):
        raw[reloc+(i+3)*10+4:reloc+(i+3)*10+8] = raw[reloc+i*10+4:reloc+i*10+8]
    table.write_bytes(raw)
    rejected = subprocess.run([*args, frame, table, pointers, target], capture_output=True)
    assert rejected.returncode == 2 and b"overlapping runtime" in rejected.stderr, rejected.stderr
    assert image.read_bytes() == good


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("linker")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        check(args.linker, Path(directory), args.output)

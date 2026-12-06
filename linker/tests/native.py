"""Exercise the installed Proverb compiler and both static link paths on Linux x86-64."""
import argparse
import os
from pathlib import Path
import subprocess
import struct
import tempfile


def run(*args, **kwargs):
    return subprocess.run(args, check=True, **kwargs)


def check(compiler, linker, work):
    source = work / "answer.prvb"
    source.write_text("pub extern fn answer() -> u32 { 42u32 }\n")
    obj = work / "answer.o"
    run(compiler, "build", "--backend", "cranelift", "--emit", "obj", source, "-o", obj)
    start = work / "entry.s"
    start.write_text("""
.text
.globl _start
_start:
    call answer
    mov %eax, %edi
    mov $60, %eax
    syscall
.section .note.GNU-stack,"",@progbits
""")
    entry = work / "entry.o"
    run("as", "-o", entry, start)
    image = work / "image"
    baseline = work / "reference"
    run("ld", "-static", "-o", baseline, entry, obj)
    run(linker, "--audit", "-o", image, entry, obj)
    assert subprocess.run([baseline]).returncode == 42
    assert subprocess.run([image]).returncode == 42
    run(linker, "--check-image", image, entry, obj)
    # Change the relocation on the entry's call without changing its opcode.
    damaged = bytearray(image.read_bytes())
    entry_va = struct.unpack_from("<Q", damaged, 24)[0]
    for ph in range(64, 64 + 56 * struct.unpack_from("<H", damaged, 56)[0], 56):
        kind, flags, offset, address, _, size = struct.unpack_from("<IIQQQQ", damaged, ph)
        if kind == 1 and flags & 1 and address <= entry_va < address + size:
            site = offset + entry_va - address
            assert damaged[site] == 0xe8
            damaged[site + 1] ^= 1
            break
    else:
        raise AssertionError("entry has no executable mapping")
    corrupt = work / "corrupt"
    corrupt.write_bytes(damaged)
    rejected = subprocess.run([linker, "--check-image", corrupt, entry, obj], capture_output=True)
    assert rejected.returncode and b"relocation disagrees" in rejected.stderr, rejected.stderr
    expected = image.read_bytes()
    run(linker, "--audit", "-o", image, entry, obj)
    assert image.read_bytes() == expected

    cache = work / "linked-objects"
    warm = [linker, "--audit", "--cache-dir", cache, "--stats", "--previous", image, "-o", image, entry, obj]
    assert b"reused 0 of 2" in run(*warm, capture_output=True).stderr
    assert b"reused 2 of 2" in run(*warm, capture_output=True).stderr
    assert image.read_bytes() == expected
    for receipt in cache.iterdir():
        receipt.write_bytes(b"damaged")
    assert b"reused 0 of 2" in run(*warm, capture_output=True).stderr

    # Keep answer's layout fixed but change its code. The unchanged caller
    # should hit and the image should equal the uncached result byte-for-byte.
    source.write_text("pub extern fn answer() -> u32 { 43u32 }\n")
    run(compiler, "build", "--backend", "cranelift", "--emit", "obj", source, "-o", obj)
    assert b"reused 1 of 2" in run(*warm, capture_output=True).stderr
    run(linker, "--audit", "-o", baseline, entry, obj)
    assert image.read_bytes() == baseline.read_bytes()
    assert subprocess.run([image]).returncode == 43
    expected = image.read_bytes()

    # A failed candidate must preserve the previous runnable image.
    missing = subprocess.run([linker, "-o", image, entry], capture_output=True)
    assert missing.returncode and b"unresolved symbol" in missing.stderr
    assert image.read_bytes() == expected

    # This allocatable custom section has semantics outside the native subset.
    extra = work / "extra.s"
    extra.write_text('.section custom,"a"\n.byte 42\n.section .note.GNU-stack,"",@progbits\n')
    other = work / "extra.o"
    run("as", "-o", other, extra)
    fallback = run(linker, "--fallback", "ld", "-o", image, entry, obj, other, capture_output=True)
    assert b"system link" in fallback.stderr
    assert subprocess.run([image]).returncode == 43

    # Exercise the real build driver, including its ordinary hosted fallback.
    package = work / "demo"
    (package / "src").mkdir(parents=True)
    manifest = package / "Proverb.toml"
    manifest.write_text('[package]\nname = "demo"\n')
    main = package / "src/main.prvb"
    main.write_text("fn main() -> u32 { 42u32 }\n")
    build = [compiler, "build", "--manifest-path", manifest, "--bin", "demo",
             "--dev-linker", "auto", "-o", image]
    result = run(*build, env=dict(os.environ, PROVERB_LINK=linker), capture_output=True)
    assert b"fallback" not in result.stderr, result.stderr
    assert subprocess.run([image]).returncode == 42
    assert b"INTERP" not in subprocess.check_output(["readelf", "-l", image])
    result = run(*build, env=dict(os.environ, PROVERB_LINK=str(work / "absent")), capture_output=True)
    assert b"fallback" in result.stderr
    assert subprocess.run([image]).returncode == 42


def forced_move(linker, work):
    # Block the first generation in read(0) until the second has been published.
    entry = work / "wait.s"
    entry.write_text("""
.text
.globl _start
_start:
    sub $16,%rsp
    xor %eax,%eax
    xor %edi,%edi
    mov %rsp,%rsi
    mov $1,%edx
    syscall
    call pv_dev_61
    mov %eax,%edi
    mov $60,%eax
    syscall
.section .note.GNU-stack,"",@progbits
""")
    caller = work / "wait.o"
    mod = work / "callee.o"
    src = work / "callee.s"
    run("as", "-o", caller, entry)
    output = work / "live"
    cache = work / "move-cache"
    def build(padding, value):
        src.write_text(f"""
.text
{f".space {padding},0x90" if padding else ""}
.globl pv_dev_61
.hidden pv_dev_61
.type pv_dev_61,@function
pv_dev_61:
    mov ${value},%eax
    ret
.section .note.GNU-stack,"",@progbits
""")
        run("as", "-o", mod, src)
        return run(linker, "--audit", "--stats", "--cache-dir", cache, "--previous", output,
                   "-o", output, caller, mod, capture_output=True)
    build(0, 41)
    with subprocess.Popen([output], stdin=subprocess.PIPE) as old:
        rebuilt = build(8192, 43)
        assert b"reused 1 of 2" in rebuilt.stderr, rebuilt.stderr
        assert subprocess.run([output], input=b"x").returncode == 43
        old.communicate(input=b"x", timeout=5)
        assert old.returncode == 41


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler")
    parser.add_argument("linker")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        check(args.compiler, str(Path(args.linker).resolve()), Path(directory))
        forced_move(str(Path(args.linker).resolve()), Path(directory))

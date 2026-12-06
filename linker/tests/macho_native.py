"""Exercise the actual standalone linker and its generation cache on Apple Silicon."""

import argparse
import json
import os
from pathlib import Path
import platform
import re
import select
import shlex
import signal
import subprocess
import tempfile


def verify(executable, expected=42):
    subprocess.run(["codesign", "--verify", "--strict", executable], check=True)
    status = subprocess.run([executable]).returncode
    assert status == expected, f"{executable} exited with {status} (expected {expected})"


def assemble(source, output):
    subprocess.run(["xcrun", "clang", "-arch", "arm64", "-mmacosx-version-min=11.0",
                    "-c", source, "-o", output], check=True)


def check(linker, root, expect_clone):
    inputs = []
    for name in ("entry", "value"):
        asm = Path(__file__).with_name(f"macho_{name}.s")
        obj = root / f"{name}.o"
        assemble(asm, obj)
        inputs.append(obj)
    cache = root / "cache"
    image = root / "image"
    command = [linker, "--entry", "_main", "--cache-dir", cache, "--stats",
               "--previous", image, "-o", image, *inputs]

    def link(expected, *options):
        result = subprocess.run([*command, *options], check=True, capture_output=True, text=True)
        assert expected in result.stderr, result.stderr
        verify(image)
        return result.stderr

    link("linked target executable")
    original = image.read_bytes()
    with image.open("rb") as old:
        report = link("reused target executable")
        if expect_clone:
            assert "publication cloned=true written=0" in report, report
        assert image.stat().st_ino != os.fstat(old.fileno()).st_ino
    assert image.read_bytes() == original
    link("linked target executable", "--audit")
    assert image.read_bytes() == original
    subprocess.run([linker, "--entry", "_main", "--check-image", image, *inputs], check=True)

    generation, = cache.glob("generation-*")
    generation.write_bytes(b"damaged private generation")
    link("linked target executable")
    assert image.read_bytes() == generation.read_bytes() == original

    inputs[-1].write_bytes(b"unrecognized object")
    rejected = subprocess.run(command, capture_output=True, text=True)
    assert rejected.returncode == 2, rejected.stderr
    assert image.read_bytes() == original
    verify(image)


def check_concurrent_publication(linker, root):
    entry_source = Path(__file__).with_name("macho_entry.s").read_text()
    # The child announces that its old generation is running, then blocks
    # until the parent replaces the output and allows it to read its own data.
    entry_source = entry_source.replace("    bl _dispatch", """    cmp w0, #2
    b.lt Ldispatch
    sub sp, sp, #16
    mov w0, #1
    mov x1, sp
    mov w2, #1
    mov w3, #82
    strb w3, [sp]
    mov x16, #4
    svc #0x80
    mov w0, #0
    mov x1, sp
    mov w2, #1
    mov x16, #3
    svc #0x80
    add sp, sp, #16
Ldispatch:
    bl _dispatch""", 1)
    assembly = root / "waiting.s"
    entry = root / "waiting.o"
    assembly.write_text(entry_source)
    assemble(assembly, entry)

    value_source = Path(__file__).with_name("macho_value.s").read_text()
    definition = root / "answer.s"
    old = root / "old.o"
    edited = root / "edited.o"
    definition.write_text(value_source)
    assemble(definition, old)
    definition.write_text(value_source.replace(".long 42", ".long 43"))
    assemble(definition, edited)

    image = root / "concurrent-image"
    command = [linker, "--entry", "_main", "--cache-dir", root / "concurrent-cache",
               "--previous", image, "-o", image, entry]
    subprocess.run([*command, old], check=True)
    old_inode = image.stat().st_ino
    with subprocess.Popen([image, "wait"], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as child:
        try:
            ready, _, _ = select.select([child.stdout], [], [], 10)
            assert ready and child.stdout.read(1) == b"R", "old executable did not start"
            writers = [subprocess.Popen([*command, edited, "--audit"]) for _ in range(3)]
            try:
                for writer in writers:
                    assert writer.wait(timeout=10) == 0, writer.returncode
            finally:
                for writer in writers:
                    if writer.poll() is None:
                        writer.kill()
                        writer.wait()
            assert old_inode != image.stat().st_ino
            verify(image, 43)
            child.communicate(b"x", timeout=10)
            assert child.returncode == 42, child.returncode
        finally:
            if child.poll() is None:
                child.kill()


def check_runtime_binding(linker, root):
    asm = root / "runtime-binding.s"
    obj = root / "runtime-binding.o"
    image = root / "runtime-binding"
    asm.write_text(""".text
.p2align 2
.globl _main
_main:
    stp x29, x30, [sp, #-16]!
    mov x29, sp
    adrp x0, _argument@PAGE
    add x0, x0, _argument@PAGEOFF
    adrp x16, _strlen@GOTPAGE
    ldr x16, [x16, _strlen@GOTPAGEOFF]
    blr x16
    cmp w0, #42
    b.ne Ldone
    adrp x0, _argument@PAGE
    add x0, x0, _argument@PAGEOFF
    bl _strlen
Ldone:
    ldp x29, x30, [sp], #16
    ret
.section __TEXT,__const
.globl _argument
_argument:
    .asciz "012345678901234567890123456789012345678901"
""")
    assemble(asm, obj)
    subprocess.run([linker, "--entry", "_main", "--audit", "-o", image, obj], check=True)
    verify(image)


def check_cranelift(proverb, root):
    app = root / "main.prvb"
    app.write_text("fn value() -> u32 { 42u32 } fn main() -> u32 { value() }\n")
    program = root / "program"

    def build(source, output, *options):
        subprocess.run([proverb, "build", "--backend", "cranelift", source,
                        "-o", output, *options], check=True)

    build(app, program)
    verify(program)

    app.write_text("fn main() { assert(false); }\n")
    build(app, program)
    aborted = subprocess.run([program], capture_output=True, text=True)
    assert aborted.returncode == -signal.SIGABRT, aborted
    assert aborted.stderr == "proverb: assertion failed\n", aborted.stderr

    library = root / "abi.prvb"
    library.write_text("""pub extern fn prefer(a: u32, b: u32, c: u32, d: u32,
    e: u32, f: u32, g: u32, h: u32, keep: bool, value: u32) -> u32 {
    if keep { value } else { a }
}
""")
    obj = root / "abi.o"
    build(library, obj, "--emit", "obj")
    caller = root / "caller.c"
    caller.write_text("""#include <stdbool.h>
#include <stdint.h>
extern uint32_t prefer(uint32_t, uint32_t, uint32_t, uint32_t, uint32_t,
                       uint32_t, uint32_t, uint32_t, bool, uint32_t);
int main(void) {
    if (prefer(7, 1, 2, 3, 4, 5, 6, 8, true, 42) != 42) return 1;
    if (prefer(7, 1, 2, 3, 4, 5, 6, 8, false, 42) != 7) return 2;
    return 0;
}
""")
    subprocess.run(["xcrun", "clang", caller, obj, "-o", program], check=True)
    subprocess.run([program], check=True)


def check_driver(proverb, linker, root):
    manifest = root / "Proverb.toml"
    manifest.write_text('[package]\nname = "apple_link"\n')
    src = root / "src"
    src.mkdir()
    (src / "main.prvb").write_text("mod values; fn main() -> u32 { values::value() }\n")
    values = src / "values.prvb"
    program = root / "proverb-app"
    timings = root / "timings.json"
    env = dict(os.environ, PROVERB_LINK=str(linker))
    env.pop("MACOSX_DEPLOYMENT_TARGET", None)
    options = ["--backend", "cranelift", "--dev-linker", "auto", "--manifest-path", manifest,
               "--timings-json", timings]

    def read_link(expected):
        stages = json.loads(timings.read_text())["stages"]
        link, = (stage for stage in stages if stage["stage"] == "dev-link")
        assert link["linker"] == expected, link
        return link

    def build(expected, *extra):
        subprocess.run([proverb, "build", *options, "-o", program, *extra], env=env, check=True)
        return read_link(expected)

    for value in (42, 43):
        values.write_text(f"pub fn value() -> u32 {{ {value}u32 }}\n")
        link = build("proverb")
        verify(program, value)
        if value == 43:
            assert link["delta_objects_sent"] > 0, link
    build("proverb", "--verify-incremental")
    verify(program, 43)
    run = subprocess.run([proverb, "run", *options], cwd=root, env=env)
    assert run.returncode == 43, run.returncode
    read_link("proverb")
    debugger_check = shlex.quote(str(Path(__file__).with_name("macho_backtrace.py").resolve()))
    subprocess.run(["xcrun", "lldb", "--batch", "-o", f"command script import {debugger_check}",
                    "-o", "check_compiler_frames apple_link::values::value main", program],
                   check=True, timeout=30)
    (src / "main.prvb").write_text("fn main() { assert(false); }\n")
    for policy in ("proverb", "system"):
        if policy == "system":
            env["PROVERB_LINK"] = str(root / "missing-proverb-link")
        build(policy)
        aborted = subprocess.run([program], capture_output=True, text=True)
        assert aborted.returncode == -signal.SIGABRT, aborted
        assert aborted.stderr == "proverb: assertion failed\n", aborted.stderr


def check_test_runner(proverb, linker, root):
    manifest = root / "Proverb.toml"
    lib = root / "src" / "lib.prvb"
    timings = root / "test-timings.json"
    lib.write_text("#[test] fn example() { assert(42u32 == 42u32); }\n")
    env = dict(os.environ, PROVERB_LINK=str(linker))
    env.pop("MACOSX_DEPLOYMENT_TARGET", None)

    def run_tests(mode, *extra):
        run = subprocess.run([proverb, "test", "--lib", "--backend", "cranelift",
                              "--manifest-path", manifest, "--dev-linker", mode, "--timings",
                              "--timings-json", timings, *extra],
                             env=env, capture_output=True, text=True)
        assert run.returncode == 0, run.stdout + run.stderr
        passed = [line.removeprefix("test ").removesuffix(" ... ok").rsplit("::", 1)[-1]
                  for line in run.stdout.splitlines() if line.endswith(" ... ok")]
        assert passed == ["example"], run.stdout
        return run.stderr

    run_tests("system")
    native = run_tests("auto")
    assert re.search(r"^\s*test-native-link\s+[\d.]+ ms$", native, re.M), native
    assert "dev linker fallback:" not in native, native
    warm = run_tests("auto")
    assert re.search(r"^\s*test-executable\s+1 reused", warm, re.M), warm
    lib.write_text("#[test] fn example() { assert(43u32 == 43u32); }\n")
    run_tests("auto")
    stages = json.loads(timings.read_text())["stages"]
    link, = (stage for stage in stages if stage["stage"] == "test-native-link")
    assert link["linker"] == "proverb" and link["delta_objects_sent"] > 0, link
    audit = run_tests("auto", "--verify-incremental")
    assert "dev linker fallback:" not in audit, audit


if __name__ == "__main__":
    if (platform.system(), platform.machine()) != ("Darwin", "arm64"):
        raise SystemExit("requires Apple Silicon macOS")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("linker", type=Path)
    parser.add_argument("proverb", type=Path, nargs="?")
    parser.add_argument("--expect-clone", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        linker = args.linker.resolve()
        check(linker, root, args.expect_clone)
        check_concurrent_publication(linker, root)
        check_runtime_binding(linker, root)
        if args.proverb:
            proverb = args.proverb.resolve()
            check_cranelift(proverb, root)
            check_driver(proverb, linker, root)
            check_test_runner(proverb, linker, root)

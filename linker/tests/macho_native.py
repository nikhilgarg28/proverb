"""Exercise the actual standalone linker and its generation cache on Apple Silicon."""

import os
from pathlib import Path
import platform
import signal
import subprocess
import sys
import tempfile


def verify(executable):
    subprocess.run(["codesign", "--verify", "--strict", executable], check=True)
    status = subprocess.run([executable]).returncode
    assert status == 42, f"{executable} exited with {status}"


def check(linker, root):
    inputs = []
    for name in ("entry", "value"):
        asm = Path(__file__).with_name(f"macho_{name}.s")
        obj = root / f"{name}.o"
        subprocess.run(["xcrun", "clang", "-arch", "arm64", "-mmacosx-version-min=11.0",
                        "-c", asm, "-o", obj], check=True)
        inputs.append(obj)
    cache = root / "cache"
    image = root / "image"
    command = [linker, "--entry", "_main", "--cache-dir", cache, "--stats",
               "--previous", image, "-o", image, *inputs]

    def link(expected):
        result = subprocess.run(command, check=True, capture_output=True, text=True)
        assert expected in result.stderr, result.stderr
        verify(image)

    link("linked target executable")
    original = image.read_bytes()
    with image.open("rb") as old:
        link("reused target executable")
        assert image.stat().st_ino != os.fstat(old.fileno()).st_ino
    assert image.read_bytes() == original

    generation, = cache.glob("generation-*")
    generation.write_bytes(b"damaged private generation")
    link("linked target executable")
    assert image.read_bytes() == generation.read_bytes() == original

    inputs[-1].write_bytes(b"unrecognized object")
    rejected = subprocess.run(command, capture_output=True, text=True)
    assert rejected.returncode == 2, rejected.stderr
    assert image.read_bytes() == original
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


if __name__ == "__main__":
    if (platform.system(), platform.machine()) != ("Darwin", "arm64"):
        raise SystemExit("requires Apple Silicon macOS")
    with tempfile.TemporaryDirectory() as directory:
        check(Path(sys.argv[1]).resolve(), Path(directory))
        if len(sys.argv) > 2:
            check_cranelift(Path(sys.argv[2]).resolve(), Path(directory))

"""Exercise the actual standalone linker and its generation cache on Apple Silicon."""

import os
from pathlib import Path
import platform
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


if __name__ == "__main__":
    if (platform.system(), platform.machine()) != ("Darwin", "arm64"):
        raise SystemExit("requires Apple Silicon macOS")
    with tempfile.TemporaryDirectory() as directory:
        check(Path(sys.argv[1]).resolve(), Path(directory))

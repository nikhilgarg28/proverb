"""Exercise the actual standalone linker and its generation cache on Apple Silicon."""

import json
import os
from pathlib import Path
import platform
import signal
import subprocess
import sys
import tempfile


def verify(executable, expected=42):
    subprocess.run(["codesign", "--verify", "--strict", executable], check=True)
    status = subprocess.run([executable]).returncode
    assert status == expected, f"{executable} exited with {status} (expected {expected})"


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

    def link(expected, *options):
        result = subprocess.run([*command, *options], check=True, capture_output=True, text=True)
        assert expected in result.stderr, result.stderr
        verify(image)

    link("linked target executable")
    original = image.read_bytes()
    with image.open("rb") as old:
        link("reused target executable")
        assert image.stat().st_ino != os.fstat(old.fileno()).st_ino
    assert image.read_bytes() == original
    link("linked target executable", "--audit")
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

    def build(expected, *options):
        subprocess.run([proverb, "build", "--backend", "cranelift", "--dev-linker", "auto",
                        "--manifest-path", manifest, "--timings-json", timings, "-o", program,
                        *options],
                       env=env, check=True)
        stages = json.loads(timings.read_text())["stages"]
        link, = (stage for stage in stages if stage["stage"] == "dev-link")
        assert link["linker"] == expected, link
        return link

    for value in (42, 43):
        values.write_text(f"pub fn value() -> u32 {{ {value}u32 }}\n")
        link = build("proverb")
        verify(program, value)
        if value == 43:
            assert link["delta_objects_sent"] > 0, link
    build("proverb", "--verify-incremental")
    verify(program, 43)
    (src / "main.prvb").write_text("fn main() { assert(false); }\n")
    build("system")
    aborted = subprocess.run([program], capture_output=True, text=True)
    assert aborted.returncode == -signal.SIGABRT, aborted
    assert aborted.stderr == "proverb: assertion failed\n", aborted.stderr


def check_hosted_tests(proverb, root):
    manifest = root / "Proverb.toml"
    (root / "src" / "lib.prvb").write_text("#[test] fn example() { assert(42u32 == 42u32); }\n")
    run = subprocess.run([proverb, "test", "--lib", "--backend", "cranelift",
                          "--manifest-path", manifest], capture_output=True, text=True, check=True)
    passed = [line.removesuffix(" ... ok").rsplit("::", 1)[-1]
              for line in run.stdout.splitlines() if line.endswith(" ... ok")]
    assert passed == ["example"], run.stdout


if __name__ == "__main__":
    if (platform.system(), platform.machine()) != ("Darwin", "arm64"):
        raise SystemExit("requires Apple Silicon macOS")
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        linker = Path(sys.argv[1]).resolve()
        check(linker, root)
        if len(sys.argv) > 2:
            proverb = Path(sys.argv[2]).resolve()
            check_cranelift(proverb, root)
            check_driver(proverb, linker, root)
            check_hosted_tests(proverb, root)

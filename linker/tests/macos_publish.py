"""Exercise clone, patch, ad hoc sign and execution on a real Apple Silicon filesystem."""
import argparse
import ctypes
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile
import time


def measure(result, name, fn):
    start = time.perf_counter_ns()
    value = fn()
    result[name] = (time.perf_counter_ns() - start) / 1e6
    return value


def check(root, export):
    source = root / "entry.c"
    previous = root / "previous"
    candidate = root / "candidate"
    source.write_text('''
#include <stdio.h>
static const char text[] = "proverb-generation-one";
int main(int argc, char **argv) {
    if (argc > 1) { puts("ready"); fflush(stdout); if (getchar() == EOF) return 1; }
    return puts(text) < 0;
}
''')
    subprocess.run(["xcrun", "clang", source, "-o", previous], check=True)
    libc = ctypes.CDLL(None, use_errno=True)
    libc.clonefile.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_int]
    def clone():
        if libc.clonefile(os.fsencode(previous), os.fsencode(candidate), 0):
            err = ctypes.get_errno()
            raise OSError(err, os.strerror(err))
        assert candidate.stat().st_ino != previous.stat().st_ino

    result = {}
    with subprocess.Popen([previous, "wait"], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as old:
        try:
            assert old.stdout.readline() == b"ready\n"
            measure(result, "clone_ms", clone)
            def patch():
                with candidate.open("r+b") as file:
                    data = file.read()
                    needle = b"proverb-generation-one"
                    assert data.count(needle) == 1
                    file.seek(data.index(needle))
                    file.write(b"proverb-generation-two")
            measure(result, "patch_ms", patch)
            measure(result, "sign_ms", lambda: subprocess.run(
                ["codesign", "--force", "--sign", "-", candidate], check=True))
            subprocess.run(["codesign", "--verify", "--strict", candidate], check=True)
            output = measure(result, "exec_to_exit_ms", lambda: subprocess.check_output([candidate]))
            assert output == b"proverb-generation-two\n"
            output, _ = old.communicate(b"x", timeout=5)
            assert old.returncode == 0 and output == b"proverb-generation-one\n"
        finally:
            if old.poll() is None:
                old.kill()
    if export is not None:
        export.mkdir(parents=True, exist_ok=True)
        for path in (previous, candidate):
            shutil.copyfile(path, export / path.name)
    print(json.dumps(result))


if __name__ == "__main__":
    if (platform.system(), platform.machine()) != ("Darwin", "arm64"):
        raise SystemExit("requires Apple Silicon macOS")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory), args.export)

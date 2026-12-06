"""Exercise PE generation handoff while Windows has the prior executable mapped."""
import json
import os
from pathlib import Path
import platform
import shutil
import struct
import subprocess
import tempfile
import time


def check(root):
    first = root / "program.1.exe"
    second = root / "program.2.exe"
    current = root / "current"
    current.write_text(first.name)
    source = root / "wait.rs"
    source.write_text("""
use std::io::{Read, Write};
fn main() {
    if std::env::args().len() > 1 {
        println!("ready");
        std::io::stdout().flush().unwrap();
        std::io::stdin().read_exact(&mut [0]).unwrap();
    }
    println!("proverb-generation-one");
}
""")
    subprocess.run(["rustc", "-C", "debuginfo=0", source, "-o", first], cwd=root, check=True)
    with subprocess.Popen([first, "wait"], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as old:
        try:
            assert old.stdout.readline().strip() == b"ready"
            start = time.perf_counter_ns()
            pending = root / "candidate.tmp"
            shutil.copyfile(first, pending)
            copied = time.perf_counter_ns()
            with pending.open("r+b") as file:
                image = file.read()
                assert image[:2] == b"MZ"
                header, = struct.unpack_from("<I", image, 0x3c)
                assert image[header:header + 4] == b"PE\x00\x00"
                needle = b"proverb-generation-one"
                assert image.count(needle) == 1
                file.seek(image.index(needle))
                file.write(b"proverb-generation-two")
            os.replace(pending, second)
            pointer = root / "current.tmp"
            pointer.write_text(second.name)
            os.replace(pointer, current)
            published = time.perf_counter_ns()
            assert subprocess.check_output([root / current.read_text()]).strip() == b"proverb-generation-two"
            launched = time.perf_counter_ns()
            output, _ = old.communicate(b"x", timeout=10)
            assert old.returncode == 0 and output.strip() == b"proverb-generation-one"
            print(json.dumps({"copy_ms": (copied-start)/1e6, "patch_publish_ms": (published-copied)/1e6,
                              "exec_to_exit_ms": (launched-published)/1e6, "image_bytes": len(image)}))
        finally:
            if old.poll() is None:
                old.kill()


if __name__ == "__main__":
    if platform.system() != "Windows":
        raise SystemExit("requires native Windows")
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory))

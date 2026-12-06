"""Build two parser revisions in isolation and check Cargo's cache namespace."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]


def revision(root):
    output = subprocess.check_output(
        ["cargo", "check", "--offline", "--message-format=json", "-p", "proverb-syntax"],
        cwd=root, text=True,
    )
    for line in output.splitlines():
        msg = json.loads(line)
        if msg["reason"] == "build-script-executed" and "proverb-syntax" in msg["package_id"]:
            return dict(msg["env"]).get("PROVERB_SYNTAX_REVISION")
    raise AssertionError("Cargo omitted the parser build script")


def check(root):
    # Only the parser needs compiling. Keep the workspace shape and use locked
    # versions from the checkout for resolution without fetching the network.
    stage = root / "crates/syntax"
    shutil.copytree(ROOT / "compiler/crates/syntax", stage)
    shutil.copy(ROOT / "compiler/Cargo.lock", root)
    (root / "Cargo.toml").write_text('[workspace]\nresolver = "2"\nmembers = ["crates/syntax"]\n'
                                      '[workspace.package]\nedition = "2024"\npublish = false\n')
    before = revision(root)
    assert before and len(bytes.fromhex(before)) == 32
    (root / "driver.rs").write_text("// A driver-only edit.\n")
    os.utime(stage / "build.rs")
    assert revision(root) == before
    parser = stage / "src/parser.rs"
    original = parser.read_bytes()
    parser.write_bytes(original + b"\n// A parser implementation edit.\n")
    assert revision(root) != before
    parser.write_bytes(original)
    assert revision(root) == before
    os.environ["RUSTFLAGS"] = "--cfg parser_identity_probe"
    assert revision(root) is None


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory))

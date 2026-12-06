"""Build two parser revisions in isolation and check Cargo's cache namespace."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]


def revision(root, package="proverb-syntax", variable="PROVERB_SYNTAX_REVISION"):
    output = subprocess.check_output(
        ["cargo", "check", "--offline", "--message-format=json", "-p", package],
        cwd=root, text=True,
    )
    for line in output.splitlines():
        msg = json.loads(line)
        if msg["reason"] == "build-script-executed" and package in msg["package_id"]:
            return dict(msg["env"]).get(variable)
    raise AssertionError("Cargo omitted the parser build script")


def check(root):
    # Keep the workspace shape and the locked dependency versions.
    stage = root / "crates/syntax"
    for name in ("syntax", "core", "target_config"):
        shutil.copytree(ROOT / "compiler/crates" / name, root / "crates" / name)
    shutil.copy(ROOT / "compiler/stage_revision.rs", root)
    shutil.copy(ROOT / "compiler/Cargo.lock", root)
    (root / "Cargo.toml").write_text('[workspace]\nresolver = "2"\nmembers = ["crates/*"]\n'
                                      '[workspace.package]\nedition = "2024"\npublish = false\n')
    before = revision(root)
    assert before and len(bytes.fromhex(before)) == 32
    def checker():
        return revision(root, "proverb-core", "PROVERB_CHECK_REVISION")
    checked = checker()
    assert checked and len(bytes.fromhex(checked)) == 32
    (root / "driver.rs").write_text("// A driver-only edit.\n")
    os.utime(stage / "build.rs")
    assert revision(root) == before
    parser = stage / "src/parser.rs"
    original = parser.read_bytes()
    parser.write_bytes(original + b"\n// A parser implementation edit.\n")
    assert revision(root) != before
    assert checker() == checked
    parser.write_bytes(original)
    assert revision(root) == before
    for path in (root / "crates/core/src/check_memo.rs", root / "crates/target_config/src/lib.rs"):
        original = path.read_bytes()
        path.write_bytes(original + b"\n// Stage revision probe.\n")
        assert checker() != checked
        assert revision(root) == before
        path.write_bytes(original)
        assert checker() == checked
    os.environ["RUSTFLAGS"] = "--cfg parser_identity_probe"
    assert revision(root) is None


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory))

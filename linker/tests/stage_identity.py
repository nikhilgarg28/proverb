"""Exercise cache revisions with independent changes to compiler stages."""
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
    raise AssertionError(f"Cargo omitted the {package} build script")


def check(root):
    os.environ["CARGO_TARGET_DIR"] = str(root / "target")
    os.environ["CARGO_BUILD_BUILD_DIR"] = str(root / "build")
    root = root / "compiler"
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
    for name in ("driver", "resolve", "types", "elab", "std", "package", "backend_cranelift", "codegen", "erase"):
        shutil.copytree(ROOT / "compiler/crates" / name, root / "crates" / name)
    shutil.copytree(ROOT / "std", root.parent / "std")
    (root / "crates/driver/probe.rs").write_text("")
    (root / "crates/driver/Cargo.toml").write_text(
        '[package]\nname = "proverb-driver"\nversion = "0.0.0"\nedition = "2024"\nautobins = false\n'
        '[lib]\npath = "probe.rs"\n[build-dependencies]\nblake3 = "1"\ncc = "1"\n'
    )
    # Compile only the production build script. Other local sources serve as
    # fingerprint inputs without requiring a second full driver build.
    manifest = root / "Cargo.toml"
    manifest.write_text(manifest.read_text().replace(
        '"crates/*"',
        '"crates/syntax", "crates/core", "crates/target_config", "crates/driver"',
    ))

    def frontend():
        return revision(root, "proverb-driver", "PROVERB_FRONTEND_REVISION")

    def native():
        return revision(root, "proverb-driver", "PROVERB_NATIVE_REVISION")

    front = frontend()
    native_revision = native()
    assert native_revision and len(bytes.fromhex(native_revision)) == 32
    assert front and len(bytes.fromhex(front)) == 32
    checked = checker()
    before = revision(root)
    backend = root / "crates/backend_cranelift/src/lib.rs"
    selected = [root / "crates/elab/src/lib.rs", root.parent / "std/prim/int.template"]
    for path in [backend, *selected]:
        original = path.read_bytes()
        path.write_bytes(original + b"\n// Stage revision probe.\n")
        assert (frontend() != front) == (path in selected), path
        assert (native() != native_revision) == (path == backend), path
        assert checker() == checked
        assert revision(root) == before
        path.write_bytes(original)
        assert frontend() == front

    os.environ["RUSTFLAGS"] = "--cfg stage_identity_probe"
    assert revision(root) is None
    assert checker() is None
    assert frontend() is None
    assert native() is None


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory))

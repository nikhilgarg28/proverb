"""Exercise cache revisions with independent changes to compiler stages."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]


def revisions(root, package):
    output = subprocess.check_output(
        ["cargo", "check", "--offline", "--message-format=json", "-p", package],
        cwd=root, text=True,
    )
    for line in output.splitlines():
        msg = json.loads(line)
        if msg["reason"] == "build-script-executed" and package in msg["package_id"]:
            return dict(msg["env"])
    raise AssertionError(f"Cargo omitted the {package} build script")


def revision(root, package="proverb-syntax", variable="PROVERB_SYNTAX_REVISION"):
    return revisions(root, package).get(variable)


def check(root):
    os.environ["CARGO_TARGET_DIR"] = str(root / "target")
    os.environ["CARGO_BUILD_BUILD_DIR"] = str(root / "build")
    root = root / "compiler"
    # Keep the workspace shape and the locked dependency versions.
    stage = root / "crates/syntax"
    for name in ("syntax", "core", "target_config"):
        shutil.copytree(ROOT / "compiler/crates" / name, root / "crates" / name)
    shutil.copy(ROOT / "compiler/stage_revision.rs", root)
    shutil.copy(ROOT / "compiler/abort_messages.rs", root)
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

    stages = ("TYPED", "LOWERED", "FRONTEND", "NATIVE")

    def driver():
        result = revisions(root, "proverb-driver")
        return {stage: result.get(f"PROVERB_{stage}_REVISION") for stage in stages}

    driver_before = driver()
    assert all(key and len(bytes.fromhex(key)) == 32 for key in driver_before.values())
    checked = checker()
    before = revision(root)
    edits = {
        root / "crates/backend_cranelift/src/lib.rs": {"NATIVE"},
        root / "crates/driver/src/native_inputs.rs": {"NATIVE"},
        root / "crates/driver/src/build.rs": {"NATIVE"},
        root / "crates/driver/src/link_delta.rs": set(),
        root / "crates/driver/src/pipeline.rs": {"FRONTEND"},
        root / "crates/driver/src/dependency_trust.rs": {"FRONTEND"},
        root / "crates/types/src/lib.rs": {"TYPED", "LOWERED", "FRONTEND"},
        root / "crates/elab/src/lib.rs": {"LOWERED", "FRONTEND"},
        root / "crates/package/src/lib.rs": {"FRONTEND"},
        root.parent / "std/prim/int.template": {"TYPED", "LOWERED", "FRONTEND"},
    }
    for path, expected in edits.items():
        original = path.read_bytes()
        path.write_bytes(original + b"\n// Stage revision probe.\n")
        changed = {stage for stage, key in driver().items() if key != driver_before[stage]}
        assert changed == expected, (path, changed, expected)
        assert checker() == checked
        assert revision(root) == before
        path.write_bytes(original)
        assert driver() == driver_before

    os.environ["RUSTFLAGS"] = "--cfg stage_identity_probe"
    assert revision(root) is None
    assert checker() is None
    assert all(key is None for key in driver().values())


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory))

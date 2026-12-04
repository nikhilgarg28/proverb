#!/usr/bin/env python3
"""Check cold, frozen C builds in a pinned Linux toolchain."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile


PLATFORM = "linux/amd64"
TOOLCHAIN = (
    "docker.io/library/gcc@sha256:"
    "f375269b730513536aa99b37f5386a39592e45e6e3fa7d29de3aa4d7610290b1"
)
COMPILER = "/tools/proverb"


def docker(*arguments, **kwargs):
    return subprocess.run(["docker", *arguments], check=True, **kwargs)


def in_toolchain(compiler, project, checkout, command, *arguments):
    docker(
        "run", "--rm", "--pull=never", "--platform", PLATFORM,
        "--network=none", "--read-only", "--tmpfs", "/tmp:mode=1777",
        "--cap-drop=ALL", "--security-opt=no-new-privileges",
        "--user", f"{os.getuid()}:{os.getgid()}",
        "--env", "CC=/usr/local/bin/gcc", "--env", "LC_ALL=C",
        "--env", "TZ=UTC", "--env", "SOURCE_DATE_EPOCH=1",
        "--env", "HOME=/tmp", "--env", "TMPDIR=/tmp",
        "--mount", f"type=bind,source={compiler},target={COMPILER},readonly",
        "--mount", f"type=bind,source={project},target={checkout}",
        "--workdir", checkout, "--entrypoint", command,
        TOOLCHAIN, *arguments, stdout=sys.stderr,
    )


def file_hash(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def write_fixture(root):
    files = {
        "Proverb.toml": (
            '[package]\nname = "app"\n'
            '[dependencies]\nmath = { path = "deps/math" }\n'
        ),
        "src/main.prvb": (
            "fn main() -> u32 {\n"
            "    if math::answer() == 42u32 { 0u32 } else { 1u32 }\n"
            "}\n"
        ),
        "deps/math/Proverb.toml": '[package]\nname = "math"\n',
        "deps/math/src/lib.prvb": "pub fn answer() -> u32 { 42u32 }\n",
    }
    for name, text in files.items():
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")


def reproduce(compiler, directory):
    pinned_compiler = directory / "proverb"
    shutil.copy2(compiler, pinned_compiler)
    compiler_digest = file_hash(pinned_compiler)

    seed = directory / "seed"
    write_fixture(seed)
    in_toolchain(pinned_compiler, seed, "/lock-source", COMPILER, "check", "--offline")
    lock = seed / "Proverb.lock"
    artifacts = []
    for index, checkout in enumerate(("/work/repo", "/another/worktree/deeper/repo")):
        project = directory / f"checkout-{index}"
        write_fixture(project)
        shutil.copyfile(lock, project / lock.name)
        in_toolchain(
            pinned_compiler, project, checkout, "/bin/sh", "-ec",
            f"{COMPILER} build --frozen --backend c --profile release --output app\n./app",
        )
        if (project / lock.name).read_bytes() != lock.read_bytes():
            raise ValueError(f"frozen build changed {checkout}/{lock.name}")
        artifacts.append((project / "app").read_bytes())

    if artifacts[0] != artifacts[1]:
        hashes = [hashlib.sha256(artifact).hexdigest() for artifact in artifacts]
        raise ValueError(f"the cold builds produced different SHA-256 digests {hashes}")
    return {
        "platform": PLATFORM,
        "toolchain": TOOLCHAIN,
        "compiler_sha256": compiler_digest,
        "source_lock_sha256": file_hash(lock),
        "executable_sha256": hashlib.sha256(artifacts[0]).hexdigest(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path, help="Linux x86-64 proverb executable")
    args = parser.parse_args()
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        parser.error("this check needs a Linux x86-64 Docker host")
    compiler = args.compiler.resolve()
    if not compiler.is_file() or not os.access(compiler, os.X_OK):
        parser.error(f"expected an executable at {compiler}")
    try:
        present = subprocess.run(
            ["docker", "image", "inspect", TOOLCHAIN],
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
        )
        if present.returncode:
            docker("pull", "--platform", PLATFORM, TOOLCHAIN, stdout=sys.stderr)
        with tempfile.TemporaryDirectory(prefix="proverb-repro-linux-c-") as directory:
            result = reproduce(compiler, Path(directory))
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"reproducible C build: {error}\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
